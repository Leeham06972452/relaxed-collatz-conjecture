"""Generate the covering proof terms from the paper's two data files.

This optional tool is outside the trusted proof. Run with --check to compare
the reconstructed terms against the distributed files, or without arguments
to generate them. Lean checks each theorem independently of this program.
"""

import argparse
import gzip
import re
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from struct import pack

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "proofs"
CHECK = False
K = 3**15 * 2**24


def rows():
    """Translate the windows by 100 in the integer coordinates of the proof."""
    out = []
    for line in (ROOT.parent / "windows.txt").read_text().splitlines():
        s, *v = map(int, line.split())
        assert s == len(out)
        out.append([(a + 100, b + 100) for a, b in zip(v[::2], v[1::2])])
    assert len(out) == 128
    source = (ROOT / "RelaxedCollatz" / "Windows.lean").read_text(encoding="utf-8")
    body = source.split(":= #[", 1)[1].split("set_option", 1)[0]
    literal = [
        [(int(a), int(b)) for a, b in re.findall(r"⟨(\d+),(\d+)⟩", line)]
        for line in body.splitlines()
        if "⟨" in line
    ]
    if literal != out:
        raise ValueError("Windows.lean and windows.txt disagree")
    return out


W = rows()


@cache
def common(s, u):
    if s == 7:
        return W[u]
    return [
        (max(a, c), min(b, d))
        for a, b in common(s + 1, u)
        for c, d in common(s + 1, u + 2**s)
        if max(a, c) < min(b, d)
    ]


shared = {(s, u, I): None for s in range(8) for u in range(2**s) for I in common(s, u)}
shared = {p: i for i, p in enumerate(shared)}


def hull(u):
    return min(w[0][0] for w in W[u::8]), max(w[-1][1] for w in W[u::8])


def children(node):
    s, u, t, v = node
    if s < 10 and (2 * s <= 3 * t + 1 or t == 7):
        return [(s + 1, u + i * 2**s, t, v) for i in (0, 1)]
    assert t < 7, node
    order = [0, 1, 2] if t else [1, 2]
    return [(s, u, t + 1, v + i * 3**t) for i in order]


def load():
    """Find candidate lines for each residue class. The makeSolid theorem
    checks both word offsets, both residues, and every line coefficient.
    """
    rules = defaultdict(list)
    with gzip.open(ROOT.parent / "cuts.txt.gz", "rt") as fp:
        for line in fp:
            s, u, t, v, i, k, c, j, w, e = map(int, line.split())
            r = Q(133 * 2 ** (k + w), 3 ** (i + j))
            f = min(7, s - k)
            y = ((3**i * u + c) // 2**k) % 2**f
            m = (K >> w) * e
            for a, b in common(f, y):
                lo = K // (3**i) * (200 * c + (a << k))
                hi = K // (3**i) * (200 * c + (b << k))
                rules[s, u, t, v].append(
                    (r, lo, hi, m, (i, k, c, j, w, e), (f, y, (a, b)))
                )
    return rules


# Type and proof expressions are constructed with a fixed vocabulary.
ops = [
    "Node",
    "Fr",
    "Edge",
    "Pair",
    "Band",
    "children",
    "Big",
    "Solid",
    "makeSolid",
    "Shared",
    "shared",
    "empty",
    "splitAt",
    "cut",
    "gap",
    "fork2",
    "fork3",
    "Short",
    "tighten",
    "miss",
    "bisect",
    "direct",
    "divThree",
    "outside",
    "band",
    "cases2",
    "cases3",
]
codes = {s: i + 10 for i, s in enumerate(ops)}


class Terms:
    """Encode a DAG of applications for RelaxedCollatz/Builder.lean.

    Index zero is the proof of true = true. Each instruction appends a new
    expression. Instructions 0 and 1 give a natural literal and reflexivity,
    2 and 3 submit an intermediate or final theorem to Lean, 4 references
    a prechecked row intersection, and 7 names a fixed-exponent theorem.
    Higher codes select a constructor or proof rule by its index in ops.
    Numeric fields are little-endian. References are 32 bits. Literals are
    96 bits because some of the products used in line identities exceed 64.
    """

    def __init__(self, name):
        self.name = name
        self.blob = bytearray()
        self.stats = Counter()
        self.memo = {}
        self.n = 0
        self.decls = 0
        self.since = 0

    def emit(self, b):
        self.blob.extend(b)
        self.n += 1
        return self.n

    def atom(self, k, *args):
        key = (k, *args)
        v = self.memo.get(key)
        if v is not None:
            return v
        if k == "n":
            v = self.emit(b"\0" + args[0].to_bytes(12, "little"))
        elif k == "refl":
            v = self.emit(pack("<BI", 1, self.N(args[0])))
        elif k == "bandref":
            v = self.emit(pack("<BI", 4, args[0]))
        else:
            v = self.app(k, *args)
        self.memo[key] = v
        return v

    def app(self, k, *args):
        self.stats[k] += 1
        return self.emit(pack("<BB" + "I" * len(args), codes[k], len(args), *args))

    def N(self, i):
        return self.atom("n", i)

    def refl(self, i):
        return self.atom("refl", i)

    def obj(self, k, *args):
        return self.atom(k, *map(self.N, args))

    def fr(self, f):
        return self.obj("Fr", f.numerator, f.denominator - 1)

    def node(self, n):
        return self.obj("Node", *n)

    def edge(self, l, m):
        return self.obj("Edge", l, m)

    def decl(self, typ, val, last=False):
        self.decls += 1
        self.since = 0
        return self.emit(pack("<BII", 3 if last else 2, typ, val))

    def save(self):
        path = DATA / (self.name + ".bin")
        if CHECK:
            if self.blob != path.read_bytes():
                raise ValueError(f"Proof data mismatch in {path.name}")
        else:
            path.write_bytes(self.blob)
        print(self.name, len(self.blob), self.n, self.decls, self.stats, flush=True)

    def solid(self, n, g):
        r, L, H, z, p, act = g
        s, y, (a, b) = act
        i, _k, _c, j, w, _e = p
        sig = (
            self.node(n),
            self.fr(r),
            self.edge(L, z),
            self.edge(H, z),
            self.N(i + j),
        )
        proof = self.atom(
            "makeSolid",
            *sig,
            self.obj("Pair", *p),
            self.obj("Band", a, b),
            self.N(s),
            self.N(y),
            0,
            self.atom("bandref", shared[act]),
            self.refl(s),
            self.refl(y),
            self.refl(i + j),
            self.refl(r.numerator * 3 ** (i + j)),
            self.refl(L * 3**i),
            self.refl(H * 3**i),
            self.refl(z * 2**w),
            self.refl(z * 2**w),
        )
        return (*sig[1:], proof)


def bands():
    p = Terms("Bands")
    for (s, u, (l, h)), number in shared.items():
        args = p.N(s), p.N(u), p.obj("Band", l, h)
        assert p.decls == number
        p.decl(p.app("Shared", *args), p.app("shared", *args, 0))
    p.decl(p.app("Shared", *args), p.app("shared", *args, 0), True)
    p.save()


def stub(name, imp="Builder"):
    s = f"""import RelaxedCollatz.{imp}

set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Lean.Elab.Command.liftCoreM <|
  RelaxedCollatz.Certificate.Builder.replay `RelaxedCollatz.Certificate.{name} "proofs/{name}.bin"
"""
    path = ROOT / "RelaxedCollatz" / (name + ".lean")
    if not path.exists() or s != path.read_text(encoding="utf-8"):
        if CHECK:
            raise ValueError(f"Module mismatch in {path.name}")
        path.write_text(s, encoding="utf-8", newline="\n")


class Planar(Terms):
    """Prove coverage of a trapezoid a ≤ t < b between l+ut and h+vt.

    The kernel needs no evidence for skipped strips. For a useful strip, split
    horizontally at the two intersections. The middle is handled by cut, with
    two subproofs for the regions below and above. Empty regions need only
    two endpoint inequalities because their boundaries are affine.
    """

    def args(self, n, a, b, l, u, h, v):
        return (self.node(n), self.fr(a), self.fr(b), self.edge(l, u), self.edge(h, v))

    def null(self, n, a, b, l, u, h, v):
        return self.app("empty", *self.args(n, a, b, l, u, h, v), 0, 0)

    def split(self, n, a, b, l, u, h, v, c, p, q):
        return self.app("splitAt", *self.args(n, a, b, l, u, h, v), self.fr(c), p, q)

    def keep(self, n, a, b, l, u, h, v, idx):
        if (l - h) * a.denominator + (u - v) * a.numerator >= 0:
            if (l - h) * b.denominator + (u - v) * b.numerator >= 0:
                return self.null(n, a, b, l, u, h, v)
            c = Q(l - h, v - u)
            if c > a:
                return self.split(
                    n,
                    a,
                    b,
                    l,
                    u,
                    h,
                    v,
                    c,
                    self.null(n, a, c, l, u, h, v),
                    self.go(n, c, b, l, u, h, v, idx),
                )
        elif (l - h) * b.denominator + (u - v) * b.numerator > 0:
            c = Q(h - l, u - v)
            return self.split(
                n,
                a,
                b,
                l,
                u,
                h,
                v,
                c,
                self.go(n, a, c, l, u, h, v, idx),
                self.null(n, c, b, l, u, h, v),
            )
        return self.go(n, a, b, l, u, h, v, idx)

    def go(self, n, a, b, l, u, h, v, idx=0):
        s, x, _t, _y = n
        boxes = self.rules.get(n, ())
        if s == 7:
            if x not in self.gaps:
                self.gaps[x] = [
                    (Q(133), H * K, L * K, 0, None, None)
                    for (_, H), (L, _) in zip([(0, 100)] + W[x], W[x] + [(500, 500)])
                ]
            boxes = self.gaps[x] + list(boxes)
        for ix in range(idx, len(boxes)):
            m, L, H, z, p, _act = g = boxes[ix]
            r = a if z >= v else b
            q = a if u >= z else b
            if (
                (L - h) * r.denominator + (z - v) * r.numerator >= 0
                or (l - H) * q.denominator + (u - z) * q.numerator >= 0
                or m >= b
            ):
                continue
            left, right = max(a, m), b
            for k, d in ((z - v, h - L), (u - z, H - l)):
                if k > 0 and k * right.numerator > d * right.denominator:
                    right = Q(d, k)
                if k < 0 and k * left.numerator > d * left.denominator:
                    left = Q(d, k)
            if right <= left:
                continue
            below = self.keep(n, left, right, l, u, L, z, ix + 1)
            above = self.keep(n, left, right, H, z, h, v, ix + 1)
            args = self.args(n, left, right, l, u, h, v)
            if p is None:
                result = self.app(
                    "gap",
                    *args,
                    self.edge(L, 0),
                    self.edge(H, 0),
                    self.refl(7),
                    0,
                    below,
                    above,
                )
            else:
                result = self.app("cut", *args, *self.solid(n, g), 0, below, above)
            if left > a:
                result = self.split(
                    n,
                    a,
                    right,
                    l,
                    u,
                    h,
                    v,
                    left,
                    self.go(n, a, left, l, u, h, v, ix + 1),
                    result,
                )
            if right < b:
                result = self.split(
                    n,
                    a,
                    b,
                    l,
                    u,
                    h,
                    v,
                    right,
                    result,
                    self.go(n, right, b, l, u, h, v, ix + 1),
                )
            break
        else:
            kids = children(n)
            sub = [self.go(k, a, b, l, u, h, v) for k in kids]
            result = self.app(
                "fork" + str(len(kids)),
                *self.args(n, a, b, l, u, h, v),
                *map(self.node, kids),
                self.atom("children", self.node(n)),
                *sub,
            )
        self.since += 1
        if self.since >= 1800:
            result = self.decl(self.app("Big", *self.args(n, a, b, l, u, h, v)), result)
        return result

    def start(self, x, rules):
        self.rules = rules
        self.gaps = {}
        l, h = hull(x)
        init = (3, x, 0, 0), Q(133), Q(266), l * K, 0, h * K, 0
        term = self.go(*init)
        self.decl(self.app("Big", *self.args(*init)), term, True)
        self.save()


def planar(xs):
    rules = load()
    for x in xs:
        name = "Plane" + str(x)
        Planar(name).start(x, rules)
        stub(name, "Bands")


TABLE = {
    (2, 8),
    (2, 10),
    (2, 11),
    (2, 14),
    (3, 25),
    (3, 28),
    (3, 32),
    (3, 34),
    (4, 82),
    (5, 245),
    (5, 248),
    (5, 253),
    (5, 365),
    (7, 2882),
    (9, 18275),
    (9, 21922),
}


def ceil(n, d):
    return (n + d - 1) // d


class Small(Terms):
    """At each scale, restrict the offset to its arithmetic progression.

    Tighten the bounds to the first and last possible offsets, then cover a
    consecutive interval with one eligible strip. Recurse on each remaining
    part. The proof rules check the congruences, so Python's modular inverse
    only suggests endpoints. A direct word requires an entry of Table 1.
    """

    def args(self, n, l, h):
        return self.node(n), self.N(self.a), self.N(self.b), self.N(l), self.N(h)

    def go(self, n, l, h, i=0):
        assert l <= h
        args = self.args(n, l, h)
        a, b, p, q = self.a, self.b, self.p, self.q
        s, x, t, y = n
        m, d = 2 ** min(s, b), 3 ** min(t, a)
        per = m * d
        r = (-p * x + m * ((q * y + p * x) * pow(m, -1, d) % d)) % per
        L = l + (r - l) % per
        H = h - (h - r) % per
        if L > h:
            return self.app("miss", *args, self.N(L), 0, 0, 0)
        if (L, H) != (l, h):
            return self.app(
                "tighten", *args, self.N(L), self.N(H), 0, 0, 0, 0, self.go(n, L, H, i)
            )

        if l == h:
            if l % 3 == 0:
                return self.app("divThree", *args[:-1], self.refl(0))
            if (a, l) in TABLE:
                return self.app("direct", *args[:-1], 0, 0)
        if (l == h or s >= 7) and all(
            B * p < 200 * l or 200 * h < A * p
            for bands in W[x % 128 :: 2**s]
            for A, B in bands
        ):
            return self.app("outside", *args, 0)
        boxes = self.rules.get(n, ())
        for ix in range(i, len(boxes)):
            r, L, H, z, pair, _act = g = boxes[ix]
            if pair[0] + pair[3] > a - 2 or r.numerator * p > 200 * q * r.denominator:
                continue
            lo = max(l, ceil(L * p + z * 200 * q, K * 200))
            hi = min(h, (H * p + z * 200 * q) // (K * 200))
            if lo + (l - lo) % per > hi:
                continue
            w = self.app("band", *self.args(n, lo, hi), *self.solid(n, g), 0, 0, 0, 0)
            if lo > l:
                w = self.app(
                    "bisect",
                    *self.args(n, l, hi),
                    self.N(lo - 1),
                    self.go(n, l, lo - 1, ix + 1),
                    w,
                )
            if hi < h:
                w = self.app(
                    "bisect", *args, self.N(hi), w, self.go(n, hi + 1, h, ix + 1)
                )
            break
        else:
            if (
                h > l
                and (h - l) // per <= 5
                and all(
                    (
                        c % 3 == 0
                        or (a, c) in TABLE
                        or all(
                            B * p < 200 * c or 200 * c < A * p
                            for bands in W[x % 128 :: 2**s]
                            for A, B in bands
                        )
                    )
                    for c in range(l, h + 1, per)
                )
            ):
                return self.app(
                    "bisect",
                    *args,
                    self.N(l),
                    self.go(n, l, l, i),
                    self.go(n, l + 1, h, i),
                )
            kids = children(n)
            subs = [self.go(k, l, h) for k in kids]
            w = self.app(
                "cases" + str(len(kids)),
                *args,
                *map(self.node, kids),
                self.atom("children", self.node(n)),
                *subs,
            )
        self.since += 1
        if self.since >= 600:
            w = self.decl(self.app("Short", *args), w)
        return w

    def start(self, rules, aa):
        self.rules = rules
        for a in aa:
            self.a = a
            self.p = 3**a
            self.b = (ceil(133 * self.p, 200) - 1).bit_length()
            self.q = 2**self.b
            for x in range(8):
                lo, hi = hull(x)
                init = (3, x, 0, 0), ceil(lo * self.p, 200), hi * self.p // 200
                w = self.go(*init)
                typ = self.app("Short", *self.args(*init))
                self.emit(pack("<BIII", 7, typ, w, 8 * a + x))
                self.decls += 1
                self.since = 0
        self.decl(typ, w, True)
        self.save()


def discrete():
    rules = load()
    for i, aa in enumerate([range(2, 12), range(12, 15), range(15, 17)]):
        name = "Shorts" + str(i)
        Small(name).start(rules, aa)
        stub(name, "Bands")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="Compare all files without writing them."
    )
    CHECK = parser.parse_args().check
    if not CHECK:
        DATA.mkdir(exist_ok=True)
    bands()
    stub("Bands")
    planar(range(8))
    discrete()
    print("All 12 proof files match." if CHECK else "Generated all 12 proof files.")
