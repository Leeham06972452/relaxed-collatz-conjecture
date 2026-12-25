"""Optional independent check. Run with Python 3.10+ and no -O flag.

Polygons use homogeneous integer coordinates (r*t, d*t, t) with t positive.
This checker also generates all needed small offset sets directly.
"""
from collections import defaultdict
from functools import cache
from math import gcd
from pathlib import Path
import gzip

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are required.")

root = Path(__file__).resolve().parent
rows = []
for line in (root / "windows.txt").read_text().splitlines():
    x, *u = map(int, line.split())
    assert x == len(rows) and len(u) % 2 == 0
    bits = 0
    for a, b in zip(u[::2], u[1::2]):
        assert 0 < a < b < 400
        bits |= (1 << b) - (1 << a)
    assert bits
    rows.append(bits)
assert len(rows) == 128


def spans(bits):
    """Maximal consecutive sets of cells of length 1/200."""
    while bits:
        lo = (bits & -bits).bit_length() - 1
        carry = bits + (1 << lo)
        hi = (carry & -carry).bit_length() - 1
        yield lo, hi
        bits -= (1 << hi) - (1 << lo)


@cache
def possible(a, b, c):
    """Condition on the number f of halvings before the last U."""
    if a == 0:
        return c == 0
    if c <= 0 or c % 3 == 0:
        return False
    for f in range(b + 1):
        prev, rem = divmod(c - 2**f, 3)
        if rem == 0 and possible(a-1, f, prev):
            return True
    return False


def dot(edge, point):
    a, b, c = edge
    x, y, z = point
    return a*x + b*y + c*z


def split(poly, values):
    """Split at an edge that has vertices strictly on both sides."""
    inside, outside = [], []
    v, w = poly[-1], values[-1]
    for u, t in zip(poly, values):
        if t*w < 0:
            # The intersection is proportional to |w| u + |t| v.
            x, y, z = (abs(w)*i + abs(t)*j for i, j in zip(u, v))
            h = gcd(x, y, z)
            point = (x//h, y//h, z//h)
            inside.append(point)
            outside.append(point)
        if t >= 0:
            inside.append(u)
        if t <= 0:
            outside.append(u)
        v, w = u, t
    return inside, outside


def subtract(polys, edges):
    """Remove the intersection of the three closed half-planes."""
    result = []
    for poly in polys:
        if any(all(dot(e, v) <= 0 for v in poly) for e in edges):
            result.append(poly)
            continue
        for e in edges:
            values = [dot(e, v) for v in poly]
            if max(values) <= 0:
                result.append(poly)
                break
            if min(values) < 0:
                poly, rem = split(poly, values)
                result.append(rem)
    return result


def restrict(polys, bits):
    result = []
    for lo, hi in spans(bits):
        for poly in polys:
            for e in [(0, 200, -lo), (0, -200, hi)]:
                values = [dot(e, v) for v in poly]
                if max(values) <= 0:
                    break
                if min(values) < 0:
                    poly, _ = split(poly, values)
            else:
                result.append(poly)
    return result


def read_certificate():
    records = defaultdict(list)
    with gzip.open(root / "cuts.txt.gz", "rt") as f:
        for line in f:
            s, x, t, y, i, k, c, j, w, e = map(int, line.split())
            assert 3 <= s <= 10 and 0 <= t <= 7
            assert 0 <= x < 2**s and 0 <= y < 3**t
            assert min(i, k, c, j, w, e) >= 0 and k <= s
            assert 1 <= i+j <= 15 and k+w <= 24
            assert possible(i,k,c) and possible(j,w,e)
            assert (2**w*y-e) % 3**j == 0
            assert j == 0 or (t > j and (2**w*y-e) % 3**(j+1))
            allowed = -1
            for a in range(x, 2**max(s, 7+k), 2**s):
                X, rem = divmod(3**i*a+c, 2**k)
                assert rem == 0
                allowed &= rows[X % 128]
            # Expand d' in the original (r,d) coordinates.
            R, T = -200*3**i*e, 200*3**i*2**w
            for l, h in spans(allowed):
                offset = T//2 - 200*c*2**w
                records[s,x,t,y].append((
                    (R,T,offset - (100+l)*2**(w+k)),
                    (-R,-T,-offset + (100+h)*2**(w+k)),
                    (200*3**(i+j),0,-133*2**(w+k))))
    return records


def geometry(records):
    def visit(s, x, t, y, polys):
        if s == 7:
            polys = restrict(polys, rows[x])
        for strip in records.get((s,x,t,y), ()):
            polys = subtract(polys, strip)
            if not polys:
                return
        if not polys:
            return
        assert s < 10 or t < 7, (s,x,t,y,polys[0])
        if s < 10 and (2*s <= 3*t+1 or t == 7):
            for z in [x, x+2**s]:
                visit(s+1, z, t, y, polys)
        else:
            for k in ([1,2] if t == 0 else [0,1,2]):
                visit(s, x, t+1, y+k*3**t, polys)

    for x in range(8):
        lo = min(i for b in rows[x::8] for i,j in spans(b))
        hi = max(j for b in rows[x::8] for i,j in spans(b))
        visit(3,x,0,0,[[(133,lo,200), (266,lo,200),
                        (266,hi,200), (133,hi,200)]])


def offsets(a, b, last):
    """Bit c records the offset c. At stage i fix the last exponent j."""
    prev = [1]*(b+1)
    mask = (1 << (last+1))-1
    for i in range(1, a+1):
        row = []
        accum = 0
        for j, bits in enumerate(prev):
            shift = 3**(a-i) * 2**j
            if shift <= last:
                accum |= (bits << shift) & mask
            row.append(accum)
        prev = row
    return prev[-1].to_bytes(last//8+1, "little")


def check_small():
    # All indices of a progression have the same bit position in their byte.
    tables = [bytes((u >> i) & 1 for u in range(256)) for i in range(8)]
    count = 0
    for a in range(2, 17):
        p, b = 3**a, 0
        while 200*2**b < 133*p:
            b += 1
        last = max((100+h)*p//200 for bits in rows for l,h in spans(bits))
        allowed = offsets(a,b,last)
        m = 2**min(b,7)
        assert m % 8 == 0
        for x, row in enumerate(rows):
            for l,h in spans(row):
                start = ((100+l)*p+199)//200
                start += (-p*x-start) % m
                end = (100+h)*p//200
                for c in (start, start+m, start+2*m):
                    if c % 3 and c <= end:
                        length = (end-c)//(3*m) + 1
                        step = 3*m//8
                        data = allowed[c//8:c//8+step*length:step]
                        assert len(data) == length
                        assert 0 not in data.translate(tables[c % 8]), (a,x,c)
                        count += length
    print(f"All {count:,} small-case row and offset combinations passed.")


if __name__ == "__main__":
    geometry(read_certificate())
    print("Exact polygon check passed.", flush=True)
    check_small()
    print("PASS")
