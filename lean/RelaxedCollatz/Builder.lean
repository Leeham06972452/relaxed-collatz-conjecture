import RelaxedCollatz.Planar
import RelaxedCollatz.Discrete
import Lean.Elab.Command

/-!
An untrusted writer for proof terms. Each proof consists solely of applications
of the lemmas below, constructor applications and reflexivity. Neither file I/O
nor code in this module is used in the statement or value of a proof.
-/
namespace RelaxedCollatz.Certificate
theorem truth : true = true := rfl
theorem childrenRefl (n : Node) : children n = children n := rfl

open Lean

namespace Builder
def symbols : Array Name := #[
  ``Node.mk, ``Fr.mk, ``Edge.mk, ``Pair.mk, ``Band.mk, ``childrenRefl,
  ``Big, ``Solid, ``makeSolid, ``Shared, ``shared, ``empty,
  ``splitAt, ``cut, ``gap, ``fork2, ``fork3,
  ``Short, ``tighten, ``miss, ``bisect, ``direct, ``divThree, ``outside, ``band, ``cases2, ``cases3
]

def read32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

def part (base : Name) (i : Nat) : Name :=
  Name.str base ("part" ++ toString i)

/-- Read an acyclic list of applications, indexed from zero. A declaration
instruction creates a theorem, subject to ordinary kernel type checking. -/
def replay (base : Name) (path : System.FilePath) : CoreM Unit := do
  let b ← IO.FS.readBinFile path
  let start ← IO.monoMsNow
  let syms := symbols.map (fun s => mkConst s)
  let nr := mkApp (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat)
  let mut p := 0
  let mut ts : Array Expr := #[mkConst ``truth]
  let mut count := 0
  let mut done := false
  repeat
    if p ≥ b.size then break
    if done then throwError "Trailing instructions in {base}"
    let op := b[p]!.toNat
    p := p + 1
    if op == 0 then
      let n := read32 b p + (read32 b (p+4))*4294967296 + (read32 b (p+8))*18446744073709551616
      p := p + 12
      ts := ts.push (mkRawNatLit n)
    else if op == 1 then
      ts := ts.push (mkApp nr ts[read32 b p]!)
      p := p + 4
    else if op == 2 || op == 3 || op == 7 then
      let type := ts[read32 b p]!
      let value := ts[read32 b (p+4)]!
      p := p + 8
      done := op == 3
      let mut name := if done then Name.str base "result" else part base count
      if op == 7 then
        name := Name.str base ("goal" ++ toString (read32 b p))
        p := p + 4
      addDecl (.thmDecl { name, type, value, levelParams := [] })
      count := count + 1
      ts := ts.push (mkConst name)
    else if op == 4 then
      ts := ts.push (mkConst (part `RelaxedCollatz.Certificate.Bands (read32 b p)))
      p := p + 4
    else if op == 5 then
      ts := #[mkConst ``truth]
    else if op == 6 then
      ts := ts.push (mkConst (part base (read32 b p)))
      p := p + 4
    else
      let mut e := syms[op-10]!
      let arity := b[p]!.toNat
      p := p + 1
      for _ in [:arity] do
        e := mkApp e ts[read32 b p]!
        p := p + 4
      ts := ts.push e
  unless done && p == b.size do throwError "Incomplete instructions in {base}"
  let elapsed := (← IO.monoMsNow) - start
  logInfo m!"{base} submitted {count} theorems from {b.size} bytes in {elapsed} ms"

end Builder
end RelaxedCollatz.Certificate
