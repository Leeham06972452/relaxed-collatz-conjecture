import RelaxedCollatz.Check

/-!
Input for native evaluation. Neither the parser nor the rule lookup needs to
be trusted as an oracle. The soundness proof works for all functions of the
type Oracle, and tests the required properties of the window table as well.
-/
namespace RelaxedCollatz.Certificate
open RelaxedCollatz

def bands : List ℕ → List Band
  | l :: h :: tl => ⟨l+100,h+100⟩ :: bands tl
  | _ => []

def numbers (s : String) : List ℕ :=
  (s.trimAscii.toString.splitOn " ").filterMap String.toNat?

def windows : Windows :=
  (((include_str "../../windows.txt").trimAscii.toString.splitOn "\n").map
    fun s => bands (numbers s).tail).toArray

def raw : String := include_str "../data/cuts.txt"

abbrev Data := Std.HashMap Node (List Pair)

def addLine (m : Data) (s : String) : Data :=
  match numbers s with
  | [a,u,b,v,i,k,c,j,w,e] =>
    let n : Node := ⟨a,u,b,v⟩
    let p : Pair := ⟨i,k,c,j,w,e⟩
    m.insert n (p :: m[n]?.getD [])
  | _ => m

def data : Data := (raw.splitOn "\n").foldl addLine {}

def rules (n : Node) : List Pair := (data[n]?.getD []).reverse

def check : Bool := verify windows rules

end RelaxedCollatz.Certificate
