import Lean.Util.CollectAxioms
import RelaxedCollatz

open RelaxedCollatz

#print Step
#print Reach
#check reach_coprime
#check relaxed_collatz
#print axioms runs_iff_offset
#print axioms table_mem
#print axioms Paper.finite_covering
#print axioms Paper.small_covering
#print axioms Paper.reachability_criterion
#print axioms unbounded_gaps
#print axioms of_verification
#print axioms Certificate.verified
#print axioms prescribed_counts
#print axioms reach_coprime
#print axioms relaxed_collatz

-- Independently specify the target without any of the project's definitions.
example (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hc : Nat.Coprime w 3) :
    Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ (y = 3*x + 1 ∨ (x % 2 = 0 ∧ y = x / 2))) n w :=
  reach_coprime n w hn hw hc

-- Fail the audit on any extra logical assumption.
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let native := standard ++ [`Lean.ofReduceBool, `Lean.trustCompiler]
  for name in [``runs_iff_offset, ``table_mem, ``Paper.finite_covering, ``Paper.small_covering,
               ``Paper.reachability_criterion, ``unbounded_gaps, ``of_verification] do
    for dep in ← Lean.collectAxioms name do
      unless standard.contains dep do throwError "Unexpected axiom {dep} in {name}"
  for name in [``Certificate.verified, ``prescribed_counts, ``reach_coprime, ``relaxed_collatz] do
    for dep in ← Lean.collectAxioms name do
      unless native.contains dep do throwError "Unexpected axiom {dep} in {name}"

-- These diagnostics check the input dimensions and both window examples.
-- No proof depends on this command.
open RelaxedCollatz.Certificate in
#eval show IO Unit from do
  let count := data.toList.foldl (fun s p => s + p.2.length) 0
  unless windows.size == 128 && data.size == 14372 && count == 71958 do
    throw (IO.userError "Unexpected certificate dimensions")
  for (n, ps) in data.toList do
    unless ps.all (fun p => p.valid n) do
      throw (IO.userError s!"Invalid block at {repr n}")
  for u in List.range 128 do
    let bs := row windows u
    if u % 8 = 2 then
      unless bs.length == 1 && bs.all (fun I => I.lo == 222 && I.hi == 340) do
        throw (IO.userError "Window example failed")
    if u % 4 = 1 then
      unless bs.any (fun I => I.lo ≤ 210 && 235 ≤ I.hi) do
        throw (IO.userError "Remark 2.1 failed")
  IO.println s!"Checked {windows.size} window rows and {count} pairs at {data.size} nodes."
