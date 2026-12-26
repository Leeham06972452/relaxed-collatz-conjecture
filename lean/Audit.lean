import Lean.Util.CollectAxioms
import RelaxedCollatz

open RelaxedCollatz

#print Step
#print Reach
#check reach_coprime
#check relaxed_collatz
-- Independently specify the target without any of the project's definitions.
example (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hc : Nat.Coprime w 3) :
    Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ (y = 3*x + 1 ∨ (x % 2 = 0 ∧ y = x / 2))) n w :=
  reach_coprime n w hn hw hc

set_option maxHeartbeats 0
set_option maxRecDepth 16384

-- Fail the audit on any extra logical assumption.
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``runs_iff_offset, ``table_mem, ``Paper.finite_covering, ``Paper.small_covering,
               ``Paper.reachability_criterion, ``unbounded_gaps, ``of_verification,
               ``Certificate.verified, ``prescribed_counts, ``reach_coprime, ``relaxed_collatz] do
    let deps ← Lean.collectAxioms name
    Lean.logInfo m!"{name} depends on {deps.toList}"
    for dep in deps do
      unless standard.contains dep do throwError "Unexpected axiom {dep} in {name}"
