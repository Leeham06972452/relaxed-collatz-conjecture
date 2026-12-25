import RelaxedCollatz.Offsets
import RelaxedCollatz.Check

namespace RelaxedCollatz

/-- The exponent lists printed in Table 1, in the order of table. -/
def exponentsTable : List (ℕ × ℕ × List ℕ) :=
  [(2,3,[1,1]), (2,3,[1,2]), (2,3,[0,3]), (2,3,[1,3]),
   (3,5,[0,2,2]), (3,5,[0,0,4]), (3,5,[1,1,3]), (3,5,[1,2,2]),
   (4,6,[1,1,1,2]), (5,8,[0,0,0,5,5]), (5,8,[0,0,0,0,7]),
   (5,8,[0,2,2,2,4]), (5,8,[0,2,2,2,7]), (7,11,[1,1,1,1,1,6,9]),
   (9,14,[0,0,0,0,0,1,2,6,13]), (9,14,[0,0,1,2,2,2,3,11,12])]

theorem table_values :
    exponentsTable.map (fun (a,_,f) => (a,offset f)) = table := by decide

theorem table_exponents : ∀ r ∈ exponentsTable,
    r.2.1 = baseB r.1 ∧ Exponents r.2.2 r.1 r.2.1 := by
  unfold Exponents
  decide

theorem table_mem {a c : ℕ} (hc : (a,c) ∈ table) : c ∈ S a (baseB a) := by
  rw [← table_values] at hc
  obtain ⟨⟨i,b,f⟩,h,h'⟩ := List.mem_map.mp hc
  change (i,offset f) = (a,c) at h'
  cases h'
  obtain ⟨hb,hf⟩ := table_exponents _ h
  exact ⟨f, hb ▸ hf, rfl⟩

end RelaxedCollatz
