import RelaxedCollatz.Density
import RelaxedCollatz.Induction

/-! Deduction of Theorem 1.1 from the verified finite covering. -/
namespace RelaxedCollatz

theorem raise_start (n : ℕ) (hn : 0 < n) (bound : ℕ) :
    ∃ x, 0 < x ∧ bound ≤ x ∧ Reach n x := by
  induction bound with
  | zero => exact ⟨n,hn,Nat.zero_le _,.refl⟩
  | succ b ih =>
    obtain ⟨x,hx,hb,h⟩ := ih
    exact ⟨3*x+1,by omega,by omega,Relation.ReflTransGen.tail h ⟨hx,Or.inl rfl⟩⟩

theorem pick_counts {W : Windows} (hw : windowsOK W = true) {x w : ℕ}
    (hwpos : 0 < w) (hx : w ≤ x) :
    ∃ a b, 2 ≤ a ∧ 133 ≤ scale a b ∧ InWindow W x (coord x w (scale a b)) := by
  obtain ⟨hne,hh⟩ := windowOK hw x
  obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ hne
  have hgood := hh I hI
  let L : ℚ := (200*x+(I.lo:ℚ))/(200*w)
  let H : ℚ := (200*x+(I.hi:ℚ))/(200*w)
  have hp : 0 < (200:ℚ)*w := by positivity
  have hL : 1 ≤ L := by
    apply (le_div_iff₀ hp).mpr
    have h : (w:ℚ) ≤ x := by exact_mod_cast hx
    linarith [Nat.cast_nonneg (α:=ℚ) I.lo]
  have hH : L < H := by
    apply (div_lt_div_iff_of_pos_right hp).mpr
    exact add_lt_add_right (by exact_mod_cast hgood.2.1 : (I.lo:ℚ) < I.hi) _
  obtain ⟨a,b,ha,h₁,h₂⟩ := dense_ratio hL hH
  have ht : scale a b = 200 * ratio a b := by unfold scale ratio; ring
  refine ⟨a,b,ha,?_,I,hI,?_⟩
  · linarith
  · rw [coord,ht]
    constructor <;> linarith [(div_lt_iff₀ hp).mp h₁,(lt_div_iff₀ hp).mp h₂]

/-- All noncomputational reasoning, parametrized by an arbitrary input
table and rule oracle. There is no assumption on how they were found. -/
theorem of_verification {W : Windows} {D : Oracle} (hv : verify W D = true)
    (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hc : ¬ 3 ∣ w) : Reach n w := by
  have hwin := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1
  obtain ⟨x,hx,hwx,hpath⟩ := raise_start n hn w
  obtain ⟨a,b,ha,hr,hz⟩ := pick_counts hwin hw hwx
  have hunit : w%3 ≠ 0 := fun h => hc (Nat.dvd_of_mod_eq_zero h)
  exact Relation.ReflTransGen.trans hpath ((criterion hv hx hunit ha hr hz).reach hx)

end RelaxedCollatz
