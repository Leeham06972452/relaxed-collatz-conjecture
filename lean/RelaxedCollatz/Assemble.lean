import RelaxedCollatz.Planar
import RelaxedCollatz.Discrete
import RelaxedCollatz.Certified

/-! Glue the eight root theorems and the 120 fixed-exponent theorems
to the statements in the manuscript. -/
namespace RelaxedCollatz.Certificate

set_option maxHeartbeats 1200000

def root (u : ℕ) : Node := ⟨3,u,0,0⟩
def box (u : ℕ) := hull (compatible windows (root u))

def PlaneAt (u : ℕ) : Prop :=
  Big (root u) ⟨133,0⟩ ⟨266,0⟩ ⟨K*(box u).lo,0⟩ ⟨K*(box u).hi,0⟩

def ShortAt (u a : ℕ) : Prop :=
  let d := slice (box u) a (baseB a)
  Short (root u) a (baseB a) d.l d.r

theorem fitsRoot (x y : ℕ) : (root (x%8)).fits x y := ⟨rfl,Nat.mod_one _⟩

theorem assemble (planes : ∀ u, u < 8 → PlaneAt u)
    (fixed : ∀ a, 2 ≤ a → a ≤ 16 → ∀ u, u < 8 → ShortAt u a) :
    Certified windows := by
  refine ⟨windows_ok, bases_ok, ?_, ?_⟩
  · intro x y t hx hy hl hh hz
    obtain ⟨I,hI,hlow,hhigh⟩ := hz
    have hw : (I.lo:ℚ) < I.hi := by
      exact_mod_cast ((windowOK windows_ok x).2 I hI).2.1
    have h₁ : (K:ℚ)*I.lo < K*I.hi := mul_lt_mul_of_pos_left hw kpos
    obtain ⟨s,hs⟩ := Inside.choose h₁ (mul_le_mul_of_nonneg_left hlow kpos.le)
      (mul_le_mul_of_nonneg_left hhigh kpos.le)
    have hbound : (box (x%8)).lo ≤ I.lo ∧ I.hi ≤ (box (x%8)).hi :=
      hull_bounds (compatible_mem (fitsRoot x y) hI)
    refine @planes (x%8) (Nat.mod_lt _ (by decide)) x y t s hx hy (by linarith)
      (fitsRoot x y) ?_ ?_ ?_ ?_
    · exact ⟨I,hI,hs⟩
    · simpa [Fr.val] using hl
    · simpa [Fr.val] using hh
    · simp only [Edge.eval,Nat.cast_mul,Nat.cast_zero,zero_mul,add_zero]
      exact hs.widen (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound.1) kpos.le)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound.2) kpos.le)
  · intro x y a b hx hy ha hu hl hh hz
    obtain ⟨I,hI,hzI⟩ := hz
    obtain ⟨c,hc,he⟩ := offset_exists (le_trans (by positivity) hzI.1)
    have hJ : (box (x%8)).has (coord x y (scale a b)) := by
      have hb := hull_bounds (compatible_mem (fitsRoot x y) hI)
      exact ⟨le_trans (by exact_mod_cast hb.1) hzI.1,le_trans hzI.2 (by exact_mod_cast hb.2)⟩
    have hnc : c%3 ≠ 0 := by
      have h := unit_scale b hy
      rw [← he, show a = 1+(a-1) by omega, pow_add, pow_one, mul_assoc] at h
      omega
    have p : ShortAt (x%8) a := @fixed a ha hu (x%8) (Nat.mod_lt _ (by decide))
    unfold ShortAt at p
    rw [base_eq bases_ok ha hu hl hh] at p
    have hsl := slice_has (b:=b) hJ hc
    have hw := p hx hy (fitsRoot x y) ⟨I,hI,hzI⟩ hc he hnc hsl.2.2.1 hsl.2.2.2
    exact hw.imp_right (fun hh => ⟨c,hh.1,hh.2,he⟩)

end RelaxedCollatz.Certificate
