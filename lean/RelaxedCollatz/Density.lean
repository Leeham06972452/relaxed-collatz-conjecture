import RelaxedCollatz.Path
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
The pigeonhole argument of Section 1, in multiplicative coordinates.
The normalized powers below are the rotation by -log₂ 3, written in
the interval (1,2]. We never need real logarithms or rounding estimates.
-/
namespace RelaxedCollatz

def ratio (a b : ℕ) : ℚ := 2^b / 3^a

theorem ratio_pos (a b : ℕ) : 0 < ratio a b := by unfold ratio; positivity

theorem ratio_ne_one {a b : ℕ} (ha : 0 < a) : ratio a b ≠ 1 := by
  intro h
  have hq : (2:ℚ)^b = 3^a := by
    simpa using (div_eq_iff (by positivity : (3:ℚ)^a ≠ 0)).mp h
  have hn : (2:ℕ)^b = 3^a := by exact_mod_cast hq
  have hu := unit_scale b (show 1%3 ≠ 0 by decide)
  rw [mul_one,hn,show a = 1+(a-1) by omega,pow_add,pow_one] at hu
  omega

theorem ratio_mul (a b c d : ℕ) :
    ratio (a+c) (b+d) = ratio a b * ratio c d := by
  simp only [ratio,pow_add,div_mul_div_comm]

theorem ratio_iter (a b c d n : ℕ) :
    ratio (a+c*n) (b+d*n) = ratio a b * (ratio c d)^n := by
  rw [ratio_mul]
  simp only [ratio,pow_mul,div_pow]

def height (i : ℕ) := Nat.log 2 (3^i) + 1

def orbit (i : ℕ) := ratio i (height i)

theorem orbit_mem (i : ℕ) : 1 < orbit i ∧ orbit i ≤ 2 := by
  unfold orbit ratio height
  rw [lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul]
  constructor
  · exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (3^i)
  · rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : (3:ℕ)^i ≠ 0)

theorem two_in_bin (N : ℕ) : ∃ i j : ℕ, i < j ∧
    ⌊(N:ℚ)*orbit i⌋₊ = ⌊(N:ℚ)*orbit j⌋₊ := by
  let f : Fin (2*N+2) → Fin (2*N+1) := fun i => ⟨⌊(N:ℚ)*orbit i⌋₊,by
    rw [Nat.floor_lt' (by omega)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (orbit_mem i).2 (Nat.cast_nonneg (α:=ℚ) N)]⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he' := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,he'⟩
  · exact ⟨j,i,h,he'.symm⟩

theorem bin_bound {L H : ℚ} {N i j : ℕ} (hl : 0 < L) (hh : L < H)
    (hn : L/(H-L) < N) (he : ⌊(N:ℚ)*orbit i⌋₊ = ⌊(N:ℚ)*orbit j⌋₊) :
    L*orbit j < H*orbit i := by
  have hi := (orbit_mem i).1
  have hp : 0 < (N:ℚ) := lt_trans (by exact div_pos hl (sub_pos.mpr hh)) hn
  have h₁ := Nat.lt_floor_add_one ((N:ℚ)*orbit j)
  rw [← he] at h₁
  have h₂ := Nat.floor_le (mul_nonneg hp.le (by linarith : 0 ≤ orbit i))
  have h₃ := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [mul_lt_mul_of_pos_left (lt_of_lt_of_le h₁ (add_le_add_left h₂ 1)) hl,
    mul_lt_mul_of_pos_right h₃ (by linarith : 0 < orbit i),
    mul_lt_mul_of_pos_left hi hl]

theorem near_one {L H : ℚ} (hl : 0 < L) (hh : L < H) :
    ∃ a b, ratio a b ≠ 1 ∧ L * ratio a b < H ∧ L < H * ratio a b := by
  obtain ⟨N,hn⟩ := exists_nat_gt (L/(H-L))
  obtain ⟨i,j,hij,he⟩ := two_in_bin N
  have hb : height i ≤ height j :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hij.le)) _
  have hr : orbit i * ratio (j-i) (height j-height i) = orbit j := by
    rw [orbit,← ratio_mul,Nat.add_sub_of_le hij.le,Nat.add_sub_of_le hb]
    rfl
  have hi : 0 < orbit i := ratio_pos _ _
  refine ⟨j-i,height j-height i,ratio_ne_one (by omega), ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ hi.le
    rw [mul_assoc,mul_comm _ (orbit i),hr]
    exact bin_bound hl hh hn he
  · apply lt_of_mul_lt_mul_right _ hi.le
    rw [mul_assoc,mul_comm (ratio _ _) (orbit i),hr]
    exact bin_bound hl hh hn he.symm

/-- For a sufficiently fine multiplicative step, successive powers cross
the target interval starting either above or below it. -/
theorem dense_ratio {L H : ℚ} (hl : 1 ≤ L) (hh : L < H) :
    ∃ a b, 2 ≤ a ∧ L < ratio a b ∧ ratio a b < H := by
  have hp : 0 < L := by linarith
  have hq : 0 < H := by linarith
  obtain ⟨a,b,hne,hu,hd⟩ := near_one hp hh
  have hr := ratio_pos a b
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (H*3^2) (by norm_num : (1:ℚ)<2)
    have h₀ : H < ratio 2 k := (lt_div_iff₀ (by positivity : (0:ℚ)<3^2)).mpr hk
    have hk' := ratio_pos 2 k
    have h₁ : L / ratio 2 k < H / ratio 2 k * ratio a b := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_div_iff_of_pos_right hk').mpr hd
    obtain ⟨n,h₂,h₃⟩ := exists_pow_btwn_of_lt_mul h₁ (div_pos hq hk')
      ((div_le_one hk').mpr h₀.le) hr h
    refine ⟨2+a*n,k+b*n,by omega,?_⟩
    rw [ratio_iter,mul_comm]
    exact ⟨(div_lt_iff₀ hk').mp h₂,(lt_div_iff₀ hk').mp h₃⟩
  · let r := ratio 2 0
    have h₀ : r ≤ L := by exact le_trans (by norm_num [r,ratio]) hl
    have hr' : 0 < r := ratio_pos _ _
    have h₁ : r/H < r/L * (ratio a b)⁻¹ := by
      rw [← div_eq_mul_inv,div_div]
      exact div_lt_div_of_pos_left hr' (mul_pos hp hr) hu
    obtain ⟨n,h₂,h₃⟩ := exists_pow_btwn_of_lt_mul h₁ (div_pos hr' hp)
      ((div_le_one hp).mpr h₀) (inv_pos.mpr hr) (inv_lt_one_of_one_lt₀ h)
    rw [inv_pow,← one_div] at h₂ h₃
    rw [div_lt_div_iff₀ hq (by positivity),one_mul] at h₂
    rw [div_lt_div_iff₀ (by positivity) hp,one_mul] at h₃
    exact ⟨2+a*n,0+b*n,by omega,by rw [ratio_iter]; exact h₃,by rw [ratio_iter]; exact h₂⟩

end RelaxedCollatz
