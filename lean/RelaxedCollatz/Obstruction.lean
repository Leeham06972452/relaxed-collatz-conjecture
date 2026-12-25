import RelaxedCollatz.Offsets
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section 4. A one-sided expansion with fixed step counts misses
arbitrarily long intervals even when all positive units are allowed. -/

namespace RelaxedCollatz

/-- Integer form of the sign argument. Each step preserves being strictly
below the reference trajectory with all additive terms omitted. -/
theorem Runs.strictBelow {x y a b : ℕ} (h : Runs x a b y) (M : ℕ) (hx : x < 2^b*M) :
    y < 3^a*M := by
  induction h generalizing M with
  | nil => simpa using hx
  | @up x y a b _ ih =>
    rw [pow_succ,mul_assoc]
    apply ih
    rw [mul_left_comm]
    omega
  | @down x y a b _ ih =>
    rw [pow_succ',mul_assoc] at hx
    exact ih M ((Nat.mul_lt_mul_left (by decide : 0 < 2)).mp hx)

/-- Exact lower bound after the translation by 3·2^b·T. -/
theorem Runs.after_gap {x y a b : ℕ} (h : Runs x a b y) (hx : x%3 ≠ 0)
    (T : ℕ) (hy : 3^a*(3*T) ≤ y) :
    3^a*(2^b*(3*T)+1) ≤ 2^b*y := by
  have he : x ≠ 2^b*(3*T) := by
    intro e
    rw [e, mul_left_comm] at hx
    omega
  have hle : 2^b*(3*T)+1 ≤ x := by
    rcases lt_or_gt_of_ne he with hlt|hgt
    · exact False.elim (not_lt_of_ge hy (h.strictBelow _ hlt))
    · exact hgt
  obtain ⟨f,_,hf⟩ := h.exponents
  rw [← hf]
  exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.le_add_right _ _)

/-- The interval [3 p^k T, 3 p^k T + (p/q)^k) contains no endpoint
of a word with ka up steps and kb down steps from a unit. -/
theorem gap {a b k T x y : ℕ} (hx : x%3 ≠ 0) (h : Runs x (k*a) (k*b) y)
    (hy : 3*(3^a)^k*T ≤ y) :
    3*((3:ℚ)^a)^k*T + ((3:ℚ)^a/2^b)^k ≤ y := by
  rw [← pow_mul, mul_comm a k, show 3 * 3^(k*a) * T = 3^(k*a)*(3*T) by ring] at hy
  have h' : (3:ℚ)^(k*a)*(2^(k*b)*(3*T)+1) ≤ 2^(k*b)*y := by
    exact_mod_cast h.after_gap hx T hy
  rw [div_pow,← pow_mul,← pow_mul,mul_comm a k,mul_comm b k]
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

/-- For any prescribed length, a single k works at every positive T. -/
theorem unbounded_gaps {a b : ℕ} (hexp : 2^b < 3^a) (length : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ T x y : ℕ, 0 < T → x%3 ≠ 0 →
      Runs x (k*a) (k*b) y → 3*(3^a)^k*T ≤ y →
      3*(3^a)^k*T + length ≤ y := by
  have hr : (1:ℚ) < 3^a / 2^b :=
    (one_lt_div (by positivity)).mpr (by exact_mod_cast hexp)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((length:ℚ)+1) hr
  have hp : 0 < k := by
    by_contra! hk'
    rw [show k=0 by omega,pow_zero] at hk
    linarith [Nat.cast_nonneg (α:=ℚ) length]
  refine ⟨k,hp,?_⟩
  intro T x y _ hx h hy
  have h' : 3*((3:ℚ)^a)^k*T + length ≤ y := by linarith [gap hx h hy]
  exact_mod_cast h'

end RelaxedCollatz
