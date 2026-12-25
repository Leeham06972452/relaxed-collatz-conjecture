import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
A counted word is a path in the relaxed Collatz graph. Its two indices count
the occurrences of U and D, respectively. The downward constructor is indexed
by the doubled input, so a halving can never be applied to an odd integer.
-/

namespace RelaxedCollatz

/-- The graph on the positive integers, presented as a relation on ℕ. -/
def Step (x y : ℕ) : Prop :=
  0 < x ∧ (y = 3 * x + 1 ∨ (x % 2 = 0 ∧ y = x / 2))

/-- A finite sequence of allowed steps, possibly empty. -/
def Reach (x y : ℕ) : Prop := Relation.ReflTransGen Step x y

inductive Runs : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Runs x 0 0 x
  | up {x y a b} : Runs (3*x + 1) a b y → Runs x (a+1) b y
  | down {x y a b} : Runs x a b y → Runs (2*x) a (b+1) y

theorem Runs.reach {x a b y : ℕ} (h : Runs x a b y) (hx : 0 < x) : Reach x y := by
  induction h with
  | nil => exact .refl
  | up _ ih => exact .head ⟨hx, Or.inl rfl⟩ (ih (by omega))
  | down _ ih => exact .head ⟨hx, Or.inr ⟨by omega, by omega⟩⟩ (ih (by omega))

theorem Runs.append {x a b y i k z : ℕ} (h : Runs x a b y) (g : Runs y i k z) :
    Runs x (a+i) (b+k) z := by
  induction h with
  | nil => simpa using g
  | up _ ih => simpa only [Nat.succ_add] using (Runs.up (ih g))
  | down _ ih => simpa only [Nat.succ_add] using (Runs.down (ih g))

theorem Runs.halve (y b : ℕ) : Runs (2^b*y) 0 b y := by
  induction b with
  | zero => simpa using Runs.nil y
  | succ b ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact .down ih

theorem unit_double {y : ℕ} (hy : y % 3 ≠ 0) : (2*y) % 3 ≠ 0 := by omega

theorem unit_scale {y : ℕ} (b : ℕ) (hy : y % 3 ≠ 0) : (2^b*y) % 3 ≠ 0 := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact unit_double ih

/-- The recursion for membership in S(a,b), obtained by reading the first
letter. Bounds here are only pruning tests. The fuel counts remaining letters. -/
def wordAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, c => a == 0 && c == 0
  | _+1, 0, _, c => c == 0
  | n+1, a+1, b, c =>
    let p := 3^a
    if 2*c+1 < 3*p || (3*p-1)*2^b < 2*c || c % 3 == 0 then false
    else (p ≤ c && wordAux n a b (c-p)) ||
         (0 < b && c % 2 == 0 && wordAux n (a+1) (b-1) (c/2))

def word (a b c : ℕ) : Bool := wordAux (a+b) a b c

theorem three_pow_odd (a : ℕ) : 3^a % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ, Nat.mul_mod, ih]

theorem wordAux_sound {n a b c x y : ℕ} (hc : wordAux n a b c = true)
    (he : 3^a*x + c = 2^b*y) : Runs x a b y := by
  induction n generalizing a b c x with
  | zero =>
    simp [wordAux] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp at he
    exact he.symm ▸ Runs.halve y b
  | succ n ih =>
    cases a with
    | zero =>
      simp [wordAux] at hc
      subst c
      simp at he
      exact he.symm ▸ Runs.halve y b
    | succ a =>
      simp only [wordAux] at hc
      split at hc
      · contradiction
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hle, hu⟩ | ⟨⟨hb, hc⟩, hd⟩
      · apply Runs.up
        apply ih hu
        rw [← he, pow_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc,
          Nat.add_sub_of_le hle]
      · cases b with
        | zero => omega
        | succ b =>
          rw [pow_succ' 2 b, Nat.mul_assoc] at he
          have hx : x % 2 = 0 := by
            have hm : (3^(a+1)*x) % 2 = 0 := by omega
            rw [Nat.mul_mod, three_pow_odd, one_mul, Nat.mod_mod] at hm
            exact hm
          have hx' : 2*(x/2) = x := by omega
          have hc' : 2*(c/2) = c := by omega
          have hh : Runs (x/2) (a+1) b y := by
            apply ih hd
            apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
            rw [Nat.mul_add, Nat.mul_left_comm 2, hx', hc', he, Nat.succ_sub_one]
          simpa only [hx'] using Runs.down hh

theorem word_sound {a b c x y : ℕ} (hc : word a b c = true)
    (he : 3^a*x + c = 2^b*y) : Runs x a b y :=
  wordAux_sound hc he

end RelaxedCollatz
