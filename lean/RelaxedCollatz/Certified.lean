import RelaxedCollatz.Covering

namespace RelaxedCollatz

/-- Interface for the two parts of Lemma 2.2. -/
structure Certified (W : Windows) : Prop where
  win : windowsOK W = true
  base : basesOK = true
  large : ∀ {x y : ℕ} {t : ℚ}, 0 < x → y % 3 ≠ 0 →
    133 ≤ t → t < 266 → InWindow W x (coord x y t) → Bridge W x y t 15
  small : ∀ {x y a b : ℕ}, 0 < x → y % 3 ≠ 0 → 2 ≤ a → a ≤ 16 →
    133 ≤ scale a b → scale a b < 266 → InWindow W x (coord x y (scale a b)) →
    Bridge W x y (scale a b) (a-2) ∨
      ∃ c, (a,c) ∈ table ∧ word a b c = true ∧ 3^a*x+c = 2^b*y

end RelaxedCollatz
