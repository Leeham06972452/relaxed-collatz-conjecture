import RelaxedCollatz.Paper
import RelaxedCollatz.Obstruction
import RelaxedCollatz.Verified

/-!
# On the Relaxed Collatz Conjecture

The main statements use only natural numbers and reachability in the graph
defined in RelaxedCollatz.Path. The kernel checks all steps, including
the proof of the finite covering in RelaxedCollatz.Verified.
-/

namespace RelaxedCollatz

/-- Proposition 1.2 in the scaled coordinates t = 200r, z = 200(d + 1/2). -/
theorem prescribed_counts {a b x y : ℕ}
    (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hr : 133 ≤ scale a b)
    (hz : InWindow Certificate.windows x (coord x y (scale a b))) :
    Runs x a b y :=
  criterion Certificate.verified hx hy ha hr hz

/-- Theorem 1.1. Every positive integer reaches every positive target
coprime to three by a finite sequence of relaxed Collatz steps. -/
theorem reach_coprime (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hc : Nat.Coprime w 3) :
    Reach n w :=
  of_verification Certificate.verified n w hn hw
    (Nat.prime_three.coprime_iff_not_dvd.mp hc.symm)

/-- Alekseyev's relaxed Collatz conjecture. -/
theorem relaxed_collatz (n : ℕ) (hn : 0 < n) : Reach n 1 :=
  reach_coprime n 1 hn (by decide) (by decide)

end RelaxedCollatz
