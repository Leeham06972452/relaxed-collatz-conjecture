import RelaxedCollatz.Fixed
import RelaxedCollatz.Plane0
import RelaxedCollatz.Plane1
import RelaxedCollatz.Plane2
import RelaxedCollatz.Plane3
import RelaxedCollatz.Plane4
import RelaxedCollatz.Plane5
import RelaxedCollatz.Plane6
import RelaxedCollatz.Plane7

namespace RelaxedCollatz.Certificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem planes (u : ℕ) (hu : u < 8) : PlaneAt u := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · unfold PlaneAt
    exact @Plane0.result
  · unfold PlaneAt
    exact @Plane1.result
  · unfold PlaneAt
    exact @Plane2.result
  · unfold PlaneAt
    exact @Plane3.result
  · unfold PlaneAt
    exact @Plane4.result
  · unfold PlaneAt
    exact @Plane5.result
  · unfold PlaneAt
    exact @Plane6.result
  · unfold PlaneAt
    exact @Plane7.result

/-- Lemma 2.2 for the given windows, with all subproofs checked by the kernel. -/
theorem verified : Certified windows := assemble planes fixed

end RelaxedCollatz.Certificate
