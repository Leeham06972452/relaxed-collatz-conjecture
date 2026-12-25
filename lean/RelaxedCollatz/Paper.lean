import RelaxedCollatz.Theorem
import RelaxedCollatz.Table

/-! The statements of the paper with the unscaled variables r and d. -/
namespace RelaxedCollatz.Paper

def ρ : ℚ := 133 / 200

/-- An interval stored as [L+100,H+100] represents [L/200,H/200]. -/
def window (W : Windows) (x : ℕ) (d : ℚ) : Prop :=
  ∃ I ∈ row W (x % 128), (I.lo - 100 : ℚ)/200 ≤ d ∧ d ≤ (I.hi - 100 : ℚ)/200

def distance (x y : ℕ) (r : ℚ) := r*y - x - 1/2

theorem window_iff {W : Windows} {x y : ℕ} {r : ℚ} :
    window W x (distance x y r) ↔ InWindow W x (coord x y (200*r)) := by
  unfold window distance InWindow Band.has coord
  constructor <;> rintro ⟨I,hI,hl,hh⟩ <;> exact ⟨I,hI,by linarith,by linarith⟩

theorem rescale (a b : ℕ) : 200 * ratio a b = scale a b := by
  unfold scale ratio
  ring

/-- A prefix and suffix as in Section 2. Their offset lists are recovered
by runs_iff_offset. The middle vertices are X and Y. -/
def admissible (W : Windows) (x y : ℕ) (r : ℚ) (B : ℕ) : Prop :=
  ∃ i k j w X Y : ℕ, 1 ≤ i+j ∧ i+j ≤ 15 ∧ i+j ≤ B ∧ k+w ≤ 24 ∧
    0 < X ∧ 0 < Y ∧ Y%3 ≠ 0 ∧ Runs x i k X ∧ Runs Y j w y ∧
    let r' := r * 3^(i+j) / 2^(k+w)
    ρ ≤ r' ∧ window W X (distance X Y r')

theorem admissible_of_bridge {W : Windows} {x y B : ℕ} {r : ℚ}
    (h : Bridge W x y (200*r) B) : admissible W x y r B := by
  obtain ⟨p,X,Y,h₁,h₂,h₃,h₄,hX,hY,ha,hb,ht,hz⟩ := h
  have he : smaller p (200*r) = 200*(r*3^(p.i+p.j)/2^(p.k+p.w)) := by
    unfold smaller Pair.h Pair.m
    ring
  rw [he] at ht hz
  exact ⟨p.i,p.k,p.j,p.w,X,Y,h₁,h₂,h₃,h₄,hX,by omega,hY,ha,hb,
    by unfold ρ; linarith,window_iff.mpr hz⟩

/-- Lemma 2.2(1), including both ends of every closed vertical interval. -/
theorem finite_covering {W : Windows} {D : Oracle} (hv : verify W D = true)
    {x y : ℕ} {r : ℚ} (hx : 0 < x) (hy : y%3 ≠ 0)
    (hl : ρ ≤ r) (hh : r < 2*ρ) (hz : window W x (distance x y r)) :
    admissible W x y r 15 := by
  unfold ρ at hl hh
  exact admissible_of_bridge (cover_large hv hx hy (by linarith) (by linarith)
    (window_iff.mp hz))

/-- Lemma 2.2(2). In the exceptional case the offset is one of the
sixteen in the table and belongs to S(a,b) by its printed exponent list. -/
theorem small_covering {W : Windows} {D : Oracle} (hv : verify W D = true)
    {x y a b : ℕ} (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a) (hu : a ≤ 16)
    (hl : ρ ≤ ratio a b) (hh : ratio a b < 2*ρ)
    (hz : window W x (distance x y (ratio a b))) :
    admissible W x y (ratio a b) (a-2) ∨
      ∃ c ∈ S a b, (a,c) ∈ table ∧ 3^a*x+c = 2^b*y := by
  unfold ρ at hl hh
  rw [window_iff, rescale] at hz
  have hl' : 133 ≤ scale a b := by rw [← rescale]; linarith
  have hh' : scale a b < 266 := by rw [← rescale]; linarith
  rcases cover_small hv hx hy ha hu hl' hh' hz with h | ⟨c,hc,_,he⟩
  · exact .inl (admissible_of_bridge (by rwa [rescale]))
  · have h := table_mem hc
    simp only [verify,Bool.and_eq_true] at hv
    rw [base_eq hv.1.2 ha hu hl' hh'] at h
    exact .inr ⟨c,h,hc,he⟩

/-- Proposition 1.2 without changing the scale of the windows. -/
theorem reachability_criterion {W : Windows} {D : Oracle} (hv : verify W D = true)
    {x y a b : ℕ} (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hr : ρ ≤ ratio a b) (hz : window W x (distance x y (ratio a b))) :
    Runs x a b y := by
  rw [window_iff, rescale] at hz
  unfold ρ at hr
  exact criterion hv hx hy ha (by rw [← rescale]; linarith) hz

end RelaxedCollatz.Paper
