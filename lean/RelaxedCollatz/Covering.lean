import RelaxedCollatz.Check

namespace RelaxedCollatz

/-- Increasing the halving count by one doubles the horizontal coordinate. -/
theorem scale_succ (a b : ℕ) : scale a (b+1) = 2 * scale a b := by
  simp only [scale, pow_succ]
  ring

theorem scale_unique {a b k : ℕ} (hb : 133 ≤ scale a b) (hk : scale a k < 266) :
    k ≤ b := by
  by_contra! h
  have he : scale a (b+1) ≤ scale a k := by
    unfold scale
    gcongr
    · norm_num
    · exact h
  rw [scale_succ] at he
  linarith

theorem base_eq (hb : basesOK = true) {a b : ℕ} (ha : 2 ≤ a) (hu : a ≤ 16)
    (hl : 133 ≤ scale a b) (hh : scale a b < 266) : baseB a = b := by
  have h := List.all_eq_true.mp hb (a-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact le_antisymm (scale_unique hl h.2) (scale_unique h.1 hh)

theorem scaled_eq (a b x y : ℕ) :
    factor a * coord x y (scale a b) + 3^a*(x:ℚ) = 2^b*(y:ℚ) := by
  unfold factor coord scale
  field_simp
  ring

theorem offset_exists {x y a b : ℕ} (hz : 0 ≤ coord x y (scale a b)) :
    ∃ c : ℕ, factor a * coord x y (scale a b) = c ∧ 3^a*x+c = 2^b*y := by
  have hp : 0 ≤ factor a := by unfold factor; positivity
  have he := scaled_eq a b x y
  have hle : 3^a * x ≤ 2^b * y := by
    have h : 3^a*(x:ℚ) ≤ 2^b*(y:ℚ) := by linarith [mul_nonneg hp hz]
    exact_mod_cast h
  refine ⟨2^b*y-3^a*x, ?_, Nat.add_sub_of_le hle⟩
  rw [Nat.cast_sub hle]
  push_cast
  linarith

/-- Lemma 2.2(1). The oracle is arbitrary. A successful check forces
a reduction at every point of the closed windows, including endpoints. -/
theorem cover_large {W : Windows} {D : Oracle} (hv : verify W D = true)
    {x y : ℕ} {t : ℚ} (hx : 0 < x) (hy : y % 3 ≠ 0)
    (hl : 133 ≤ t) (hh : t < 266) (hz : InWindow W x (coord x y t)) :
    Bridge W x y t 15 := by
  obtain ⟨⟨hw,_⟩,hr⟩ := (by simpa only [verify,Bool.and_eq_true] using hv :
    (windowsOK W = true ∧ basesOK = true) ∧ roots.all (checkRoot W D) = true)
  obtain ⟨n,hn,hf⟩ := root_fits x y
  obtain ⟨I,hI,hz⟩ := hz
  have hlt : (I.lo:ℚ) < I.hi := by exact_mod_cast ((windowOK hw x).2 I hI).2.1
  obtain ⟨s,hs⟩ := Inside.choose hlt hz.1 hz.2
  obtain ⟨h₁,h₂⟩ := hull_bounds (compatible_mem hf hI)
  apply visit_large hx hy (by linarith) hI hs hf _ (List.all_eq_true.mp hr n hn)
  refine ⟨_,List.mem_singleton_self _,⟨hl,hh⟩,?_⟩
  simp only [initial,Line.atX,zero_mul,add_zero]
  exact hs.widen (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Lemma 2.2(2). Only blocks leaving at least two up steps are used.
An uncovered integral offset is certified directly by Table 1. -/
theorem cover_small {W : Windows} {D : Oracle} (hv : verify W D = true)
    {x y a b : ℕ} (hx : 0 < x) (hy : y % 3 ≠ 0) (ha : 2 ≤ a) (hu : a ≤ 16)
    (hl : 133 ≤ scale a b) (hh : scale a b < 266)
    (hz : InWindow W x (coord x y (scale a b))) :
    Bridge W x y (scale a b) (a-2) ∨
      ∃ c, (a,c) ∈ table ∧ word a b c = true ∧ 3^a*x+c = 2^b*y := by
  simp only [verify,Bool.and_eq_true] at hv
  obtain ⟨n,hn,hf⟩ := root_fits x y
  obtain ⟨I,hI,hzI⟩ := hz
  obtain ⟨c,hc,he⟩ := offset_exists (le_trans (by positivity) hzI.1)
  let J := hull (compatible W n)
  have hJ : J.has (coord x y (scale a b)) := by
    have hb := hull_bounds (compatible_mem hf hI)
    exact ⟨le_trans (by exact_mod_cast hb.1) hzI.1,le_trans hzI.2 (by exact_mod_cast hb.2)⟩
  have hs : slice J a b ∈ starts J := by
    refine List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel ha,base_eq hv.1.2 ha hu hl hh]
  have r := visit_small hx hy ha ⟨I,hI,hzI⟩ hc he hf
    (U:=starts J) ⟨_,hs,slice_has hJ hc⟩ (List.all_eq_true.mp hv.2 n hn)
  exact r.imp_right (fun h => ⟨c,h.1,h.2,he⟩)

end RelaxedCollatz
