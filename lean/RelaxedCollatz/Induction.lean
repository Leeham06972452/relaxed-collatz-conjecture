import RelaxedCollatz.Covering

namespace RelaxedCollatz

theorem smaller_eq {a b : ℕ} {p : Pair} (ha : p.h ≤ a) (hb : p.m ≤ b) :
    smaller p (scale a b) = scale (a-p.h) (b-p.m) := by
  obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [smaller, scale, Nat.add_sub_cancel_left, pow_add]
  field_simp

theorem enough_halvings {a b : ℕ} {p : Pair}
    (ha : p.h ≤ a) (h : 133 ≤ smaller p (scale a b)) : p.m ≤ b := by
  by_contra! hb
  have h₁ : (3:ℚ)^p.h ≤ 3^a := pow_le_pow_right₀ (by norm_num) ha
  have h₂ : (2:ℚ)^b*2 ≤ 2^p.m := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hb
  unfold smaller scale at h
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  have he : 100 * (2:ℚ)^p.m * 3^a < 133 * 2^p.m * 3^a := by
    gcongr
    norm_num
  apply not_lt_of_ge h
  apply lt_of_le_of_lt _ he
  calc
    _ = 100 * ((2:ℚ)^b*2) * 3^p.h := by ring
    _ ≤ _ := by gcongr

/-- The normalized case of the induction step. -/
theorem normalized {W : Windows} {D : Oracle} (hv : verify W D = true)
    {a b x y : ℕ} (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hl : 133 ≤ scale a b) (hh : scale a b < 266)
    (hz : InWindow W x (coord x y (scale a b))) :
    Bridge W x y (scale a b) (a-2) ∨ Runs x a b y := by
  by_cases h : a ≤ 16
  · rcases cover_small hv hx hy ha h hl hh hz with hb | ⟨c,_,hc,he⟩
    · exact .inl hb
    · exact .inr (word_sound hc he)
  · obtain ⟨p,X,Y,h₁,h₂,_,hrest⟩ := cover_large hv hx hy hl hh hz
    exact .inl ⟨p,X,Y,h₁,h₂,by omega,hrest⟩

/-- Proposition 1.2. The outer induction decreases the number of up
steps. The inner induction first removes any extra final halvings. -/
theorem criterion {W : Windows} {D : Oracle} (hv : verify W D = true)
    {a b x y : ℕ} (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hr : 133 ≤ scale a b) (hz : InWindow W x (coord x y (scale a b))) :
    Runs x a b y := by
  induction a using Nat.strong_induction_on generalizing b x y with
  | h a ih =>
    suffices h : ∀ b y : ℕ, y%3 ≠ 0 → 133 ≤ scale a b →
        InWindow W x (coord x y (scale a b)) → Runs x a b y from h b y hy hr hz
    clear hy hr hz b y
    intro b
    induction b using Nat.strong_induction_on with
    | h b ib =>
      intro y hy hr hz
      by_cases hh : scale a b < 266
      · rcases normalized hv hx hy ha hr hh hz with h|h
        · obtain ⟨p,X,Y,hpos,_,hbound,_,hX,hY,h₁,h₂,ht,hd⟩ := h
          have hp : p.h ≤ a := by omega
          have hm := enough_halvings hp ht
          rw [smaller_eq hp hm] at ht hd
          have mid := ih (a-p.h) (by omega) hX hY (by omega) ht hd
          have whole := (h₁.append mid).append h₂
          unfold Pair.h Pair.m at *
          rwa [show p.i+(a-(p.i+p.j))+p.j = a by omega,
               show p.k+(b-(p.k+p.w))+p.w = b by omega] at whole
        · exact h
      · cases b with
        | zero =>
          have h₁ : (1:ℚ) ≤ 3^a := one_le_pow₀ (by norm_num)
          have h₂ : scale a 0 < 266 := by
            rw [scale, pow_zero,mul_one,div_lt_iff₀ (by positivity)]
            linarith
          contradiction
        | succ b =>
          rw [scale_succ] at hh hz
          have he : coord x y (2*scale a b) = coord x (2*y) (scale a b) := by
            simp only [coord, Nat.cast_mul, Nat.cast_ofNat]
            ring
          rw [he] at hz
          have h := ib b (Nat.lt_succ_self _) (2*y) (unit_double hy) (by linarith) hz
          exact h.append (Runs.down (Runs.nil y))

end RelaxedCollatz
