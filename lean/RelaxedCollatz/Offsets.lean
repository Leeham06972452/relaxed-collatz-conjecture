import RelaxedCollatz.Path

/-! The exponent-list description in Section 2, including the converse in (1).
The reduction proof only needs the sound direction supplied by word_sound.
Here we prove the full equivalence for the displayed mathematical set S. -/
namespace RelaxedCollatz

/-- For f = [f₁,…,fᵢ] this is ∑ 3^(i-ν) 2^(fν). -/
def offset : List ℕ → ℕ
  | [] => 0
  | k::ks => 3^ks.length * 2^k + offset ks

def Exponents (f : List ℕ) (a b : ℕ) : Prop :=
  f.length = a ∧ f.Pairwise (· ≤ ·) ∧ ∀ k ∈ f, k ≤ b

def S (a b : ℕ) : Set ℕ := {c | ∃ f, Exponents f a b ∧ offset f = c}

theorem offset_shift (f : List ℕ) (d : ℕ) :
    offset (f.map (d + ·)) = 2^d * offset f := by
  induction f with
  | nil => simp [offset]
  | cons k ks ih =>
    simp only [List.map_cons,offset,List.length_map,ih,pow_add]
    ring

theorem Runs.exponents {x a b y : ℕ} (h : Runs x a b y) :
    ∃ f, Exponents f a b ∧ 3^a*x + offset f = 2^b*y := by
  induction h with
  | nil => exact ⟨[],by simp [Exponents],by simp [offset]⟩
  | @up x y a b _ ih =>
    obtain ⟨f,⟨hlen,hpair,hmax⟩,he⟩ := ih
    refine ⟨0::f, ⟨by simp [hlen],List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hpair⟩,
      ?_⟩, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact Nat.zero_le _
      · exact hmax k hk
    · rw [offset,hlen,← he,pow_succ]
      ring
  | @down x y a b _ ih =>
    obtain ⟨f,⟨hlen,hpair,hmax⟩,he⟩ := ih
    refine ⟨f.map (1+·),⟨by simpa, List.pairwise_map.mpr
      (hpair.imp (fun h => Nat.add_le_add_left h 1)),?_⟩,?_⟩
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
      have := hmax i hi
      omega
    · rw [offset_shift,pow_succ' 2 b, mul_assoc 2 (2^b), ← he]
      ring

theorem exponents_run {f : List ℕ} {x y b : ℕ}
    (hord : f.Pairwise (· ≤ ·)) (hb : ∀ k ∈ f, k ≤ b)
    (he : 3^f.length*x + offset f = 2^b*y) : Runs x f.length b y := by
  cases f with
  | nil =>
    simp [offset] at he
    exact he.symm ▸ Runs.halve y b
  | cons k ks =>
    obtain ⟨hmin,hpair⟩ := List.pairwise_cons.mp hord
    let gs := ks.map (· - k)
    have hgs : gs.length = ks.length := List.length_map _
    have hshift : gs.map (k+·) = ks := by
      unfold gs
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (l:=ks) (fun j hj =>
        Nat.add_sub_of_le (hmin j hj))).trans (List.map_id ks)
    have hoff : offset ks = 2^k * offset gs := by
      rw [← offset_shift,hshift]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (hb k List.mem_cons_self)
    rw [List.length_cons,offset,hoff,pow_add 2 k d] at he
    have hxd : 2^k ∣ x := by
      apply ((show Nat.Coprime 2 3 by decide).pow_left k |>.pow_right (ks.length+1)).dvd_of_dvd_mul_left
      have ht : 2^k ∣ 3^ks.length * 2^k + 2^k * offset gs :=
        Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
      exact (Nat.dvd_add_iff_left ht).mpr (by rw [he, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := hxd
    have ho : gs.Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (hpair.imp (fun h => Nat.sub_le_sub_right h k))
    have hd : ∀ i ∈ gs, i ≤ d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := hb j (List.mem_cons_of_mem _ hj)
      omega
    have hnew : 3^gs.length*(3*u+1) + offset gs = 2^d*y := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^k)
      rw [hgs,← mul_assoc _ (2^d),← he,pow_succ]
      ring
    have ht := exponents_run ho hd hnew
    simpa [hgs] using (Runs.halve u k).append (Runs.up ht)
termination_by f.length
decreasing_by subst f; simp

/-- Equation (1). The equality version records nonnegativity explicitly. -/
theorem runs_iff_offset {x a b y : ℕ} :
    Runs x a b y ↔ ∃ c ∈ S a b, 3^a*x+c = 2^b*y := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := h.exponents
    exact ⟨offset f,⟨f,hf,rfl⟩,he⟩
  · rintro ⟨c,⟨f,⟨rfl,ho,hb⟩,rfl⟩,he⟩
    exact exponents_run ho hb he

end RelaxedCollatz
