import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The strip subtraction in Section 3. All coordinates are rational. To avoid
any inference from a sampled grid, we keep the horizontal intervals closed
on the left and open on the right. Vertically we allow either convention,
chosen once at the initial point. Every point in a nontrivial closed
window belongs to one of its two half-open versions.
-/

namespace RelaxedCollatz

def Inside (side : Bool) (z l h : ℚ) : Prop :=
  if side then l ≤ z ∧ z < h else l < z ∧ z ≤ h

namespace Inside
variable {s : Bool} {z l h l' h' : ℚ}

theorem bounds (hz : Inside s z l h) : l ≤ z ∧ z ≤ h := by
  cases s <;> simp [Inside] at hz <;> exact ⟨by linarith, by linarith⟩

theorem width (hz : Inside s z l h) : l < h := by
  cases s <;> simp [Inside] at hz <;> linarith

theorem widen (hz : Inside s z l h) (hl : l' ≤ l) (hh : h ≤ h') :
    Inside s z l' h' := by
  cases s <;> simp [Inside] at hz ⊢ <;> constructor <;> linarith

theorem choose (hw : l < h) (h₁ : l ≤ z) (h₂ : z ≤ h) : ∃ s, Inside s z l h := by
  rcases h₂.eq_or_lt with rfl | hz
  · exact ⟨false, hw, le_rfl⟩
  · exact ⟨true, h₁, hz⟩

theorem split (hz : Inside s z l h) (miss : ¬ Inside s z l' h') :
    Inside s z l l' ∨ Inside s z h' h := by
  cases s <;> simp only [Inside, Bool.false_eq_true, if_false, if_true] at hz miss ⊢
  · by_cases hx : z ≤ l'
    · exact Or.inl ⟨hz.1, hx⟩
    · exact Or.inr ⟨lt_of_not_ge (fun h => miss ⟨lt_of_not_ge hx, h⟩), hz.2⟩
  · by_cases hx : z < l'
    · exact Or.inl ⟨hz.1, hx⟩
    · exact Or.inr ⟨le_of_not_gt (fun h => miss ⟨le_of_not_gt hx, h⟩), hz.2⟩

end Inside

structure Line where
  c : ℚ
  m : ℚ

def Line.atX (f : Line) (t : ℚ) : ℚ := f.c + f.m*t

structure Strip where
  start : ℚ
  lo : Line
  hi : Line

def Strip.covers (g : Strip) (s : Bool) (t z : ℚ) : Prop :=
  g.start ≤ t ∧ Inside s z (g.lo.atX t) (g.hi.atX t)

structure RangeQ where
  a : ℚ
  b : ℚ

namespace RangeQ

def has (I : RangeQ) (t : ℚ) := I.a ≤ t ∧ t < I.b

/-- Restrict to the region k t < d, keeping the left endpoint. -/
def cut (I : RangeQ) (k d : ℚ) : RangeQ :=
  if 0 < k then ⟨I.a, min I.b (d/k)⟩
  else if k < 0 then ⟨max I.a (d/k), I.b⟩
  else if 0 < d then I else ⟨0,0⟩

theorem cut_in {I : RangeQ} {k d t : ℚ} (ht : I.has t) (h : k*t < d) :
    (I.cut k d).has t := by
  rw [mul_comm] at h
  unfold cut
  split
  next hk => exact ⟨ht.1, lt_min ht.2 ((lt_div_iff₀ hk).mpr h)⟩
  split
  next hk => exact ⟨max_le ht.1 ((div_lt_iff_of_neg hk).mpr h).le, ht.2⟩
  next hn =>
    have : k = 0 := by linarith
    subst k
    rw [mul_zero] at h
    simpa [h] using ht

theorem cut_out {I : RangeQ} {k d t : ℚ} (ht : (I.cut k d).has t) :
    I.has t ∧ k*t ≤ d := by
  unfold cut at ht
  rw [mul_comm]
  split at ht
  next hk =>
    have h := lt_min_iff.mp ht.2
    exact ⟨⟨ht.1, h.1⟩, ((lt_div_iff₀ hk).mp h.2).le⟩
  split at ht
  next hk =>
    have h := max_le_iff.mp ht.1
    exact ⟨⟨h.1, ht.2⟩, (div_le_iff_of_neg hk).mp h.2⟩
  next hn =>
    have : k = 0 := by linarith
    subst k
    split at ht
    · exact ⟨ht, by rw [mul_zero]; linarith⟩
    · exact False.elim (not_lt_of_ge ht.1 ht.2)

/-- Cut at the intersection of two affine functions. -/
def clip (I : RangeQ) (f g : Line) : RangeQ := I.cut (f.m-g.m) (g.c-f.c)

theorem clip_in {I : RangeQ} {f g : Line} {t : ℚ} (ht : I.has t)
    (h : f.atX t < g.atX t) : (I.clip f g).has t := by
  apply cut_in ht
  unfold Line.atX at h
  linarith

theorem clip_out {I : RangeQ} {f g : Line} {t : ℚ} (ht : (I.clip f g).has t) :
    I.has t ∧ f.atX t ≤ g.atX t := by
  obtain ⟨h, h'⟩ := cut_out ht
  refine ⟨h, ?_⟩
  unfold Line.atX
  linarith

end RangeQ

structure Trap where
  base : RangeQ
  lo : Line
  hi : Line

def Trap.has (p : Trap) (s : Bool) (t z : ℚ) : Prop :=
  p.base.has t ∧ Inside s z (p.lo.atX t) (p.hi.atX t)

/-- The only pieces kept have positive vertical width for some t. -/
def keep (I : RangeQ) (l h : Line) : List Trap :=
  let J := I.clip l h
  if J.a < J.b then [⟨J,l,h⟩] else []

theorem keep_sound {I : RangeQ} {l h : Line} {s : Bool} {t z : ℚ}
    (ht : I.has t) (hz : Inside s z (l.atX t) (h.atX t)) :
    ∃ p ∈ keep I l h, p.has s t z := by
  have hj := RangeQ.clip_in ht hz.width
  have hlt := lt_of_le_of_lt hj.1 hj.2
  simp only [keep, if_pos hlt]
  exact ⟨_, List.mem_singleton_self _, hj, hz⟩

def overlap (p : Trap) (g : Strip) : RangeQ :=
  let I : RangeQ := ⟨max p.base.a g.start, p.base.b⟩
  (I.clip g.lo p.hi).clip p.lo g.hi

/-- The two side pieces and the two pieces below and above the strip. -/
def subtract (p : Trap) (g : Strip) : List Trap :=
  let J := overlap p g
  if J.a < J.b then
    (if p.base.a < J.a then [⟨⟨p.base.a, J.a⟩, p.lo, p.hi⟩] else []) ++
    (if J.b < p.base.b then [⟨⟨J.b, p.base.b⟩, p.lo, p.hi⟩] else []) ++
    keep J p.lo g.lo ++ keep J g.hi p.hi
  else [p]

theorem subtract_sound {p : Trap} {g : Strip} {s : Bool} {t z : ℚ}
    (hp : p.has s t z) (hg : ¬ g.covers s t z) :
    ∃ q ∈ subtract p g, q.has s t z := by
  let J := overlap p g
  unfold subtract
  dsimp only
  split
  · simp only [List.mem_append]
    by_cases h₁ : t < J.a
    · have h := lt_of_le_of_lt hp.1.1 h₁
      refine ⟨⟨⟨p.base.a, J.a⟩, p.lo, p.hi⟩, .inl (.inl (.inl ?_)), ⟨hp.1.1, h₁⟩, hp.2⟩
      simp [J] at h ⊢
      exact h
    by_cases h₂ : J.b ≤ t
    · have h := lt_of_le_of_lt h₂ hp.1.2
      refine ⟨⟨⟨J.b, p.base.b⟩, p.lo, p.hi⟩, .inl (.inl (.inr ?_)), ⟨h₂, hp.1.2⟩, hp.2⟩
      simp [J] at h ⊢
      exact h
    have hj : J.has t := ⟨le_of_not_gt h₁, lt_of_not_ge h₂⟩
    have hg' : g.start ≤ t := by
      have h := (RangeQ.clip_out (RangeQ.clip_out hj).1).1.1
      exact (max_le_iff.mp h).2
    rcases hp.2.split (fun h => hg ⟨hg', h⟩) with below | above
    · obtain ⟨q, hq, hw⟩ := keep_sound hj below
      exact ⟨q, .inl (.inr hq), hw⟩
    · obtain ⟨q, hq, hw⟩ := keep_sound hj above
      exact ⟨q, .inr hq, hw⟩
  · exact ⟨p, List.mem_singleton_self _, hp⟩

end RelaxedCollatz
