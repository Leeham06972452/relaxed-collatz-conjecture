import RelaxedCollatz.Small

/-! A single recursive verification of the two parts of Lemma 2.2. -/
namespace RelaxedCollatz

/-- Remove the exterior of one window by cutting below and above it. -/
def restrictOne (A : List Trap) (I : Band) : List Trap :=
  let low : Strip := ⟨133, ⟨0,0⟩, ⟨I.lo,0⟩⟩
  let high : Strip := ⟨133, ⟨I.hi,0⟩, ⟨500,0⟩⟩
  (A.flatMap (subtract · low)).flatMap (subtract · high)

def restrict (W : Windows) (n : Node) (A : List Trap) : List Trap :=
  if n.s = 7 then (row W n.u).flatMap (restrictOne A) else A

def sweep {α : Type} (f : α → Cut → List α) (A : List α) (gs : List Cut) : List α :=
  gs.foldl (fun B g => B.flatMap (f · g)) A

def eraseStrip (p : Trap) (g : Cut) : List Trap := subtract p g.strip

/-- At a leaf, the planar check has finished. Check all remaining
small-exponent integer intervals directly. Exhausting the depth bound
while the planar check is unfinished always returns false. -/
def visit (W : Windows) (D : Oracle) : ℕ → Node → List Trap → List Slice → Bool
  | 0, _, _, _ => false
  | fuel+1, n, A, U =>
    let gs := cuts W D n
    let B := sweep eraseStrip (restrict W n A) gs
    let V := sweep trim U gs
    if B.isEmpty then V.all (leaf W n)
    else (children n).all (fun m => visit W D fuel m B V)

def initial (I : Band) : Trap := ⟨⟨133,266⟩,⟨I.lo,0⟩,⟨I.hi,0⟩⟩

/-- The unique b with 133 ≤ 200·2^b/3^a < 266, for 2 ≤ a ≤ 16.
The checker validates the bounds and a lemma below proves uniqueness. -/
def baseB (a : ℕ) : ℕ := ((133*3^a-1)/200).log2 + 1

def starts (I : Band) : List Slice :=
  (List.range 15).map fun j => slice I (j+2) (baseB (j+2))

def checkRoot (W : Windows) (D : Oracle) (n : Node) : Bool :=
  let I := hull (compatible W n)
  visit W D 15 n [initial I] (starts I)

def basesOK : Bool :=
  (List.range 15).all fun j =>
    let t := scale (j+2) (baseB (j+2))
    133 ≤ t && t < 266

def verify (W : Windows) (D : Oracle) : Bool :=
  windowsOK W && basesOK && roots.all (checkRoot W D)

theorem sweep_sound {α : Type} {f : α → Cut → List α} {A : List α} {gs : List Cut}
    {P : α → Prop} (ha : ∃ p ∈ A, P p)
    (hs : ∀ g ∈ gs, ∀ p, P p → ∃ q ∈ f p g, P q) :
    ∃ q ∈ sweep f A gs, P q := by
  induction gs generalizing A with
  | nil => exact ha
  | cons g gs ih =>
    obtain ⟨p,hp,hw⟩ := ha
    obtain ⟨q,hq,hv⟩ := hs g List.mem_cons_self p hw
    exact ih ⟨q,List.mem_flatMap.mpr ⟨p,hp,hq⟩,hv⟩
      (fun c hc => hs c (List.mem_cons_of_mem _ hc))

theorem restrict_sound {W : Windows} {n : Node} {x y : ℕ} {A : List Trap}
    {I : Band} {s : Bool} {t z : ℚ} (hf : n.fits x y) (hI : I ∈ row W (x%128))
    (hz : Inside s z I.lo I.hi) (ha : ∃ p ∈ A, p.has s t z) :
    ∃ p ∈ restrict W n A, p.has s t z := by
  unfold restrict
  split
  next hs =>
    have he : x%128 = n.u := by have h := hf.1; rw [hs] at h; exact h
    rw [he] at hI
    obtain ⟨p,hp,hw⟩ := ha
    have hl : ¬ Strip.covers ⟨133,⟨0,0⟩,⟨I.lo,0⟩⟩ s t z := by
      intro h
      have h' := h.2
      cases s <;> simp [Inside, Line.atX] at h' hz <;> linarith
    have hh : ¬ Strip.covers ⟨133,⟨I.hi,0⟩,⟨500,0⟩⟩ s t z := by
      intro h
      have h' := h.2
      cases s <;> simp [Inside, Line.atX] at h' hz <;> linarith
    obtain ⟨q,hq,hu⟩ := subtract_sound hw hl
    obtain ⟨r,hr,hv⟩ := subtract_sound hu hh
    exact ⟨r,List.mem_flatMap.mpr ⟨I,hI,List.mem_flatMap.mpr
      ⟨q,List.mem_flatMap.mpr ⟨p,hp,hq⟩,hr⟩⟩, hv⟩
  · exact ha

theorem visit_large {W : Windows} {D : Oracle} {k : ℕ} {n : Node}
    {A : List Trap} {U : List Slice} {x y : ℕ} {t : ℚ} {s : Bool} {I : Band}
    (hx : 0 < x) (hy : y%3 ≠ 0) (ht : 0 < t) (hI : I ∈ row W (x%128))
    (hz : Inside s (coord x y t) I.lo I.hi)
    (hf : n.fits x y) (ha : ∃ p ∈ A, p.has s t (coord x y t))
    (hv : visit W D k n A U = true) : Bridge W x y t 15 := by
  induction k generalizing n A U with
  | zero => simp [visit] at hv
  | succ k ih =>
    by_contra h
    have hb : ∃ q ∈ sweep eraseStrip (restrict W n A) (cuts W D n),
        q.has s t (coord x y t) := by
      apply sweep_sound (P:=fun q : Trap => q.has s t (coord x y t)) (restrict_sound hf hI hz ha)
      intro g hg p hp
      apply subtract_sound hp
      intro hg'
      have hg15 : g.h ≤ 15 := by
        obtain ⟨p,hp,I,_,rfl⟩ := cut_origin hg
        exact (valid_of_test hp).hmax
      exact h (cut_sound hf hx hy ht hg hg15 ⟨hg'.1,hg'.2.bounds⟩)
    rw [visit] at hv
    split at hv
    next he =>
      rw [List.isEmpty_iff.mp he] at hb
      simp at hb
    next =>
      obtain ⟨m,hm,hfit⟩ := children_fits hf hy
      exact h (ih hfit hb (List.all_eq_true.mp hv m hm))

def SmallResult (W : Windows) (x y a b c : ℕ) : Prop :=
  Bridge W x y (scale a b) (a-2) ∨ ((a,c) ∈ table ∧ word a b c = true)

theorem visit_small {W : Windows} {D : Oracle} {k : ℕ} {n : Node}
    {A : List Trap} {U : List Slice} {x y a b c : ℕ}
    (hx : 0 < x) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hz : InWindow W x (coord x y (scale a b)))
    (hc : factor a * coord x y (scale a b) = c) (he : 3^a*x+c = 2^b*y)
    (hf : n.fits x y) (hu : ∃ u ∈ U, u.has a b c)
    (hv : visit W D k n A U = true) : SmallResult W x y a b c := by
  induction k generalizing n A U with
  | zero => simp [visit] at hv
  | succ k ih =>
    by_cases h : Bridge W x y (scale a b) (a-2)
    · exact .inl h
    have hb : ∃ v ∈ sweep trim U (cuts W D n), v.has a b c := by
      apply sweep_sound (P:=fun v : Slice => v.has a b c) hu
      intro g hg u hw
      apply trim_sound hw hc
      rintro ⟨h₁,h₂⟩
      exact h (cut_sound hf hx hy (by unfold scale; positivity) hg (by omega) h₂)
    rw [visit] at hv
    split at hv
    · obtain ⟨v,hv',hw⟩ := hb
      exact .inr (leaf_sound hf hw hz hc he hy ha (List.all_eq_true.mp hv v hv'))
    · obtain ⟨m,hm,hfit⟩ := children_fits hf hy
      exact ih hfit hb (List.all_eq_true.mp hv m hm)

end RelaxedCollatz
