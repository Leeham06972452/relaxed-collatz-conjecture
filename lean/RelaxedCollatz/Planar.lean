import RelaxedCollatz.Rules

/-! Proof rules for trapezoids in the covering. -/
namespace RelaxedCollatz.Certificate

set_option maxHeartbeats 800000

def Big (n : Node) (a b : Fr) (l h : Edge) : Prop :=
  ∀ {x y : ℕ} {t : ℚ} {s : Bool}, 0 < x → y%3 ≠ 0 → 0 < t → n.fits x y →
    RowAt x s (point x y t) → a.val ≤ t → t < b.val →
    Inside s (point x y t) (l.eval t) (h.eval t) → Bridge windows x y t 15

theorem empty (n : Node) (a b : Fr) (l h : Edge)
    (e : edgeLe h l a = true) (f : edgeLe h l b = true) : Big n a b l h := by
  intro x y t s _ _ _ _ _ ha hb hz
  exact (not_lt_of_ge (interpolate ha hb e f) hz.width).elim

theorem splitAt (n : Node) (a b : Fr) (l h : Edge) (c : Fr)
    (ha : Big n a c l h) (hb : Big n c b l h) : Big n a b l h := by
  intro x y t s hx hy ht hn hr hl hu hz
  rcases lt_or_ge t c.val with e|e
  · exact ha hx hy ht hn hr hl e hz
  · exact hb hx hy ht hn hr e hu hz

theorem cut (n : Node) (a b : Fr) (l h : Edge)
    (r : Fr) (L H : Edge) (k : ℕ)
    (g : Solid n r L H k) (e : before r a = true)
    (bot : Big n a b l L) (top : Big n a b H h) : Big n a b l h := by
  intro x y t s hx hy ht hn hr ha hb hz
  by_cases hem : Inside s (point x y t) (L.eval t) (H.eval t)
  · obtain ⟨p,X,Y,hp,hm,_,rest⟩ :=
      g hx hy ht hn ((earlier e).trans ha) hem.bounds.1 hem.bounds.2
    exact ⟨p,X,Y,hp,hm,hm,rest⟩
  rcases hz.split hem with f|f
  · exact bot hx hy ht hn hr ha hb f
  · exact top hx hy ht hn hr ha hb f

def Separated (u : ℕ) (l h : Edge) : Bool :=
  l.m == 0 && h.m == 0 && (row windows u).all fun I =>
    Nat.ble (K*I.hi) l.c || Nat.ble h.c (K*I.lo)

theorem gap (n : Node) (a b : Fr) (l h L H : Edge)
    (hs : n.s = 7) (e : Separated n.u L H = true)
    (bot : Big n a b l L) (top : Big n a b H h) : Big n a b l h := by
  intro x y t s hx hy ht hn hr ha hb hz
  by_cases hem : Inside s (point x y t) (L.eval t) (H.eval t)
  · obtain ⟨I,hI,hz'⟩ := hr
    have hu : x%128 = n.u := by have h := hn.1; rw [hs] at h; exact h
    rw [hu] at hI
    simp only [Separated,Bool.and_eq_true,beq_iff_eq] at e
    have hsep := List.all_eq_true.mp e.2 I hI
    simp only [Edge.eval, e.1.1,e.1.2,Nat.cast_zero,zero_mul,add_zero] at hem
    simp only [Bool.or_eq_true,Nat.ble_eq] at hsep
    rcases hsep with f|f
    · have hh : (K:ℚ)*I.hi ≤ L.c := by exact_mod_cast f
      cases s <;> simp [Inside] at hem hz' <;> linarith
    · have hh : (H.c:ℚ) ≤ (K:ℚ)*I.lo := by exact_mod_cast f
      cases s <;> simp [Inside] at hem hz' <;> linarith
  rcases hz.split hem with f|f
  · exact bot hx hy ht hn hr ha hb f
  · exact top hx hy ht hn hr ha hb f

theorem fork2 (n : Node) (a b : Fr) (l h : Edge) (j k : Node)
    (hc : children n = [j,k]) (u : Big j a b l h) (v : Big k a b l h) :
    Big n a b l h := by
  intro x y t s hx hy ht hn hr ha hb hz
  obtain ⟨p,hp,hf⟩ := children_fits hn hy
  simp only [hc,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact u hx hy ht hf hr ha hb hz
  · exact v hx hy ht hf hr ha hb hz

theorem fork3 (n : Node) (a b : Fr) (l h : Edge) (j k m : Node)
    (hc : children n = [j,k,m])
    (u : Big j a b l h) (v : Big k a b l h) (w : Big m a b l h) :
    Big n a b l h := by
  intro x y t s hx hy ht hn hr ha hb hz
  obtain ⟨p,hp,hf⟩ := children_fits hn hy
  simp only [hc,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact u hx hy ht hf hr ha hb hz
  · exact v hx hy ht hf hr ha hb hz
  · exact w hx hy ht hf hr ha hb hz

end RelaxedCollatz.Certificate
