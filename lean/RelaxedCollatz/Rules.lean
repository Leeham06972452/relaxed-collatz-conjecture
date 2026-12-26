import RelaxedCollatz.Windows

/-!
Checked building blocks for certificate proofs. We use T = 200 r, and
Z = K T y - 200 K x. All slopes and intercepts are natural numbers.
A fraction is stored with its denominator minus one.
-/
namespace RelaxedCollatz.Certificate

set_option maxHeartbeats 1400000

def K : ℕ := 240734712102912
theorem kpos : (0:ℚ) < K := by exact_mod_cast (by decide : 0 < K)

structure Fr where
  n : ℕ
  d : ℕ

def Fr.val (a : Fr) : ℚ := a.n / ((a.d:ℚ)+1)

structure Edge where
  c : ℕ
  m : ℕ

def Edge.eval (l : Edge) (t : ℚ) : ℚ := l.c + l.m*t

def before (a b : Fr) : Bool :=
  Nat.ble (Nat.mul a.n (Nat.succ b.d)) (Nat.mul b.n (Nat.succ a.d))

theorem earlier {a b : Fr} (e : before a b = true) : a.val ≤ b.val := by
  have hn : a.n*(b.d+1) ≤ b.n*(a.d+1) := Nat.le_of_ble_eq_true e
  exact (div_le_div_iff₀ (by positivity : 0 < (a.d:ℚ)+1)
    (by positivity : 0 < (b.d:ℚ)+1)).mpr (by exact_mod_cast hn)

def edgeLe (l h : Edge) (t : Fr) : Bool :=
  Nat.ble (Nat.add (Nat.mul l.c (Nat.succ t.d)) (Nat.mul l.m t.n))
          (Nat.add (Nat.mul h.c (Nat.succ t.d)) (Nat.mul h.m t.n))

theorem edge_le {l h : Edge} {t : Fr} (e : edgeLe l h t = true) :
    l.eval t.val ≤ h.eval t.val := by
  have hn : l.c*(t.d+1)+l.m*t.n ≤ h.c*(t.d+1)+h.m*t.n := Nat.le_of_ble_eq_true e
  unfold Edge.eval Fr.val
  field_simp
  rw [mul_comm _ (h.c:ℚ), mul_comm _ (h.m:ℚ)]
  exact_mod_cast hn

theorem interpolate {l h : Edge} {a b : Fr} {t : ℚ}
    (ha : a.val ≤ t) (hb : t < b.val)
    (h₁ : edgeLe h l a = true) (h₂ : edgeLe h l b = true) :
    h.eval t ≤ l.eval t := by
  have e₁ := edge_le h₁
  have e₂ := edge_le h₂
  unfold Edge.eval at *
  rcases le_total (h.m:ℚ) l.m with hle | hle
  · linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr ha) (sub_nonneg.mpr hle)]
  · linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hle)]

def point (x y : ℕ) (t : ℚ) := (K:ℚ) * coord x y t

def RowAt (x : ℕ) (s : Bool) (z : ℚ) : Prop :=
  ∃ I ∈ row windows (x%128), Inside s z (K*I.lo) (K*I.hi)

/-- Each strip comes with an actual pair of words valid throughout the
residue class. The two vertical inequalities are inclusive. -/
def Solid (n : Node) (r : Fr) (l h : Edge) (k : ℕ) : Prop :=
  ∀ {x y : ℕ} {t : ℚ}, 0 < x → y%3 ≠ 0 → 0 < t → n.fits x y →
    r.val ≤ t → l.eval t ≤ point x y t → point x y t ≤ h.eval t →
    Bridge windows x y t k

def Shared (s u : ℕ) (I : Band) := I ∈ common windows (residues s u)

theorem shared (s u : ℕ) (I : Band)
    (e : (common windows (residues s u)).any
      (fun J => J.lo == I.lo && J.hi == I.hi) = true) : Shared s u I := by
  obtain ⟨⟨l,h⟩,hm,he⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact hm

theorem line_eq (p : Pair) (l : Edge) (i : ℕ)
    (ec : l.c * 3^p.i = K*(200*p.c+2^p.k*i)) (em : l.m*2^p.w = K*p.e) (t : ℚ) :
    l.eval t = K * (p.line i).atX t := by
  have hc : (l.c:ℚ)*3^p.i = K*((200:ℚ)*p.c+2^p.k*i) := by exact_mod_cast ec
  have hm : (l.m:ℚ)*2^p.w = (K:ℚ)*p.e := by exact_mod_cast em
  unfold Edge.eval Pair.line Line.atX
  dsimp only
  rw [mul_add, ← mul_assoc, ← mul_div_assoc, ← mul_div_assoc,
      ← hc, ← hm, mul_div_cancel_right₀ _ (by positivity : (3:ℚ)^p.i ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : (2:ℚ)^p.w ≠ 0)]

/-- The residue index of the transformed starting point can be reduced
before looking up the intersection. -/
theorem makeSolid (n : Node) (r : Fr) (l h : Edge) (k : ℕ)
    (p : Pair) (I : Band) (s u : ℕ)
    (v : p.valid n = true)
    (act : Shared s u I)
    (es : s = min (n.s-p.k) 7)
    (eu : u = p.X n.u % 2^s)
    (ek : k = p.h)
    (er : r.n * 3^p.h = 133*2^p.m*(r.d+1))
    (el : l.c * 3^p.i = K*(200*p.c+2^p.k*I.lo))
    (eh : h.c * 3^p.i = K*(200*p.c+2^p.k*I.hi))
    (em : l.m * 2^p.w = K*p.e)
    (ehm : h.m * 2^p.w = K*p.e) : Solid n r l h k := by
  have hi : I ∈ p.windows windows n := by
    unfold Shared residues at act
    unfold Pair.windows residues
    rw [eu, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (min_le_left s 7)), es] at act
    simpa only [min_eq_left (min_le_right (n.s-p.k) 7)] using act
  have hr : r.val = (p.strip I).start := by
    change (r.n:ℚ)/((r.d:ℚ)+1) = 133 * (2:ℚ)^p.m / 3^p.h
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast er)
  intro x y t hx hy ht hf hst hl hh
  rw [line_eq p l I.lo el em, point] at hl
  rw [line_eq p h I.hi eh ehm, point] at hh
  rw [hr] at hst
  have hg : (⟨p.h,p.strip I⟩ : Cut) ∈ cuts windows (fun _ => [p]) n := by
    apply List.mem_flatMap.mpr
    exact ⟨p,List.mem_singleton_self _,by rw [if_pos v]; exact List.mem_map.mpr ⟨I,hi,rfl⟩⟩
  exact cut_sound hf hx hy ht hg (le_of_eq ek.symm)
    ⟨hst,le_of_mul_le_mul_left hl kpos,le_of_mul_le_mul_left hh kpos⟩

end RelaxedCollatz.Certificate
