import RelaxedCollatz.Rules

/-! At a fixed exponent the vertical coordinate has integral numerator.
The congruences let us round both ends in a single arithmetic progression. -/
namespace RelaxedCollatz.Certificate
set_option maxHeartbeats 1000000

def Goal (x y a b c : ℕ) : Prop :=
  Bridge windows x y (scale a b) (a-2) ∨ ((a,c) ∈ table ∧ word a b c = true)

def Short (n : Node) (a b l h : ℕ) : Prop :=
  ∀ {x y c : ℕ}, 0 < x → y%3 ≠ 0 → n.fits x y →
    InWindow windows x (coord x y (scale a b)) →
    factor a * coord x y (scale a b) = c →
    3^a*x+c = 2^b*y → c%3 ≠ 0 → l ≤ c → c ≤ h → Goal x y a b c

def period (n : Node) (a b : ℕ) := 2^min n.s b * 3^min n.t a

def fitsC (n : Node) (a b d : ℕ) : Bool :=
  (d + 3^a*n.u) % 2^min n.s b == 0 &&
  d % 3^min n.t a == (2^b*n.v) % 3^min n.t a

theorem congrC {x y c n a b d} (hf : Node.fits n x y)
    (he : 3^a*x+c = 2^b*y) (hd : fitsC n a b d = true) :
    c ≡ d [MOD period n a b] := by
  obtain ⟨h₁,h₂⟩ := offset_mod hf he
  simp only [fitsC,Bool.and_eq_true,beq_iff_eq] at hd
  have hc : Nat.Coprime (2^min n.s b) (3^min n.t a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  exact ⟨Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3^a*n.u))
    ((Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.ModEq.symm hd.1)), h₂.trans (Nat.ModEq.symm hd.2)⟩

theorem tighten (n : Node) (a b l h L H : ℕ)
    (el : fitsC n a b L = true) (eh : fitsC n a b H = true)
    (e : Nat.blt L (l+period n a b) = true) (f : Nat.blt h (H+period n a b) = true)
    (sub : Short n a b L H) : Short n a b l h := by
  intro x y c hx hy hf hz hc he hu hl hh
  have eq := congrC hf he el
  have eq' := congrC hf he eh
  have e₁ : L < l+period n a b := Nat.le_of_ble_eq_true e
  have e₂ : h < H+period n a b := Nat.le_of_ble_eq_true f
  exact sub hx hy hf hz hc he hu (eq.symm.le_of_lt_add (by omega))
    (eq'.le_of_lt_add (by omega))

theorem miss (n : Node) (a b l h L : ℕ)
    (el : fitsC n a b L = true) (e : Nat.blt L (l+period n a b) = true)
    (f : Nat.blt h L = true) : Short n a b l h := by
  intro x y c _ _ hf _ _ he _ hl hh
  have e₁ : L < l+period n a b := Nat.le_of_ble_eq_true e
  have e₂ : h < L := Nat.le_of_ble_eq_true f
  have := (congrC hf he el).symm.le_of_lt_add (by omega)
  omega

theorem bisect (n : Node) (a b l h d : ℕ)
    (below : Short n a b l d) (above : Short n a b (d+1) h) : Short n a b l h := by
  intro x y c hx hy hf hz hc he hu hl hh
  rcases le_or_gt c d with e|e
  · exact below hx hy hf hz hc he hu hl e
  · exact above hx hy hf hz hc he hu e hh

theorem direct (n : Node) (a b c : ℕ)
    (hm : table.contains (a,c) = true) (hw : word a b c = true) : Short n a b c c := by
  intro x y z _ _ _ _ _ _ _ hl hh
  obtain rfl : z = c := le_antisymm hh hl
  exact .inr ⟨by simpa using hm,hw⟩

theorem divThree (n : Node) (a b c : ℕ) (hm : c%3 = 0) : Short n a b c c := by
  intro x y z _ _ _ _ _ _ hu hl hh
  exact (hu ((congrArg (·%3) (le_antisymm hh hl)).trans hm)).elim

def disjoint (a l h : ℕ) (I : Band) :=
  Nat.blt (I.hi*3^a) (200*l) || Nat.blt (200*h) (I.lo*3^a)

theorem outside (n : Node) (a b l h : ℕ)
    (e : (compatible windows n).all (disjoint a l h) = true) : Short n a b l h := by
  intro x y c _ _ hf hz hc _ _ hl hh
  obtain ⟨I,hI,h₁,h₂⟩ := hz
  have h : (I.lo:ℚ)*3^a ≤ 200*c ∧ (200:ℚ)*c ≤ I.hi*3^a := by
    rw [← hc]
    unfold factor
    constructor
    · linarith [mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℚ) ≤ 3^a)]
    · linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℚ) ≤ 3^a)]
  have hi : I.lo*3^a ≤ 200*c ∧ 200*c ≤ I.hi*3^a := by exact_mod_cast h
  have ex := List.all_eq_true.mp e I (compatible_mem hf hI)
  simp only [disjoint,Bool.or_eq_true,Nat.blt,Nat.ble_eq] at ex
  omega

theorem band (n : Node) (a b l h : ℕ) (r : Fr) (L H : Edge) (k : ℕ)
    (g : Solid n r L H k)
    (eh : Nat.ble (k+2) a = true)
    (er : Nat.ble (r.n * 3^a) (200 * 2^b * (r.d+1)) = true)
    (el : Nat.ble (L.c * 3^a + L.m * (200*2^b)) (K*200*l) = true)
    (eu : Nat.ble (K*200*h) (H.c * 3^a + H.m * (200*2^b)) = true) :
    Short n a b l h := by
  intro x y c hx hy hf _ hc _ _ hl hh
  have hk : k+2 ≤ a := Nat.le_of_ble_eq_true eh
  have hr : r.val ≤ scale a b := by
    have h' : r.n * 3^a ≤ 200 * 2^b * (r.d+1) := Nat.le_of_ble_eq_true er
    unfold Fr.val scale
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h')
  have hlo : L.c*3^a + L.m*(200*2^b) ≤ K*200*c :=
    (Nat.le_of_ble_eq_true el).trans (Nat.mul_le_mul_left _ hl)
  have hhi : K*200*c ≤ H.c*3^a + H.m*(200*2^b) :=
    (Nat.mul_le_mul_left _ hh).trans (Nat.le_of_ble_eq_true eu)
  have hz : point x y (scale a b) * 3^a = (K:ℚ)*200*c := by
    rw [← hc]
    unfold factor point
    ring
  have mul (f : Edge) : f.eval (scale a b) * 3^a =
      (f.c:ℚ)*3^a + f.m*(200*2^b) := by
    unfold Edge.eval scale
    field_simp
  have e₁ : L.eval (scale a b) ≤ point x y (scale a b) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 3^a)
    rw [mul,hz]
    exact_mod_cast hlo
  have e₂ : point x y (scale a b) ≤ H.eval (scale a b) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 3^a)
    rw [mul,hz]
    exact_mod_cast hhi
  obtain ⟨p,X,Y,h₁,h₂,h₃,rest⟩ := g hx hy (by unfold scale; positivity) hf hr e₁ e₂
  exact .inl ⟨p,X,Y,h₁,h₂,by omega,rest⟩

theorem cases2 (n : Node) (a b l h : ℕ) (j k : Node)
    (hc : children n = [j,k]) (u : Short j a b l h) (v : Short k a b l h) :
    Short n a b l h := by
  intro x y c hx hy hn hz hz' he hu hl hh
  obtain ⟨p,hp,hf⟩ := children_fits hn hy
  simp only [hc,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact u hx hy hf hz hz' he hu hl hh
  · exact v hx hy hf hz hz' he hu hl hh

theorem cases3 (n : Node) (a b l h : ℕ) (j k m : Node)
    (hc : children n = [j,k,m])
    (u : Short j a b l h) (v : Short k a b l h) (w : Short m a b l h) :
    Short n a b l h := by
  intro x y c hx hy hn hz hz' he hu hl hh
  obtain ⟨p,hp,hf⟩ := children_fits hn hy
  simp only [hc,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact u hx hy hf hz hz' he hu hl hh
  · exact v hx hy hf hz hz' he hu hl hh
  · exact w hx hy hf hz hz' he hu hl hh

end RelaxedCollatz.Certificate
