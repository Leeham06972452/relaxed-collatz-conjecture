import RelaxedCollatz.Residues

namespace RelaxedCollatz

def meet (l r : List Band) : List Band :=
  l.flatMap fun I => r.filterMap fun J =>
    let L := max I.lo J.lo
    let H := min I.hi J.hi
    if L < H then some ⟨L,H⟩ else none

def common (W : Windows) : List ℕ → List Band
  | [] => [⟨0,500⟩]
  | u :: us => meet (row W u) (common W us)

theorem common_has {W : Windows} {us : List ℕ} {I : Band} {z : ℚ} {u : ℕ}
    (h : I ∈ common W us) (hu : u ∈ us) (hz : I.has z) :
    ∃ J ∈ row W u, J.has z := by
  induction us generalizing I with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨J,hJ,h⟩ := List.mem_flatMap.mp h
    obtain ⟨K,hK,h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · cases h
      simp only [Band.has, Nat.cast_max, Nat.cast_min, max_le_iff, le_min_iff] at hz
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨J,hJ,hz.1.1,hz.2.1⟩
      · exact ih hK hu ⟨hz.1.2,hz.2.2⟩
    · contradiction

/-- A record in cuts.txt.gz after the four residue indices. -/
structure Pair where
  i : ℕ
  k : ℕ
  c : ℕ
  j : ℕ
  w : ℕ
  e : ℕ
  deriving Repr

def Pair.h (p : Pair) := p.i + p.j
def Pair.m (p : Pair) := p.k + p.w
def Pair.X (p : Pair) (x : ℕ) := (3^p.i*x+p.c)/2^p.k

/-- Only checked records can remove points. In particular both integral
offsets must come from words. The suffix tests use residues before division,
so they also apply when the residue representative is smaller than e. -/
def Pair.valid (p : Pair) (n : Node) : Bool :=
  1 ≤ p.h && p.h ≤ 15 && p.m ≤ 24 &&
  p.k ≤ n.s && word p.i p.k p.c && word p.j p.w p.e &&
  (3^p.i*n.u+p.c) % 2^p.k == 0 &&
  (p.j == 0 || (p.j < n.t &&
   (2^p.w*n.v) % 3^p.j == p.e % 3^p.j &&
   (2^p.w*n.v) % 3^(p.j+1) != p.e % 3^(p.j+1)))

def Pair.windows (p : Pair) (W : Windows) (n : Node) : List Band :=
  common W (residues (n.s-p.k) (p.X n.u))

def Pair.line (p : Pair) (l : ℕ) : Line :=
  ⟨(200*p.c + 2^p.k*(l : ℚ))/3^p.i, (p.e : ℚ)/2^p.w⟩

def Pair.strip (p : Pair) (I : Band) : Strip :=
  ⟨133 * (2:ℚ)^p.m/3^p.h, p.line I.lo, p.line I.hi⟩

structure Cut where
  h : ℕ
  strip : Strip

abbrev Oracle := Node → List Pair

def cuts (W : Windows) (D : Oracle) (n : Node) : List Cut :=
  (D n).flatMap fun p =>
    if p.valid n then (p.windows W n).map fun I => ⟨p.h, p.strip I⟩
    else []

theorem cut_origin {W : Windows} {D : Oracle} {n : Node} {g : Cut}
    (hg : g ∈ cuts W D n) :
    ∃ p : Pair, p.valid n = true ∧ ∃ I ∈ p.windows W n, g = ⟨p.h,p.strip I⟩ := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hg
  split at hp
  next h =>
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hp
    exact ⟨p,h,I,hI,rfl⟩
  · contradiction

structure Valid (p : Pair) (n : Node) : Prop where
  hpos : 1 ≤ p.h
  hmax : p.h ≤ 15
  mmax : p.m ≤ 24
  ks : p.k ≤ n.s
  first : word p.i p.k p.c = true
  last : word p.j p.w p.e = true
  xdiv : (3^p.i*n.u+p.c) % 2^p.k = 0
  ydiv : p.j = 0 ∨ (p.j < n.t ∧ 2^p.w*n.v ≡ p.e [MOD 3^p.j] ∧
         ¬ 2^p.w*n.v ≡ p.e [MOD 3^(p.j+1)])

theorem valid_of_test {p : Pair} {n : Node} (h : p.valid n = true) : Valid p n := by
  simp only [Pair.valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,hm⟩,hk⟩,hf⟩,hl⟩,hd⟩,hy⟩
  exact ⟨hp,hq,hm,hk,hf,hl,hd,by simpa only [Nat.ModEq, and_assoc] using hy⟩

theorem Valid.prefixEq {p : Pair} {n : Node} {x y : ℕ} (v : Valid p n) (hf : n.fits x y) :
    3^p.i*x+p.c = 2^p.k*p.X x ∧ p.X x ≡ p.X n.u [MOD 2^(n.s-p.k)] := by
  have hx : x ≡ n.u [MOD 2^n.s] := hf.1 ▸ (Nat.mod_modEq x (2^n.s)).symm
  have hh := (hx.mul_left (3^p.i)).add_right p.c
  have hu : 2^p.k*p.X n.u = 3^p.i*n.u+p.c :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero v.xdiv)
  have he : 2^p.k*p.X x = 3^p.i*x+p.c :=
    Nat.mul_div_cancel' ((hh.dvd_iff (pow_dvd_pow 2 v.ks)).mpr ⟨_,hu.symm⟩)
  refine ⟨he.symm, Nat.ModEq.mul_left_cancel' (by positivity : 2^p.k ≠ 0) ?_⟩
  rw [he, hu, ← pow_add, Nat.add_sub_of_le v.ks]
  exact hh

theorem Valid.suffixEq {p : Pair} {n : Node} {x y : ℕ} (v : Valid p n) (hf : n.fits x y)
    (hy : y % 3 ≠ 0) (he : p.e ≤ 2^p.w*y) :
    ∃ Y, Y % 3 ≠ 0 ∧ 3^p.j*Y+p.e = 2^p.w*y := by
  rcases v.ydiv with h|⟨ht,hm,hn⟩
  · have hz : p.e = 0 := by
      have hw := v.last
      simp [h, word] at hw
      cases h' : p.w <;> simp [h', wordAux] at hw <;> exact hw
    exact ⟨_,unit_scale p.w hy,by simp [h,hz]⟩
  have hmod : y ≡ n.v [MOD 3^n.t] := hf.2 ▸ (Nat.mod_modEq y (3^n.t)).symm
  have hi := (hmod.mul_left (2^p.w)).of_dvd (pow_dvd_pow 3 ht)
  have hj := hi.of_dvd (pow_dvd_pow 3 (Nat.le_succ p.j))
  obtain ⟨Y,hY⟩ := (Nat.modEq_iff_exists_eq_add he).mp (hj.trans hm).symm
  refine ⟨Y, ?_, by rw [hY, add_comm]⟩
  intro hz
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hz
  apply hn
  apply hi.symm.trans
  rw [hY,hu,← Nat.mul_assoc,← pow_succ]
  exact Nat.ModEq.symm ((Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨_,rfl⟩)

end RelaxedCollatz
