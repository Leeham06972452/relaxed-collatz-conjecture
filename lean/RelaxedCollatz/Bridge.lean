import RelaxedCollatz.Strips

namespace RelaxedCollatz

def scale (a b : ℕ) : ℚ := 200 * (2:ℚ)^b / 3^a

def coord (x y : ℕ) (t : ℚ) : ℚ := t*y - 200*x

def smaller (p : Pair) (t : ℚ) : ℚ := t*3^p.h/2^p.m

def Strip.hit (g : Strip) (t z : ℚ) : Prop :=
  g.start ≤ t ∧ g.lo.atX t ≤ z ∧ z ≤ g.hi.atX t

/-- A legal pair from the finite covering lemma with at most B up steps. -/
def Bridge (W : Windows) (x y : ℕ) (t : ℚ) (B : ℕ) : Prop :=
  ∃ (p : Pair) (X Y : ℕ), 1 ≤ p.h ∧ p.h ≤ 15 ∧ p.h ≤ B ∧ p.m ≤ 24 ∧
    0 < X ∧ Y % 3 ≠ 0 ∧ Runs x p.i p.k X ∧ Runs Y p.j p.w y ∧
    133 ≤ smaller p t ∧ InWindow W X (coord X Y (smaller p t))

theorem positive_suffix {p : Pair} {x y l : ℕ} {t : ℚ} (hx : 0 < x) (ht : 0 < t)
    (hl : (p.line l).atX t ≤ coord x y t) : p.e ≤ 2^p.w*y := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  simp only [Pair.line, Line.atX, coord] at hl
  have h : (p.e : ℚ)/2^p.w*t ≤ (y : ℚ)*t := by
    have hp : 0 ≤ ((200:ℚ)*p.c + 2^p.k*(l:ℚ))/3^p.i := by positivity
    linarith
  have h' := (div_le_iff₀ (by positivity : (0:ℚ) < 2^p.w)).mp (le_of_mul_le_mul_right h ht)
  rw [mul_comm] at h'
  exact_mod_cast h'

/-- Formula (3) in scaled coordinates. -/
theorem coord_identity {p : Pair} {x y X Y : ℕ} (t : ℚ) (l : ℕ)
    (hx : 3^p.i*x + p.c = 2^p.k*X) (hy : 3^p.j*Y + p.e = 2^p.w*y) :
    coord X Y (smaller p t) - l =
      (3:ℚ)^p.i/2^p.k * (coord x y t - (p.line l).atX t) := by
  have hx' : (3:ℚ)^p.i*x + p.c = 2^p.k*X := by exact_mod_cast hx
  have hy' : (3:ℚ)^p.j*Y + p.e = 2^p.w*y := by exact_mod_cast hy
  simp only [coord, smaller, Pair.h, Pair.m, pow_add, Pair.line, Line.atX]
  field_simp
  linear_combination 200 * (2:ℚ)^p.w * hx' + t * (3:ℚ)^p.i * hy'

theorem cut_sound {W : Windows} {D : Oracle} {n : Node} {x y B : ℕ} {t : ℚ} {g : Cut}
    (hf : n.fits x y) (hx : 0 < x) (hy : y % 3 ≠ 0) (ht : 0 < t)
    (hc : g ∈ cuts W D n) (hh : g.h ≤ B)
    (hg : g.strip.hit t (coord x y t)) :
    Bridge W x y t B := by
  obtain ⟨p, h, I, hI, rfl⟩ := cut_origin hc
  have v := valid_of_test h
  obtain ⟨hX,hm⟩ := v.prefixEq hf
  obtain ⟨Y,hu,hY⟩ := v.suffixEq hf hy (positive_suffix (p:=p) (l:=I.lo) hx ht hg.2.1)
  have hxp : 0 < p.X x := by
    have hn : 0 < 3^p.i*x + p.c := by positivity
    rw [hX] at hn
    exact Nat.pos_of_mul_pos_left hn
  refine ⟨p,p.X x,Y,v.hpos,v.hmax,hh,v.mmax,hxp,hu,word_sound v.first hX,
          word_sound v.last hY,?_,?_⟩
  · exact (le_div_iff₀ (by positivity : (0:ℚ) < 2^p.m)).mpr
      ((div_le_iff₀ (by positivity : (0:ℚ) < 3^p.h)).mp hg.1)
  · apply common_has hI (residue_mem hm)
    have hp : 0 < (3:ℚ)^p.i/2^p.k := by positivity
    constructor
    · rw [← sub_nonneg, coord_identity t I.lo hX hY]
      exact mul_nonneg hp.le (sub_nonneg.mpr hg.2.1)
    · rw [← sub_nonpos, coord_identity t I.hi hX hY]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hg.2.2)

end RelaxedCollatz
