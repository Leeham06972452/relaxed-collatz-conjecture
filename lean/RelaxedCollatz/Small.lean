import RelaxedCollatz.Bridge

/-! The exceptional exponents in part (2) of Lemma 2.2. -/
namespace RelaxedCollatz

/-- Table 1. Each of the sixteen entries will also be tested by word. -/
def table : List (ℕ × ℕ) :=
  [(2,8),(2,10),(2,11),(2,14),(3,25),(3,28),(3,32),(3,34),
   (4,82),(5,245),(5,248),(5,253),(5,365),(7,2882),(9,18275),(9,21922)]

/-- At each small a we replay the same cuts with a fixed b.
The bounds l and r on the integral offset C are inclusive. -/
structure Slice where
  a : ℕ
  b : ℕ
  l : ℕ
  r : ℕ

def factor (a : ℕ) : ℚ := (3:ℚ)^a / 200

def Slice.has (u : Slice) (a b c : ℕ) : Prop :=
  u.a = a ∧ u.b = b ∧ u.l ≤ c ∧ c ≤ u.r

def slice (I : Band) (a b : ℕ) : Slice :=
  ⟨a,b,⌈factor a * I.lo⌉₊,⌊factor a * I.hi⌋₊⟩

theorem slice_has {I : Band} {a b c : ℕ} {z : ℚ} (h : I.has z)
    (hc : factor a * z = c) : (slice I a b).has a b c := by
  have hp : 0 < factor a := by unfold factor; positivity
  refine ⟨rfl,rfl,Nat.ceil_le.mpr ?_,Nat.le_floor ?_⟩
  · rw [← hc]; exact mul_le_mul_of_nonneg_left h.1 hp.le
  · rw [← hc]; exact mul_le_mul_of_nonneg_left h.2 hp.le

def trim (u : Slice) (g : Cut) : List Slice :=
  let t := scale u.a u.b
  if g.h+2 ≤ u.a ∧ g.strip.start ≤ t then
    let L := ⌈factor u.a * g.strip.lo.atX t⌉₊
    let v := factor u.a * g.strip.hi.atX t
    let H := ⌊v⌋₊
    if 0 ≤ v ∧ L ≤ H then
      (if u.l < L then [{u with r := min u.r (L-1)}] else []) ++
      (if H < u.r then [{u with l := max u.l (H+1)}] else [])
    else [u]
  else [u]

theorem trim_sound {u : Slice} {g : Cut} {a b c : ℕ} {z : ℚ}
    (hu : u.has a b c) (hc : factor a * z = c)
    (miss : ¬ (g.h+2 ≤ a ∧ g.strip.hit (scale a b) z)) :
    ∃ w ∈ trim u g, w.has a b c := by
  obtain ⟨rfl,rfl,hl,hr⟩ := hu
  unfold trim
  dsimp only
  split
  next hg =>
    split
    next hv =>
      let L := ⌈factor u.a * g.strip.lo.atX (scale u.a u.b)⌉₊
      let H := ⌊factor u.a * g.strip.hi.atX (scale u.a u.b)⌋₊
      by_cases h : c < L
      · have h' := lt_of_le_of_lt hl h
        refine ⟨{u with r := min u.r (L-1)}, List.mem_append.mpr (.inl ?_),
                rfl,rfl,hl,le_min hr (by omega)⟩
        rw [if_pos h']
        exact List.mem_singleton_self _
      have h' : H < c := by
        by_contra! hH
        have hp : 0 < factor u.a := by unfold factor; positivity
        have h₁ := Nat.ceil_le.mp (le_of_not_gt h)
        have h₂ := (Nat.le_floor_iff hv.1).mp hH
        rw [← hc] at h₁ h₂
        exact miss ⟨hg.1,hg.2, le_of_mul_le_mul_left h₁ hp, le_of_mul_le_mul_left h₂ hp⟩
      refine ⟨{u with l := max u.l (H+1)}, List.mem_append.mpr (.inr ?_),
              rfl,rfl,max_le hl h',hr⟩
      rw [if_pos (lt_of_lt_of_le h' hr)]
      exact List.mem_singleton_self _
    · exact ⟨_,List.mem_singleton_self _,rfl,rfl,hl,hr⟩
  · exact ⟨_,List.mem_singleton_self _,rfl,rfl,hl,hr⟩

/-- For C = 2^b y - 3^a x the two node congruences hold simultaneously. -/
theorem offset_mod {n : Node} {x y a b c : ℕ} (hf : n.fits x y)
    (he : 3^a*x+c = 2^b*y) :
    2^(min n.s b) ∣ c + 3^a*n.u ∧ c ≡ 2^b*n.v [MOD 3^(min n.t a)] := by
  have hx : x ≡ n.u [MOD 2^n.s] := hf.1 ▸ (Nat.mod_modEq x (2^n.s)).symm
  have hy : y ≡ n.v [MOD 3^n.t] := hf.2 ▸ (Nat.mod_modEq y (3^n.t)).symm
  constructor
  · rw [add_comm]
    apply (((hx.mul_left (3^a)).add_right c).dvd_iff (pow_dvd_pow 2 (min_le_left n.s b))).mp
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _
  · have hz : 3^a*x ≡ 0 [MOD 3^(min n.t a)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _)
    have h := (hz.add_right c).symm
    rw [zero_add, he] at h
    exact h.trans ((hy.mul_left (2^b)).of_dvd (pow_dvd_pow _ (min_le_left _ _)))

def Slice.candidates (u : Slice) (n : Node) : List ℕ :=
  let m := 2^(min n.s u.b)
  let d := 3^u.a*n.u
  let f := (u.l+d)/m
  let k := (u.r+d)/m
  (List.range' f (k+1-f)).map fun j => m*j-d

theorem candidate_mem {u : Slice} {n : Node} {a b c : ℕ} (hu : u.has a b c)
    (hd : 2^(min n.s b) ∣ c + 3^a*n.u) : c ∈ u.candidates n := by
  obtain ⟨rfl,rfl,hl,hr⟩ := hu
  let m := 2^(min n.s u.b)
  let d := 3^u.a*n.u
  refine List.mem_map.mpr ⟨(c+d)/m, List.mem_range'.mpr ?_, ?_⟩
  · have h₁ : (u.l+d)/m ≤ (c+d)/m := Nat.div_le_div_right (by omega)
    have h₂ : (c+d)/m ≤ (u.r+d)/m := Nat.div_le_div_right (by omega)
    refine ⟨(c+d)/m - (u.l+d)/m, ?_, ?_⟩
    · exact (show ∀ a b c : ℕ, a ≤ b → b ≤ c → b-a < c+1-a by omega) _ _ _ h₁ h₂
    · rw [one_mul]; exact (Nat.add_sub_of_le h₁).symm
  · change m*((c+d)/m)-d = c
    rw [Nat.mul_div_cancel' hd, Nat.add_sub_cancel]

def leaf (W : Windows) (n : Node) (u : Slice) : Bool :=
  let p := 3^u.a
  let m := 3^(min n.t u.a)
  let r := (2^u.b*n.v)%m
  let bands := compatible W n
  (u.candidates n).all fun c =>
    if u.l ≤ c && c ≤ u.r && c % 3 != 0 && c % m == r &&
        bands.any (fun I => I.lo*p ≤ 200*c && 200*c ≤ I.hi*p)
    then table.contains (u.a,c) && word u.a u.b c
    else true

theorem leaf_sound {W : Windows} {n : Node} {u : Slice} {a b c x y : ℕ} {z : ℚ}
    (hf : n.fits x y) (hu : u.has a b c) (hz : InWindow W x z)
    (hc : factor a * z = c) (he : 3^a*x+c = 2^b*y) (hy : y%3 ≠ 0) (ha : 2 ≤ a)
    (hl : leaf W n u = true) : (a,c) ∈ table ∧ word a b c = true := by
  obtain ⟨h₁,h₂⟩ := offset_mod hf he
  have hm := List.all_eq_true.mp hl c (candidate_mem hu h₁)
  have hn : c % 3 ≠ 0 := by
    have h := unit_scale b hy
    rw [← he, show a = 1+(a-1) by omega, pow_add, pow_one, mul_assoc] at h
    omega
  obtain ⟨I,hI,hlow,hhigh⟩ := hz
  have hI' : I.lo*3^a ≤ 200*c ∧ 200*c ≤ I.hi*3^a := by
    have e : z * (3:ℚ)^a = 200*c := by unfold factor at hc; linarith
    have h : (I.lo:ℚ)*3^a ≤ 200*c ∧ (200:ℚ)*c ≤ I.hi*3^a := by
      rw [← e]
      exact ⟨mul_le_mul_of_nonneg_right hlow (by positivity),
             mul_le_mul_of_nonneg_right hhigh (by positivity)⟩
    exact_mod_cast h
  obtain ⟨rfl,rfl,hL,hH⟩ := hu
  split at hm
  · simpa using hm
  next h =>
    apply False.elim
    apply h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.any_eq_true]
    exact ⟨⟨⟨⟨hL,hH⟩,hn⟩,h₂⟩,I,compatible_mem hf hI,hI'⟩

end RelaxedCollatz
