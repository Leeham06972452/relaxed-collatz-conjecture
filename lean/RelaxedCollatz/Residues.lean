import RelaxedCollatz.Path
import RelaxedCollatz.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
The rational coordinates used here are t = 200r and z = 200(d + 1/2).
In these coordinates the stored endpoints of every window are integers.
We shift each endpoint from windows.txt by 100 when reading it.
-/
namespace RelaxedCollatz

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Repr

abbrev Windows := Array (List Band)

def row (W : Windows) (u : ℕ) : List Band := W[u]?.getD []

def Band.has (I : Band) (z : ℚ) : Prop := (I.lo : ℚ) ≤ z ∧ z ≤ I.hi

def InWindow (W : Windows) (x : ℕ) (z : ℚ) : Prop :=
  ∃ I ∈ row W (x % 128), I.has z

def windowsOK (W : Windows) : Bool :=
  (List.range 128).all fun u =>
    !(row W u).isEmpty &&
    (row W u).all (fun I => 100 < I.lo && I.lo < I.hi && I.hi < 500)

theorem windowOK {W : Windows} (hw : windowsOK W = true) (x : ℕ) :
    (row W (x%128) ≠ []) ∧
    ∀ I ∈ row W (x%128), 100 < I.lo ∧ I.lo < I.hi ∧ I.hi < 500 := by
  have h := List.all_eq_true.mp hw (x%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [and_assoc] using h

structure Node where
  s : ℕ
  u : ℕ
  t : ℕ
  v : ℕ
  deriving BEq, Hashable, Repr

def Node.fits (n : Node) (x y : ℕ) : Prop :=
  x % 2^n.s = n.u ∧ y % 3^n.t = n.v

def roots : List Node := (List.range 8).map fun u => ⟨3,u,0,0⟩

theorem root_fits (x y : ℕ) : ∃ n ∈ roots, n.fits x y := by
  exact ⟨⟨3,x%8,0,0⟩, List.mem_map.mpr
    ⟨x%8,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩,rfl, Nat.mod_one y⟩

def children (n : Node) : List Node :=
  if n.s < 10 && (2*n.s ≤ 3*n.t+1 || n.t == 7) then
    [{n with s := n.s+1}, {n with s := n.s+1, u := n.u + 2^n.s}]
  else
    let l := [{n with t := n.t+1, v := n.v + 3^n.t},
              {n with t := n.t+1, v := n.v + 2*3^n.t}]
    if n.t = 0 then l else {n with t := n.t+1} :: l

theorem children_fits {n : Node} {x y : ℕ} (hf : n.fits x y) (hy : y % 3 ≠ 0) :
    ∃ m ∈ children n, m.fits x y := by
  unfold children
  split
  · have hm := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ n.s))
    have he := Nat.mod_add_div (x % 2^(n.s+1)) (2^n.s)
    have hd : x % 2^(n.s+1) / 2^n.s < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ']
      exact Nat.mod_lt _ (by positivity)
    rw [hm, hf.1] at he
    rcases (show ∀ i : ℕ, i < 2 → i = 0 ∨ i = 1 by omega) _ hd with h|h
    · exact ⟨{n with s := n.s+1}, by simp, by simpa [h] using he.symm, hf.2⟩
    · exact ⟨{n with s := n.s+1,u := n.u+2^n.s}, by simp, by simpa [h] using he.symm, hf.2⟩
  · have hm := Nat.mod_mod_of_dvd y (pow_dvd_pow 3 (Nat.le_succ n.t))
    have he := Nat.mod_add_div (y % 3^(n.t+1)) (3^n.t)
    have hd : y % 3^(n.t+1) / 3^n.t < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ']
      exact Nat.mod_lt _ (by positivity)
    rw [hm, hf.2] at he
    let q := y % 3^(n.t+1) / 3^n.t
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      change q < 3 at hd
      exact (show ∀ i : ℕ, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 by omega) _ hd
    rcases hq with h|h|h
    · have hn : n.t ≠ 0 := by
        intro ht
        simp [q, ht] at h
        exact hy h
      rw [if_neg hn]
      exact ⟨_, List.mem_cons_self, hf.1, by simpa [show y % 3^(n.t+1) / 3^n.t = 0 from h] using he.symm⟩
    · have hv : y % 3^(n.t+1) = n.v + 3^n.t := by
        simpa [show y % 3^(n.t+1) / 3^n.t = 1 from h] using he.symm
      exact ⟨{n with t := n.t+1, v := n.v + 3^n.t}, by split <;> simp, hf.1, hv⟩
    · have hv : y % 3^(n.t+1) = n.v + 2*3^n.t := by
        simpa [show y % 3^(n.t+1) / 3^n.t = 2 from h, Nat.mul_comm] using he.symm
      exact ⟨{n with t := n.t+1, v := n.v + 2*3^n.t}, by split <;> simp, hf.1, hv⟩

def residues (s u : ℕ) : List ℕ :=
  (List.range 128).filter fun w => w % 2^(min s 7) == u % 2^(min s 7)

theorem residue_mem {s u x : ℕ} (hx : x ≡ u [MOD 2^s]) : x%128 ∈ residues s u := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), beq_iff_eq.mpr ?_⟩
  have hd : 2^(min s 7) ∣ 128 := pow_dvd_pow 2 (min_le_right s 7)
  rw [Nat.mod_mod_of_dvd x hd]
  exact hx.of_dvd (pow_dvd_pow 2 (min_le_left s 7))

def compatible (W : Windows) (n : Node) : List Band :=
  (residues n.s n.u).flatMap (row W)

theorem compatible_mem {W : Windows} {n : Node} {x y : ℕ} {I : Band}
    (hn : n.fits x y) (hI : I ∈ row W (x % 128)) : I ∈ compatible W n := by
  have hx : x ≡ n.u [MOD 2^n.s] := hn.1 ▸ (Nat.mod_modEq x (2^n.s)).symm
  exact List.mem_flatMap.mpr ⟨_, residue_mem hx, hI⟩

def hull : List Band → Band
  | [] => ⟨500,0⟩
  | I :: l =>
    let J := hull l
    ⟨min I.lo J.lo, max I.hi J.hi⟩

theorem hull_bounds {I : Band} {l : List Band} (h : I ∈ l) :
    (hull l).lo ≤ I.lo ∧ I.hi ≤ (hull l).hi := by
  induction l with
  | nil => contradiction
  | cons J l ih =>
    simp only [hull]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨le_trans (min_le_right _ _) (ih h).1, le_trans (ih h).2 (le_max_right _ _)⟩

end RelaxedCollatz
