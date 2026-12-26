# On the Relaxed Collatz Conjecture in Lean 4

This project formalises the [four-page paper](../paper.pdf) from [commit 1897878](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/189787878d2ee7be52b8c8bfd7e0cccffb268001). Start with [RelaxedCollatz.lean](RelaxedCollatz.lean). The two results below are in the namespace `RelaxedCollatz`.

```lean
theorem reach_coprime (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (hc : Nat.Coprime w 3) : Reach n w

theorem relaxed_collatz (n : ℕ) (hn : 0 < n) : Reach n 1
```

[Path.lean](RelaxedCollatz/Path.lean) defines `Reach` as the reflexive transitive closure of the following relation.

```lean
def Step (x y : ℕ) : Prop :=
  0 < x ∧ (y = 3 * x + 1 ∨ (x % 2 = 0 ∧ y = x / 2))
```

The first alternative allows an up step on either parity. Only the second alternative requires an even input.

## Build and audit

Lean and mathlib are pinned to **4.28.0**. From this directory, with elan and Python 3.10 or later installed, run

```sh
lake exe cache get
python -B build.py
```

[build.py](build.py) runs Lake on one large module at a time, then builds the main file and runs the audit. It generates any missing proof data by calling [certificate.py](certificate.py). Pass `--batch 2` to check two large modules concurrently on a machine with enough memory. Pass `--replay` for an additional full replay with `leanchecker`.

On the Windows machine used to check this project, the largest individual build process reached about **15 GB** of resident memory. The twelve proof files occupy about **193 MB** uncompressed. The project’s compiled `.olean` files use about **1.18 GB**, in addition to mathlib. The largest two branches took 157 and 134 seconds when checked together. Timings depend on hardware and the state of the dependency cache.

### Building with Lake alone

All twelve proof files are included in [proofs/](proofs). Lean can check the whole proof without Python. A plain `lake build` may start many large jobs at once. To limit peak memory, build the following modules individually before the final build. These commands start in the directory containing this README.

```sh
lake exe cache get
lake build RelaxedCollatz.Plane0
lake build RelaxedCollatz.Plane1
lake build RelaxedCollatz.Plane2
lake build RelaxedCollatz.Plane3
lake build RelaxedCollatz.Plane4
lake build RelaxedCollatz.Plane5
lake build RelaxedCollatz.Plane6
lake build RelaxedCollatz.Plane7
lake build RelaxedCollatz.Shorts0
lake build RelaxedCollatz.Shorts1
lake build RelaxedCollatz.Shorts2
lake build
lake env lean -s65536 Audit.lean
```

For a smaller dependency download, replace `lake exe cache get` with the following command.

```sh
lake exe cache get Mathlib.Algebra.Order.Archimedean.Basic Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.Nat.Log Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Rat.Floor Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
```

### What the kernel checks

The proof has no `sorry`, no project axioms and no `native_decide`. The finite covering and both final theorems depend on precisely `propext`, `Classical.choice` and `Quot.sound`. You can inspect these dependencies in a Lean file with the following commands.

```lean
import RelaxedCollatz

#print axioms RelaxedCollatz.Certificate.verified
#print axioms RelaxedCollatz.reach_coprime
#print axioms RelaxedCollatz.relaxed_collatz
```

[Audit.lean](Audit.lean) prints the definitions of `Step` and `Reach` and checks the stronger result against a statement written directly in terms of the step formula. It prints the axioms for the finite covering, the induction and the final results. It fails if any additional axiom occurs. After the build, the standalone checker can also replay the declarations.

```sh
lake env leanchecker --verbose RelaxedCollatz
```

The standalone replay passed for all 37 project modules. On the Windows test machine with `LEAN_NUM_THREADS=2`, replay took about 11 minutes and peaked at about 25 GB of resident memory. The optional `--replay` flag on [build.py](build.py) uses this thread setting.

### Proof generation and reproduction

[Windows.lean](RelaxedCollatz/Windows.lean) stores the 128 rows as literal terms and proves their bounds with `decide +kernel`. The input in [windows.txt](../windows.txt) uses the coordinates of the paper. In Lean each endpoint is shifted by 100.

[certificate.py](certificate.py) reads these rows and [cuts.txt.gz](../cuts.txt.gz). It finds useful cuts and writes a sequence of proof applications in each binary file. These files contain numerical witnesses, references to earlier terms and indices into a fixed list of proof rules. [Builder.lean](RelaxedCollatz/Builder.lean) decodes them into ordinary theorem declarations. Each declaration is submitted to the kernel. The generator and decoder can propose terms, but the kernel checks that each term proves its specified conclusion. The main file explicitly requires the covering statements at the eight initial rectangles and at every fixed exponent from 2 through 16.

The generator may omit strips that do not contribute to the proof. For each strip it uses, Lean checks the two words, congruences, common windows, coefficients and threshold. A wrong endpoint inequality would cause a type error. The final results do not assume the success of any external program.

To compare all twelve files byte for byte with a fresh reconstruction, run

```sh
python -B certificate.py --check
```

To regenerate the files, run `python -B certificate.py`. After changing external binary inputs, run `lake clean relaxed-collatz` before rebuilding to force Lean to read the new terms. Keep the parent directory containing the two paper data files when regenerating.

## Correspondence with the paper

| Paper | Lean proof |
| --- | --- |
| Theorem 1.1 | [Theorem.lean](RelaxedCollatz/Theorem.lean) proves reachability from the finite covering. [RelaxedCollatz.lean](RelaxedCollatz.lean) supplies that covering and specialises to target 1. |
| Section 1, rotation | [Density.lean](RelaxedCollatz/Density.lean) proves `dense_ratio` by pigeonhole on normalised powers in $(1,2]$. |
| Proposition 1.2 | [Induction.lean](RelaxedCollatz/Induction.lean) proves `criterion` by strong induction on the number of up steps, with a second induction for extra halvings. |
| Equation (1) | [Offsets.lean](RelaxedCollatz/Offsets.lean) proves `runs_iff_offset` in both directions. [Path.lean](RelaxedCollatz/Path.lean) proves the soundness of the word test. |
| Equations (2)–(4) | [Strips.lean](RelaxedCollatz/Strips.lean), [Bridge.lean](RelaxedCollatz/Bridge.lean) and [Rules.lean](RelaxedCollatz/Rules.lean) justify the two blocks, middle comparison and scaled inequalities. |
| Lemma 2.2, part 1 | [Planar.lean](RelaxedCollatz/Planar.lean) proves the rules for the eight `Plane` modules, one per initial residue class. |
| Lemma 2.2, part 2 | [Discrete.lean](RelaxedCollatz/Discrete.lean) proves the rules for the three `Shorts` modules. [Fixed.lean](RelaxedCollatz/Fixed.lean) checks the 120 initial intervals. |
| Table 1 | [Table.lean](RelaxedCollatz/Table.lean) checks the 16 exponent lists and proves `table_mem`. |
| Section 3 | [Assemble.lean](RelaxedCollatz/Assemble.lean) combines the two kinds of root proofs. [Verified.lean](RelaxedCollatz/Verified.lean) proves `Certified windows`. [Paper.lean](RelaxedCollatz/Paper.lean) gives the manuscript statements in the original rational coordinates. |
| Section 4 | [Obstruction.lean](RelaxedCollatz/Obstruction.lean) proves `gap` and `unbounded_gaps` independently of the certificate. |

### Why checking the endpoints suffices

Write $t=200r$, $K=3^{15}2^{24}$ and $Z=K(ty-200x)$. Each boundary becomes $c+mt$ with natural coefficients. At $t=p/q$ the kernel compares $cq+mp$ on the two sides. The difference of two boundary functions is affine, so checking the endpoints proves the same ordering across a horizontal interval. The two vertical half-open conventions in [Geometry.lean](RelaxedCollatz/Geometry.lean) handle both endpoints of every closed window.

For $2\le a\le16$ the proof tracks the integer $C=2^b y-3^a x$. The two congruences in the paper put $C$ in one arithmetic progression. Each rounding step proves that no possible $C$ was lost. Every interval is covered by a legal pair with at most $a-2$ up steps, ruled out by a bound or congruence, or reduced to an explicit word from Table 1.
