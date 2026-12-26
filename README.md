# On the Relaxed Collatz Conjecture

[Read the four-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](lean/RelaxedCollatz.lean) · [Build and audit](lean/README.md) · [Download ZIP](https://github.com/Leeham06972452/relaxed-collatz-conjecture/archive/refs/heads/main.zip)

In the relaxed Collatz process, an odd integer $x$ must be replaced by $3x+1$. For an even integer $x$, either $3x+1$ or $x/2$ is allowed.

We prove that every positive integer can reach $1$, as [conjectured by Max Alekseyev](https://mathoverflow.net/q/216358). The paper proves the following stronger result.

> **Theorem.** For every pair of positive integers $n$ and $w$ with $3 \nmid w$, there is a finite sequence of allowed steps from $n$ to $w$.

This result was found by **GPT-6.3 Astra**. The full proof, including the finite covering, has been checked by the **Lean 4 kernel**.

## Proof outline

We prescribe the number of steps of each type. An irrational rotation lets us choose these counts so that the endpoints satisfy an interval condition. We then remove short blocks from both ends of the desired path. The remaining endpoints satisfy the same condition with fewer $3x+1$ steps, so induction applies.

Lemma 2.2 guarantees that suitable blocks exist. Within each residue class, a pair of blocks works on a strip in the plane. We check that these strips cover the required regions. For small exponents, Table 1 supplies explicit words for the 16 remaining offsets.

## Check the proof in Lean

The [formalisation](lean/README.md) follows the four-page paper. In the [main file](lean/RelaxedCollatz.lean), `reach_coprime` proves Theorem 1.1 and `relaxed_collatz` gives the conjecture by taking $w=1$. The definition of [`Reach`](lean/RelaxedCollatz/Path.lean) uses exactly the two steps above.

The repository includes [twelve files of proof terms](lean/proofs). Lean checks each step of the [finite covering](lean/RelaxedCollatz/Verified.lean) and the [induction](lean/RelaxedCollatz/Induction.lean). The proof uses **no `sorry`, `native_decide` or project axioms**. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The standalone checker `leanchecker` successfully replayed all 37 project modules.

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run these commands from the repository root.

```sh
cd lean
lake exe cache get
python -B build.py
```

The [build script](lean/build.py) runs the large modules one at a time to limit memory use, then runs the [axiom audit](lean/Audit.lean). For a full replay, use `python -B build.py --replay`. The [Lean guide](lean/README.md) covers memory requirements, checking the proof with Lake alone, and reproducing the proof terms from the paper’s data.

## Verify the finite calculation in Python

For an independent check of the paper’s certificate, run the following commands from the repository root with Python 3.10 or later and assertions enabled. Both programs use only the standard library. Keep [windows.txt](windows.txt) and [cuts.txt.gz](cuts.txt.gz) beside the scripts and leave the latter compressed.

```sh
python -B verify.py
```

[verify.py](verify.py) checks the 71,958 pairs of blocks in `cuts.txt.gz` against the interval data for all 128 residue classes in `windows.txt`. It uses exact arithmetic throughout. A successful run includes the following lines and ends with `PASS` followed by timing information.

```text
Exact covering passed at 15,189 nodes with 8,762 leaves.
Small cases passed with 16 direct offset checks.
```

For a second check using a different algorithm, run

```sh
python -B crosscheck.py
```

[crosscheck.py](crosscheck.py) checks the same covering by polygon clipping and directly tests all 21,671,439 small-case combinations of rows and offsets. Its final line is `PASS`.

## Build the paper

The manuscript uses `amsart`, `amssymb`, `booktabs`, `microtype` and `hyperref`. Run pdfLaTeX twice to resolve the references.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
