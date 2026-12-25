# On the Relaxed Collatz Conjecture

[Read the four-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](lean/RelaxedCollatz.lean) · [Download the full repository](https://github.com/Leeham06972452/relaxed-collatz-conjecture/archive/refs/heads/main.zip)

In the relaxed Collatz process, an odd integer $x$ must be replaced by $3x+1$. For an even integer $x$, either $3x+1$ or $x/2$ is allowed.

We prove that every positive integer can reach $1$, as [conjectured by Max Alekseyev](https://mathoverflow.net/q/216358). The paper proves the following stronger result.

> **Theorem.** For every pair of positive integers $n$ and $w$ with $3 \nmid w$, there is a finite sequence of allowed steps from $n$ to $w$.

This result was found by **GPT-6.3 Astra**.

## Proof outline

We prescribe the number of steps of each type. An irrational rotation lets us choose these counts so that the endpoints satisfy an interval condition. We then remove short blocks from both ends of the desired path. The remaining endpoints satisfy the same condition with fewer $3x+1$ steps, so induction applies.

The computer-assisted part of the proof verifies that suitable blocks exist. For each residue class, a pair of blocks works on a strip in the plane. Lemma 2.2 reduces the induction to checking that the strips cover the required regions and handling the small exponents. Table 1 gives explicit words for the 16 residual offsets.

## Check the proof in Lean

The [Lean formalisation](lean/README.md) follows the four-page paper, including the finite covering in Lemma 2.2. The [main file](lean/RelaxedCollatz.lean) proves Theorem 1.1 as `reach_coprime` and the conjecture as `relaxed_collatz` by taking $w=1$. Here [`Reach n w`](lean/RelaxedCollatz/Path.lean) means that a finite sequence of allowed steps takes $n$ to $w$.

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean and mathlib to version 4.28.0.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The build checks the certificate in Lean. It can take several minutes on the first run. [Audit.lean](lean/Audit.lean) checks the theorem statement against the step rule, reports the axioms used and validates the certificate counts.

The proof uses no `sorry` or project-specific axioms. The [soundness theorem](lean/RelaxedCollatz/Theorem.lean) shows that any certificate accepted by the checker implies the reachability theorem. A single [`native_decide`](lean/RelaxedCollatz/Verified.lean) evaluates the checker on the supplied certificate. This step trusts Lean’s native compiler and runtime through `Lean.ofReduceBool` and `Lean.trustCompiler`. The Python programs below are independent checks.

## Verify the finite calculation in Python

Use Python 3.10 or later with assertions enabled. Both programs use only the standard library. Keep [windows.txt](windows.txt) and [cuts.txt.gz](cuts.txt.gz) beside the scripts and leave the latter compressed.

```sh
python -B verify.py
```

[verify.py](verify.py) checks the 71,958 pairs of blocks in `cuts.txt.gz` against the interval data for all 128 residue classes in `windows.txt`. It uses exact arithmetic throughout. A successful run includes the following lines and ends with `PASS` followed by timing information.

```text
Exact covering passed at 15,189 nodes with 8,762 leaves.
Small cases passed with 16 direct offset checks.
```

For an independent check, run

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
