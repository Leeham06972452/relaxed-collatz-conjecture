# On the Relaxed Collatz Conjecture

[Read the four-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Download the full repository](https://github.com/Leeham06972452/relaxed-collatz-conjecture/archive/refs/heads/main.zip)

In the relaxed Collatz process, an odd integer $x$ must be replaced by $3x+1$. For an even integer $x$, either $3x+1$ or $x/2$ is allowed.

We prove that every positive integer can reach $1$, as [conjectured by Max Alekseyev](https://mathoverflow.net/q/216358). The paper proves the following stronger result.

> **Theorem.** For every pair of positive integers $n$ and $w$ with $3 \nmid w$, there is a finite sequence of allowed steps from $n$ to $w$.

This result was found by **GPT-6.3 Astra**.

## Proof outline

We prescribe the number of steps of each type. An irrational rotation lets us choose these counts so that the endpoints satisfy an interval condition. We then remove short blocks from both ends of the desired path. The remaining endpoints satisfy the same condition with fewer $3x+1$ steps, so induction applies.

The computer-assisted part of the proof verifies that suitable blocks exist. For each residue class, a pair of blocks works on a strip in the plane. Lemma 2.2 reduces the induction to checking that the strips cover the required regions and handling the small exponents. Table 1 gives explicit words for the 16 residual offsets.

## Verify the finite calculation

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
