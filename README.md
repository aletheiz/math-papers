# Projective cubes and bounded radix partitions

Version 1.2 · 12 December 2026

## [A sharp density bound for projective cubes](projective-cubes/cube-free.pdf)

Let $m$ be a positive integer coprime to $3$. If $A \subseteq \mathbb{Z}/m\mathbb{Z}$ contains no set of the form

$$
\{x,y,z,x+y,x+z,y+z,x+y+z\},
$$

then $8|A| \le 5m$. The generators may coincide. If $8$ divides $m$, the [construction modulo eight](https://arxiv.org/pdf/1810.01225#page=5) attains the bound. In particular, the maximum for $m=1000$ is $625$.

[PDF](projective-cubes/cube-free.pdf) · [LaTeX](projective-cubes/cube-free.tex) · [Statement](projective-cubes/audit/Statement.lean) · [Lean proof](projective-cubes/lean/CubeFree.lean) · [Verification and references](projective-cubes/README.md)

## [Exact block minima for bounded radix partitions](radix-partitions/partition-minima.pdf)

Let $d \ge 2$ and $d-1 \le k < d^2$ be integers. Write $f(n)$ for the number of partitions of $n$ into powers of $d$ in which each power occurs at most $k$ times. For each $m \ge 0$ we determine the minimum of $f$ on $d^m \le n < d^{m+1}$ and all integers attaining it.

For example, if $d=4$ and $k=8$, the minimum on $64 \le n < 256$ is six. Precisely the integers 65–67, 73–75 and 77–79 attain it. The [lower growth exponent](https://github.com/Caleshu/math-conjectures/blob/3d1b52fb929da3f5b8830a86722546bd60be8c10/ResearchNotes/CalkinWilf.md#L71) was known throughout this range of parameters.

[PDF](radix-partitions/partition-minima.pdf) · [LaTeX](radix-partitions/partition-minima.tex) · [Statement](radix-partitions/audit/P6Statement.lean) · [Lean proof](radix-partitions/lean/PartitionMinima.lean) · [Verification and references](radix-partitions/README.md)

## Verification

Lean 4.15.0 checks the density bound and its sharpness, the finite partition minima and all cases of equality. The alternative proof of the structure lemma, the fast recurrence, the count of minimizers and the asymptotic corollary are proved in the papers only.

With Lean 4.15.0 and Python 3.10 or later on the path, run

```sh
python3 -B check.py
```

The script compiles each standalone statement, proof and audit in a temporary directory, then runs the numerical checks. Both proofs use Lean core. The 37 axiom reports should list only subsets of `propext`, `Classical.choice` and `Quot.sound`. To check one paper, append `projective-cubes` or `radix-partitions` to the command.

An AI assistant formulated the refinements, developed the arguments and wrote the papers, formal proofs, audits and tests. Neither paper has had independent review. We make no claim of priority.

[Version history](history.md)
