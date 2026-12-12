# A sharp density bound for projective cubes

Version 1.2 · 12 December 2026

[Paper](cube-free.pdf) · [LaTeX](cube-free.tex) · [Statement](audit/Statement.lean) · [Lean proof](lean/CubeFree.lean) · [Audit](audit/Audit.lean)

A projective cube consists of the nonempty subset sums of three elements, which may coincide. Let $m$ be a positive integer coprime to $3$. A subset of the cyclic group of order $m$ that contains no projective cube has at most $5m/8$ elements. If $8$ divides $m$, equality is attained.

## Proof

Suppose the density exceeds $5/8$. More than $5m/24$ elements $x$ satisfy $x,2x\in A$. For some such $p$ we also have $6p\in A$. The intersection $A\cap(A-6p)$ is sum-free, has more than $3m/8$ elements and lies in two cosets of a subgroup of index five. Fewer than $m/40$ elements of the two cosets are missing from $A$. Each pair forces one such omission, and each omission accounts for at most seven pairs. This contradicts $5/24>7/40$.

## Formal statement

The standalone statement uses a Boolean table on the residues modulo $m$. The audit checks the seven sums using addition on `Fin m` and counts the accepted residues in `List.finRange m`. The declaration `audited_C3` combines two results.

- `CubeFree.five_eighths` proves the upper bound when $3$ does not divide $m$.
- `CubeFree.five_eighths_attained` verifies the construction with residues $1,3,4,5,7$ modulo eight for every positive multiple of eight.

The proof uses the five-step argument of Section 5. The alternative proof using the addition theorem is given only in the paper.

## Verification

From the [collection root](../README.md), run `python3 -B check.py projective-cubes` with [Lean 4.15.0](lean/lean-toolchain) and Python 3.10 or later.

The proof and audit print 26 axiom reports. The [numerical checks](verify.py) cover the 128 binary strings of length seven, all 512 ordered triples modulo eight and the structure lemma through order 32. They also compute the exact maximum for each order through 24 coprime to three.

## Earlier work

[Table 1 of arXiv:1810.01225](https://arxiv.org/pdf/1810.01225#page=5) gives the construction. [Conjecture 5.1](https://arxiv.org/pdf/1810.01225#page=21) concerns powers of two. Prove2Me reports a proof for that family for exponents at least four. The [high-density lemma](https://prove2.me/theorems/1ebf3f86-4860-4bdd-b603-59334a63f028) and a [second supporting lemma](https://prove2.me/theorems/335612ce-dc1b-40db-bce4-88fa27f920eb) are public. The full proof there has not been replayed here.

[3-Cube-Free Sets in Cyclic Groups](https://arxiv.org/pdf/2611.23559v1) gives a uniform gap below 2/3 for the general family. The argument here uses the high odd-density case of its Proposition 2. The structural lemma also follows from [arXiv:1303.3539, Theorem 1](https://arxiv.org/pdf/1303.3539).

The theorem concerns cyclic groups of order coprime to three. The interval conjecture and the prescribed generator patterns in Conjecture 5.2 remain outside its scope.

An AI assistant developed the argument and wrote the paper, formalization, audit and tests. Independent review is pending. No claim of priority is made.
