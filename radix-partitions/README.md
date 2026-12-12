# Exact block minima for bounded radix partitions

Version 1.2 · 12 December 2026

[Paper](partition-minima.pdf) · [Source](partition-minima.tex) · [Standalone statement](audit/P6Statement.lean) · [Lean proof](lean/PartitionMinima.lean) · [Audit](audit/Audit.lean)

For integers $d \ge 2$ and $d-1 \le k < d^2$, let $f(n)$ count the partitions of $n$ into powers of $d$ with each power used at most $k$ times. We determine the minimum of $f$ at each digit length in base $d$ and all integers attaining it.

For example, four-digit numbers in base four run from 64 to 255. With at most eight copies of each power, the minimum is six at nine numbers. With at most twelve copies, the minimum is eleven at only 65, 66 and 67.

## Formal statement

The [statement](audit/P6Statement.lean) defines a representation directly as a coefficient list, starting with the units. It requires a list containing exactly the valid representations with no duplicates. The proof supplies this enumeration and identifies a minimizing integer and every tie for all digit lengths, including the exceptions at small caps and two-digit inputs.

The theorem `P6.audited_P6` connects the standalone statement to the proof. In the main range, extra minimizing prefixes are possible only when the integer quotient of k by d is two.

Lean checks the finite result. The faster recurrence, closed formula for the number of ties and growth exponent are written arguments. The [numerical check](verify.py) multiplies generating polynomials and checks complete sets of minimizers. It covers 5,907 blocks across 1,375 base and cap pairs.

## Earlier work

[Exact minimum-growth exponent for bounded radix partitions](https://github.com/Caleshu/math-conjectures/blob/3d1b52fb929da3f5b8830a86722546bd60be8c10/ResearchNotes/CalkinWilf.md#L71), in a commit dated 29 November 2026, gives the same growth formula as the corollary in Section 5. The criterion for when the exponent rises follows from that formula. No claim of originality is made for either. The earlier note also gives a recurrence for the counts at numbers one below a power of the base.

That sequence illustrates the difference between the two questions. In base four with cap eight, 255 has eight representations. In the same block, 65 has six. The earlier growth formula does not specify the exact minimum for this block or its nine minimizing integers.

- [Acta Arithmetica 88, §6.5](https://matwbn.icm.edu.pl/ksiazki/aa/aa88/aa8847.pdf#page=17) contains the digit recurrence and maximal growth results.
- [Asymptotic behaviour of the partition function, Theorem 1](https://www.mathnet.ru/eng/sm464) controls minima on the same blocks up to constant factors. Section 5, Case 1 already gives the exact minimum of one for caps from d to 2d−2.
- [arXiv:2611.08109, §3](https://arxiv.org/pdf/2611.08109v1#page=7) asks about changes in the growth exponents. [aiXiv:2612.03486](https://aixiv.online/abs/2612.03486) discusses caps where lower exponents agree. The finite question above is a separate refinement.

An AI assistant developed the argument, wrote the note and produced the formalization, audit and tests. Independent review is pending. No claim of priority is made.

## Verification

With Python 3.10 or later and [Lean 4.15.0](lean/lean-toolchain), run `python3 -B check.py radix-partitions` from the [collection root](../README.md).
