"""Check the sharp bound, construction and local lemmas in small groups."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd
from random import Random


B = (1, 2, 3, 4, 5, 6, 7, 9)
WITNESSES = ((3, 9, 9), (2, 2, 3), (2, 2, 10), (1, 3, 3),
             (3, 3, 15), (4, 4, 6), (1, 1, 6), (2, 6, 6))


def sums(x, y, z):
    return {x, y, z, x+y, x+z, y+z, x+y+z}


def check_sharp_examples():
    for bits in product((0, 1), repeat=7):
        if any(sum(bits[j:j+3]) == 3 for j in range(5)):
            continue
        if sum(bits) > 4 + bits[0]*bits[6]:
            raise AssertionError(("seven positions", bits))
    residues = {1, 3, 4, 5, 7}
    for x, y, z in product(range(8), repeat=3):
        if all(t % 8 in residues for t in sums(x, y, z)):
            raise AssertionError(("construction", x, y, z))
    for m in range(8, 1001, 8):
        count = sum(x % 8 in residues for x in range(m))
        if 8*count != 5*m:
            raise AssertionError(("attainment", m, count))
    print("Checked 128 runs, 512 ordered triples modulo 8 and 125 construction sizes through 1,000.")


def check_large_sum_free(m):
    # Grow S in increasing order. Adding x can only break sum-freeness
    # by a sum equal to x or a sum involving x as an input.
    group = set(range(m))
    doubles = {2*x % m for x in group}
    tested = 0

    def visit(start, s, sums_seen):
        nonlocal tested
        if 8*len(s) > 3*m and doubles & s:
            tested += 1
            c = group - {(u-v) % m for u in s for v in s}
            if not s <= c or 5*len(c) > 2*m:
                raise AssertionError(("size", m, s, c))
            for x in group:
                if 3*x % m in c or {4*x % m, 6*x % m} <= c:
                    continue
                if any((y+x) % m not in c for y in c):
                    raise AssertionError(("shift", m, s, c, x))
        for x in range(start, m):
            if 8*(len(s)+m-x) <= 3*m:
                break
            if x in sums_seen:
                continue
            larger = s | {x}
            extra = {(x+y) % m for y in larger}
            if not extra & larger:
                visit(x+1, larger, sums_seen | extra)

    visit(1, set(), set())
    return tested


def obstruction():
    labels = sorted({i * b for b in B for i in (1, 2, 3)})
    cubes = [sums(*t) for t in WITNESSES]
    good = 0
    for mask in range(1 << len(labels)):
        a = {n for j, n in enumerate(labels) if mask & (1 << j)}
        if all(len(a & {b, 2*b, 3*b}) == 2 for b in B):
            good += 1
            if not any(c <= a for c in cubes):
                raise AssertionError(("no cube", a))
    if (len(labels), good) != (16, 27):
        raise AssertionError((labels, good))
    print(f"All {2**len(labels):,} patterns checked. All {good} with eight good triples contain a cube.")


def weight(m):
    return 3 + gcd(m, 5) + gcd(m, 7)


def check_cancellation(groups):
    # Evaluate the signed identities on arbitrary membership arrays. This
    # also tests cases where shortfalls could be negative without cube-freeness.
    rng = Random(4743)
    tests = 0
    for m in groups:
        if m % 2:
            continue
        odd = range(1, m, 2)
        for trial in range(20):
            a = [rng.randrange(2) if trial else 0 for _ in range(m)]

            def missing(b):
                return sum(1 - a[b*x % m] for x in range(m))

            for b in (1, 2, 4, 5, 7, m):
                o = sum(1 - a[b*x % m] for x in odd)
                t = sum(2 - a[b*x % m] - a[2*b*x % m] - a[3*b*x % m] for x in odd)
                if 2*o + missing(2*b) != 2*missing(b):
                    raise AssertionError(("split", m, b, trial))
                if 2*t + m + missing(4*b) != 4*missing(b):
                    raise AssertionError(("cancellation", m, b, trial))
                tests += 1
    print(f"Checked both even-order identities on {tests:,} cases.")


def check_layers(m):
    # Count the actual number of preimages, including at the final odd subgroup.
    h = [{(2**j * i) % m for i in range(m)} for j in range(6)]
    layers = [a - b or a for a, b in zip(h, h[1:])]
    for j in range(3):
        for b in B:
            v = (b & -b).bit_length() - 1
            counts = Counter(b*x % m for x in layers[j])
            dest = layers[j+v]
            if not counts.keys() <= dest or max(counts.values()) * len(dest) > gcd(b >> v, m) * len(layers[j]):
                raise AssertionError(("fibres", m, j, b))


def check_odd_bound(m, size):
    # For odd m coprime to three the sum is over the whole group.
    k = 6 + gcd(m, 5) + gcd(m, 7)
    if 3*k*size + m > 2*k*m or 54*size > 35*m:
        raise AssertionError(("odd density", m, size, k))
    if gcd(m, 35) == 1 and 8*size > 5*m:
        raise AssertionError(("five eighths", m, size))


def exact_maximum(m):
    # Each constraint is a forbidden set of residues. Group them by largest
    # residue so that the search tests each one as soon as it could be complete.
    by_last = [set() for _ in range(m)]
    for t in combinations_with_replacement(range(m), 3):
        cube = {u % m for u in sums(*t)}
        by_last[max(cube)].add(sum(1 << u for u in cube))
    best = 0

    def visit(j, mask, size):
        nonlocal best
        if size + m - j <= best:
            return
        if j == m:
            best = size
            return
        enlarged = mask | (1 << j)
        if all(enlarged & c != c for c in by_last[j]):
            visit(j+1, enlarged, size+1)
        visit(j+1, mask, size)

    visit(0, 0, 0)
    return best


if __name__ == "__main__":
    check_sharp_examples()
    classes = {m: check_large_sum_free(m) for m in range(1, 33)}
    if classes[5] != 2:
        raise AssertionError(("sum-free pairs modulo five", classes))
    print("Large sum-free sets containing a double through order 32", {m: n for m, n in classes.items() if n})
    obstruction()
    groups = [m for m in range(1, 513) if m % 3]
    check_cancellation(groups)
    for m in groups:
        check_layers(m)
    print(f"Checked layer maps for {len(groups)} orders through 512.")
    results = {}
    for m in range(1, 25):
        if m % 3:
            results[m] = exact_maximum(m)
            if 8*results[m] > 5*m or (m % 8 == 0 and 8*results[m] != 5*m):
                raise AssertionError(("sharp density", m, results[m]))
            if Fraction(results[m], m) > Fraction(2, 3) - Fraction(1, 3*weight(m)+17):
                raise AssertionError(("density", m, results[m]))
            if m % 2:
                check_odd_bound(m, results[m])
    print("Direct maximum sizes by group order", results)
    print("Checked odd-order bounds at", [m for m in results if m % 2])
    # Outside the hypotheses, {1, 2} mod 3 is cube-free and exceeds 35/54.
    if exact_maximum(3) != 2:
        raise AssertionError("unexpected maximum at order 3")
