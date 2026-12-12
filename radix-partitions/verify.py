"""Check the block-minimum theorem by multiplying finite generating polynomials.

Run with python3 -B verify.py. No dependencies.
"""

from itertools import product


def coefficients(d, k, limit):
    """Coefficients below x^limit in the product of (1+x^p+...+x^(kp))."""
    a = [1] + [0] * (limit - 1)
    p = 1
    while p < limit:
        # Multiply by (1 - x^((k+1)p)), then divide by (1 - x^p).
        # Opposite loop directions preserve the old and new coefficients.
        cut = (k + 1) * p
        for i in range(limit - 1, cut - 1, -1):
            a[i] -= a[i - cut]
        for i in range(p, limit):
            a[i] += a[i - p]
        p *= d
    return a


def prediction(d, k, m):
    """Return the predicted minimum and the full set of minimizing indices."""
    start = d**m
    if m == 0 or k == d - 1:
        return 1, set(range(start, d * start))
    r, rem = divmod(k, d)
    g = rem + 1
    s = d - g
    if m == 1:
        # At n = d*t + a there are min(t + 1, r + [a < g]) choices.
        least = min(2, r + (s == 0))
        return least, {d*t + a for t in range(1, d) for a in range(d)
                       if min(t + 1, r + (a < g)) == least}
    if s == 0:
        return 1 + (r + 1)**(m - 1), set(range(start, start + d))
    if r == 1:
        indices = set(range(1, d))
        for _ in range(m):
            indices = {d * n + a for n in indices for a in range(g, d)}
        return 1, indices
    x = y = 1
    e = 2
    for _ in range(2, m + 1):
        drop = y if r <= s else x
        x, y = ((r + 1) * y + max(0, r + 1 - s) * (x - y),
                r * y + max(0, r - s) * (x - y))
        e += y
    # A leading one, at least one zero, then an optional suffix of high digits.
    prefix = {d}
    for j in range(2, m):
        extra = {d * n + a for n in prefix for a in range(g + 1, d)} if r == 2 else set()
        prefix = {d**j} | extra
    return e - drop, {d * n + a for n in prefix for a in range(g, d)}


def check_windows(d, k, f, blocks):
    """Stress the stronger window lemma, including the exceptional equality case."""
    r, g = divmod(k, d)
    g += 1
    if r < 2 or g == d:
        return 0
    windows = 0
    ties = set()
    for j in range(1, blocks):
        start = d**j
        extra = {d * n + a for n in ties for a in range(g + 1, d)} if r == 2 else set()
        ties = {start} | extra
        for h in (r, r + 1):
            target = sum(f[start + 1 - h:start + 1])
            value = target
            expect = ties if h == r else {start}
            for n in range(start, d * start):
                if n != start:
                    value += f[n] - f[n - h]
                if value < target or (value == target) != (n in expect):
                    raise AssertionError(("window", d, k, j, h, n, value, target))
            windows += 1
    return windows


def main():
    # Small direct enumeration checks the polynomial routine without factorization.
    for d in range(2, 6):
        for k in range(d - 1, d*d):
            direct = [0] * d**3
            for a, b, c in product(range(k + 1), repeat=3):
                n = a + d * b + d*d * c
                if n < len(direct):
                    direct[n] += 1
            if direct != coefficients(d, k, len(direct)):
                raise AssertionError(("direct", d, k))

    cases = blocks = inputs = windows = 0
    for d in range(2, 17):
        depth = 0
        while d**(depth + 1) <= 65536:
            depth += 1
        for k in range(d - 1, d*d):
            f = coefficients(d, k, d**depth)
            cases += 1
            inputs += len(f) - 1
            windows += check_windows(d, k, f, depth)
            for m in range(depth):
                start = d**m
                block = f[start:d * start]
                minimum = min(block)
                actual = {i for i, a in enumerate(block, start) if a == minimum}
                value, predicted = prediction(d, k, m)
                if (minimum, actual) != (value, predicted):
                    raise AssertionError((d, k, m, minimum, value, min(actual ^ predicted, default=None)))
                blocks += 1
    print(f"Passed {cases:,} base/cap pairs, {blocks:,} blocks, {inputs:,} positive inputs.")
    print(f"Passed {windows:,} window tests. All minimizing sets match exactly.")


if __name__ == "__main__":
    main()
