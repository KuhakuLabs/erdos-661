from collections import Counter
from fractions import Fraction as F
from itertools import product


def main():
    red = [(0, 0), (0, 1)]
    blue = [(1, 0), (1, 1)]
    n = len(red)
    edges = [(x, y, sum((i-j)**2 for i, j in zip(x, y)))
             for x in red for y in blue]
    mult = Counter(h for _, _, h in edges)
    k = len(mult)
    assert mult == {1: n, 2: n}
    pairs = [(h, x[1], y[1], z[1], u[1])
             for x, y, h in edges for z, u, g in edges if h == g]
    assert len(pairs) == 8
    # Keep every atom at the first label once, every other atom thrice.
    tilt = [1 if h == 1 else 3 for h, *_ in pairs]
    old = F(mult[1], n*n)
    actual = F(sum(t for t, (h, *_) in zip(tilt, pairs) if h == 1),
               sum(tilt))
    assert F(max(tilt)*len(tilt), sum(tilt)) == F(3, 2)
    assert actual == F(1, 4) < F(1, n) == old
    print("square", old, actual, "cap", F(3, 2))

    laws = failures = screens = selective = 0
    # Every nonempty tilt in {0,1,2} of cap <= 2, including 0-1 cuts.
    for t in product(range(3), repeat=len(pairs)):
        total = sum(t)
        if not total or max(t)*len(pairs) > 2*total:
            continue
        laws += 1
        masses = Counter()
        cells = Counter()
        for weight, (h, x, y, z, u) in zip(t, pairs):
            masses[h] += weight
            # A cell index that may reveal the label, even completely.
            cells[(x == z, x == y), h] += weight
        failures += any(0 < count*n < total for count in masses.values())
        for v in [F(1, 8), F(1, 4), F(1, 2), F(2, 3), F(1)]:
            # v models exp(-u); the cut uses strict inequality.
            screens += 1
            bad = {h for h in mult if n*masses[h] < total*v}
            removed = sum(masses[h] for h in bad)
            assert F(removed, total) <= k*v/n
            # A choice of one bad h per cell has no greater total cost.
            selected = sum(max((cells[i, h] for h in bad), default=0)
                           for i in product(range(2), repeat=2))
            assert selected <= removed
            selective += selected > 0
            for (i, h), count in cells.items():
                if count and h not in bad:
                    m = sum(cells[i, g] for g in mult)
                    # P(h|i) = exp(imath(i;h)) P(h).
                    ratio = F(count*total, m*masses[h])
                    assert F(count, m) >= ratio*v/n
    print("laws failures screens positive_selections",
          laws, failures, screens, selective)
    assert (laws, failures, screens) == (3996, 3206, 19980)
    assert selective > 0


if __name__ == "__main__":
    main()
