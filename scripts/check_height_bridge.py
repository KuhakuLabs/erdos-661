from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def differences(first, second):
    return Counter((b[0] - a[0], b[1] - a[1]) for a, b in product(first, second))


def thresholds(n, all_pairs):
    # c = exp(v). Evaluate exp(-|v| - |log(8/rho)|) by rational arithmetic.
    scales = (Fraction(1, 2), Fraction(1), Fraction(2))
    tolerances = tuple(map(Fraction, ("1/8", "1", "4", "8", "16")))
    for c, rho in product(scales, tolerances):
        cutoff = 2 * n * min(c, 1 / c) * min(8 / rho, rho / 8)
        hits = sum(m for m in all_pairs.values() if m >= cutoff)
        capacity = 2 * n * c
        assert capacity * cutoff <= rho * n**2 / 2
        if cutoff == 2 * n:
            assert hits == 2 * n  # Only diagonal pairs meet this threshold.
        yield capacity, rho, cutoff, hits


def balanced_boards():
    board = tuple(product(range(2), range(3)))
    for n in range(1, 4):
        for red in combinations(board, n):
            remaining = [p for p in board if p not in red]
            for blue in combinations(remaining, n):
                yield red, blue


def main():
    counts = Counter()
    for red, blue in balanced_boards():
        n = len(red)
        all_pairs = differences(red + blue, red + blue)
        cross = differences(red, blue)
        assert all_pairs[0, 0] == 2 * n and sum(all_pairs.values()) == 4 * n**2
        counts["boards"] += 1
        tests = list(thresholds(n, all_pairs))
        # Include both the diagonal and a displacement absent from the board.
        candidates = list(cross) + [(0, 0), (99, 99)]
        for size in range(len(candidates) + 1):
            for subset in combinations(candidates, size):
                covered = sum(cross[z] for z in subset)
                for capacity, rho, cutoff, hits in tests:
                    counts["checks"] += 1
                    assert covered <= hits + size * cutoff
                    if size <= capacity and covered > rho * n**2:
                        counts["forced"] += 1
                        assert Fraction(hits, 4 * n**2) > rho / 8
    assert (counts["boards"], counts["checks"], counts["forced"]) == (140, 291600, 38028)
    print("Height bridge:", dict(counts))


if __name__ == "__main__":
    main()
