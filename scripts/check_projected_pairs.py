from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def difference(p, q):
    return p[0] - q[0], p[1] - q[1]


def square_length(p):
    return p[0] ** 2 + p[1] ** 2


def multiply(z, p):
    return z[0] * p[0] - z[1] * p[1], z[0] * p[1] + z[1] * p[0]


def conjugate(z):
    return z[0], -z[1]


def check_motion(x, y, u, v):
    # Solve u = r*x + t and v = r*y + t in the complex plane.
    source = difference(y, x)
    numerator = multiply(difference(v, u), conjugate(source))
    rotation = tuple(Fraction(a, square_length(source)) for a in numerator)
    assert square_length(rotation) == 1
    assert difference(u, multiply(rotation, x)) == difference(v, multiply(rotation, y))


def check_projection(edges, modulus, mode):
    def project(p):
        x, y = p
        return (x + mode * y + mode**2 * x * y) % modulus

    def gap(x, y):
        return (project(y) - project(x)) % modulus

    def key(edge):
        x, y = edge
        return square_length(difference(x, y)), gap(x, y)

    frequencies = Counter(map(key, edges))
    energy = sum(count**2 for count in frequencies.values())
    assert len(edges)**2 <= len(frequencies) * energy

    pairs = 0
    for first, second in product(edges, repeat=2):
        if key(first) != key(second):
            continue
        x, y = first
        u, v = second
        assert gap(x, u) == gap(y, v)
        check_motion(x, y, u, v)
        check_motion(conjugate(x), conjugate(y), u, v)
        pairs += 1
    assert pairs == energy
    return pairs


def main():
    points = tuple(product(range(-1, 2), repeat=2))
    tests = pairs = 0
    for red in combinations(points, 3):
        blue = tuple(p for p in points if p not in red)
        edges = list(product(red, blue))
        for modulus, mode in product((2, 3, 5), range(3)):
            pairs += check_projection(edges, modulus, mode)
            tests += 1
    assert (tests, pairs) == (756, 33500)
    print("Projected pairs:", tests, "tests,", pairs, "ordered pairs")


if __name__ == "__main__":
    main()
