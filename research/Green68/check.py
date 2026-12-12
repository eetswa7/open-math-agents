"""Finite checks for the two circle calculations in torus.tex. Standard Python 3."""
from itertools import combinations, product


def check(p):
    squares = {i * i % p for i in range(1, p)}
    d = next(i for i in range(1, p) if i not in squares)

    def norm(x):
        return (x[0] ** 2 - d * x[1] ** 2) % p

    def mix(t, x, y):
        return tuple((a + t * (b - a)) % p for a, b in zip(x, y))

    def cap(points):
        for x, y in combinations(points, 2):
            for t in range(2, p):
                assert mix(t, x, y) not in points, (p, x, y, t)

    plane = list(product(range(p), repeat=2))
    circles = {r: [a for a in plane if norm(a) == r] for r in range(1, p)}
    U = circles[1]
    assert all(len(C) == p + 1 for C in circles.values())
    # Test the secant-parameter method, including all points and both endpoints.
    weights = {x: set() for x in plane}
    for t in range(2, p):
        for a, b in product(U, repeat=2):
            weights[mix(t, a, b)].add(t)
    low = min(len(weights[x]) for x in plane if x != (0, 0))
    assert 2 * low > p - 2

    # A direct discriminant test on all nonzero radii. For fixed norm of
    # the first point the set of resulting norms is rotation invariant.
    count = 0
    for t in range(2, p):
        s = 1 - t
        for a, b in product(circles, repeat=2):
            x = circles[a][0]
            reached = {norm(mix(t, x, y)) for y in circles[b]}
            for c in circles:
                disc = ((c - s*s*a - t*t*b)**2 - 4*s*s*t*t*a*b) % p
                assert (c not in reached) == (disc in squares)
                count += 1

    # Directly test all lines through pairs of points of the construction.
    T = {a+b for a, b in product(U, repeat=2)}
    radii = [r for r in range(2, p) if r not in squares and r-1 not in squares]
    if radii:
        C = circles[radii[0]]
        extension = T | {(0, 0)+a for a in C} | {a+(0, 0) for a in C}
        assert len(extension) == (p+1)*(p+3)
        cap(extension)
        size = len(extension)
    else:
        assert p == 3
        cap(T)
        size = None
    print(f"{p:3} {d:3} {low:5} {count:8} {str(radii[:1]):>5} {str(size):>6}", flush=True)


if __name__ == "__main__":
    print("  p   d   min    tests   [λ]    cap")
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        check(prime)
