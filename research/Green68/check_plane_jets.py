"""Finite tests for PlaneSections.md and ConicExtension.md. Python 3, no dependencies."""
from itertools import product
from random import Random

rng = Random(17068)


def mul(f, g, p):
    v = [0] * len(f)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g[:len(f)-i]):
                v[i+j] = (v[i+j]+a*b) % p
    return v


def columns(h, d, p):
    one = [1] + [0]*(len(h)-1)
    z = [one]
    for _ in range(d):
        z.append(mul(z[-1], h, p))
    return [(i, j, [0]*i + z[j][:len(h)-i]) for i in range(d+1) for j in range(d-i+1)]


def pivots(rows, p):
    a = [r[:] for r in rows]
    cols = []
    for j in range(len(a[0])):
        u = len(cols)
        k = next((k for k in range(u, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[u], a[k] = a[k], a[u]
        f = pow(a[u][j], -1, p)
        a[u] = [x*f % p for x in a[u]]
        for k in range(u+1, len(a)):
            b = a[k][j]
            a[k] = [(x-b*y) % p for x, y in zip(a[k], a[u])]
        cols.append(j)
    return cols


def det(a, p):
    a = [r[:] for r in a]
    c = 1
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[k], a[i] = a[i], a[k]
            c = -c
        c = c*a[i][i] % p
        t = pow(a[i][i], -1, p)
        for j in range(i+1, len(a)):
            m = t*a[j][i]
            a[j] = [(x-m*y) % p for x, y in zip(a[j], a[i])]
    return c


def graph_terms(d, p):
    # z = x^2 + y^2 + w^2 + mixed terms of total degree 2 or 3 in (x,y,w,z)
    coeff = {(2, 0, 0, 0): 1, (0, 2, 0, 0): 1, (0, 0, 2, 0): 1}
    for a in product(range(d+1), repeat=4):
        if 2 <= sum(a) <= d and a not in coeff:
            coeff[a] = rng.randrange(p)
    return coeff


def power_terms(v, coeff, p):
    c = {}
    for (i, j, k, m), z in coeff.items():
        key = (i+j+k, m)
        c[key] = (c.get(key, 0)+z*pow(v[0], i, p)*pow(v[1], j, p)*pow(v[2], k, p)) % p
    return c


def vertical(v, coeff, p, n=22):
    h = [0]*n
    terms = power_terms(v, coeff, p)
    for j in range(2, n):
        sq = mul(h, h, p)
        powers = [[1]+[0]*(n-1), h, sq, mul(sq, h, p)]
        h[j] = sum(c*powers[m][j-i] for (i, m), c in terms.items() if j >= i) % p
    return h


def minor_vector(v, coeff, d, p, orders):
    c = columns(vertical(v, coeff, p), d, p)
    rows = [[cs[k] for _, _, cs in c] for k in orders]
    ans = {}
    for j, (i, l, _) in enumerate(c):
        ans[i, l] = (-1)**j * det([r[:j]+r[j+1:] for r in rows], p) % p
    return ans


def jet_checks():
    total = 0
    for p in [43, 71, 101, 211]:
        for d in [2, 3]:
            for _ in range(5):
                coeff = graph_terms(d, p)
                v = [rng.randrange(p) for _ in range(3)]
                c = columns(vertical(v, coeff, p), d, p)
                orders = pivots([r for _, _, r in c], p)
                assert len(orders) == len(c)-1
                B = sum(orders)-sum(i for i, j, _ in c)
                assert B >= -d
                for _ in range(10):
                    x = [rng.randrange(p) for _ in range(3)]
                    scale = rng.randrange(1, p)
                    m = minor_vector(x, coeff, d, p, orders)
                    m2 = minor_vector([scale*t % p for t in x], coeff, d, p, orders)
                    terms = power_terms(x, coeff, p)
                    for (i, j), a in m.items():
                        assert m2[i, j] == a*pow(scale, B+i, p) % p
                        target = int((i,j) == (0,1))-terms.get((i,j),0)
                        assert a == target*m[0,1] % p
                    total += 1
    print("Cofactor checks against known implicit quadrics and cubics:", total)


def involutions(p):
    inf = (0, 0, 1)
    conic = [(1, t, t*t % p) for t in range(p)]+[inf]
    count = 0
    for X, Y, Z in [(1, y, z) for y in range(p) for z in range(p)]+[(0, 1, z) for z in range(p)]:
        if (X*Z-Y*Y) % p == 0:
            continue
        def chord(t):
            a, b = (1, 0) if t == p else (t, 1)
            num, den = (Y*a-Z*b) % p, (X*a-Y*b) % p
            assert num or den
            return num*pow(den, -1, p) % p if den else p
        fixed = 0
        for t in range(p+1):
            s = chord(t)
            assert chord(s) == t
            if s == t:
                fixed += 1
                assert ((Z-2*Y*t+X*t*t) if t != p else X) % p == 0
            else:
                assert det([[X,Y,Z], list(conic[t]), list(conic[s])], p) == 0
            count += 1
        assert fixed <= 2
    return count


def plane_count(p):
    d = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    def sq(v):
        a, b = v
        return ((a*a+d*b*b) % p, 2*a*b % p)
    K = set(product(range(p), repeat=2))
    directions = [(1, t) for t in range(p)]+[(0, 1)]
    counts = {z: 0 for z in K}
    for v in directions:
        x, y = sq(v)
        for a in range(1, p):
            counts[a*x % p, a*y % p] += 1
    squares = {sq(v) for v in K-{(0,0)}}
    assert all(counts[z] == 2*(z in squares) for z in K)
    return len(K)


if __name__ == "__main__":
    jet_checks()
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    print("Chord and involution checks including points at infinity:", sum(involutions(p) for p in primes))
    print("Square-offset plane multiplicities checked:", sum(plane_count(p) for p in primes))
    print("These finite checks do not establish asymptotic, geometric or expansion claims.")
