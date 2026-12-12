"""Exact projective identity and finite Fourier checks for TorusOrbits.md (NumPy)."""
from itertools import combinations, product
import numpy as np


def subspaces(p, d):
    """All row-reduced d by 5 matrices over F_p having rank d."""
    for pivots in combinations(range(5), d):
        free = [(i, j) for i, u in enumerate(pivots)
                for j in range(u + 1, 5) if j not in pivots]
        base = np.zeros((d, 5), dtype=np.int64)
        base[range(d), pivots] = 1
        if not free:
            yield base[None]
            continue
        for start in range(0, p**len(free), 4096):
            ticks = np.arange(start, min(p**len(free), start+4096))
            a = np.tile(base, (len(ticks), 1, 1))
            for (i, j) in free:
                a[:, i, j] = ticks % p
                ticks = ticks // p
            yield a


def powers4(arr):
    # Use unbounded integer arithmetic in the final sum.
    a, counts = np.unique(arr, return_counts=True)
    return sum(int(x)**4*int(c) for x, c in zip(a, counts))


def projective(p):
    rng = np.random.default_rng(6800+p)
    h = np.vstack(list(subspaces(p, 1)))[:, 0, :]
    k = np.arange(p)
    inv = np.array([0]+[pow(i, -1, p) for i in range(1, p)])
    def index(x):
        first = np.argmax(x != 0, axis=-1)
        norm = inv[np.take_along_axis(x, first[..., None], axis=-1)]*x % p
        return norm @ p**np.arange(5)
    lut = np.full(p**5, -1)
    lut[index(h)] = np.arange(len(h))
    # Full line deliberately included. Independent second set is a graph cap.
    line0 = np.where((h[:, 2:] == 0).all(axis=1))[0]
    sample = np.union1d(line0, rng.choice(len(h), p**2+p, replace=False))
    cap = np.array([[1, x, x*x % p, y, y*y % p] for x, y in product(k, repeat=2)])
    members = np.zeros((len(h), 2), dtype=int)
    members[sample, 0] = 1
    members[lut[index(cap)], 1] = 1
    inc = np.stack([(h @ h[u > 0].T % p == 0).sum(axis=1)
                    for u in members.T], axis=-1)
    sizes = members.sum(axis=0)
    planes = [0, 0]
    triples, quads = [0, 0], [0, 0]
    total = 0
    for mat in subspaces(p, 2):
        total += len(mat)
        u, v = mat[:, 0, :], mat[:, 1, :]
        rays = np.concatenate((v[:, None, :],
                               (u[:, None, :]+k[None, :, None]*v[:, None, :]) % p), axis=1)
        ids = lut[index(rays)]
        assert np.all(ids >= 0)
        r = members[ids].sum(axis=1)
        for j in range(2):
            s = members[:, j] == 1
            cnt = ((u @ h[s].T % p == 0) & (v @ h[s].T % p == 0)).sum(axis=1)
            dev = p*p*cnt-sizes[j]
            np.testing.assert_array_equal(dev, (p*inc[ids, j]-sizes[j]).sum(axis=1))
            planes[j] += powers4(dev)
            b = r[:, j]
            triples[j] += int((b*(b-1)*(b-2)).sum())
            quads[j] += int((b*(b-1)*(b-2)*(b-3)).sum())
    g = (p*p-1)*(p*p-p)
    assert total*g == (p**5-1)*(p**5-p)
    assert (triples[1], quads[1]) == (0, 0) and quads[0] > 0
    for j in range(2):
        n, t3, t4 = int(sizes[j]), triples[j], quads[j]
        # Direct count via the dimensions of the spans of (u,v).
        lhs = (g*planes[j]+(p*p-1)*powers4(p*p*inc[:, j]-n)+((p*p-1)*n)**4)
        single = (p-1)*powers4(p*inc[:, j]-n)+((p-1)*n)**4
        lhs -= (p+1)*p**5*single
        rhs = (3*(p+1)*p*((p-1)*n)**2
               +6*(p+1)*p*(p-1)**2*((p-2)*n+t3)
               +(p+1)*p*(p-1)**2*((p-2)*(p-3)*n+t4))
        assert lhs == p**10*rhs, (p, n, lhs, rhs)
        print(f'p={p} lines={total} n={n} T3={t3} T4={t4} moment numerator={rhs} OK')


def fourier(p, a, b):
    rng = np.random.default_rng(p*2311 + b)
    k, P = np.arange(p), p-1
    generator = next(g for g in range(1, p)
                     if len({pow(g, j, p) for j in range(P)}) == P)
    d = np.array([(2*pow(generator, j*a, p)+pow(generator, j*b, p)) % p for j in range(P)])
    Z = np.array([[x, y, 1] for x, y in product(k, repeat=2)])
    X = np.array(list(product(k, repeat=3)))
    psi = np.exp(2j*np.pi*k/p)
    def eq(x, y):
        np.testing.assert_allclose(x, y, atol=2e-9, rtol=2e-9)
    theta = np.exp(-2j*np.pi/P*np.arange(P)[:, None]*np.arange(P))
    # Compare the normalized orbit transform with the empirical incidence signal.
    s = rng.integers(P, size=p*p+1)
    L = X[rng.integers(1, len(X), size=len(s))]
    direct = (p*((L@Z.T % p)[:, :, None] ==
                 d[(np.arange(P)-s[:, None]) % P][:, None, :])-1).mean(axis=0)
    F = (p/P*theta @ (d[:, None] == k)- (np.arange(P) == 0)[:, None])
    eq(F.sum(axis=1), 0)
    orb = np.fft.fft(direct, axis=1)/P
    for j in range(P):
        eq(orb[:, j], (theta[j, s, None]*F[j, L@Z.T % p]).mean(axis=0))
    # Exact expansions used before the toric bounds, split torus only.
    for _ in range(80):
        l, c = rng.integers(1, p, size=2)
        inc = (d[None, :]-l*d[:, None]-c) % p == 0
        sym = theta.conj() @ inc @ theta.T
        z = (d[None, :]-l*d[:, None]-c) % p
        spec = theta.conj() @ psi[(z[None, :, :]*k[1:, None, None]) % p].sum(axis=0) @ theta.T
        eq(np.diag(sym), np.diag(spec)/p+(np.arange(P) == 0)*P**2/p)
        coeff = np.r_[rng.integers(1, p, size=3), -1]
        ls = np.vstack((np.eye(3, dtype=int), coeff[:3]))
        js = rng.integers(P, size=4)
        vals = F[js[:, None], ls @ X.T % p]
        eq(vals.prod(axis=0).mean(),
           (np.fft.fft(F, axis=1)[js[:, None], (coeff[:, None]*k[1:]) % p]/p).prod(axis=0).sum())
    print(f'p={p} exponents=({a},{b}) orbit coefficients, two/four evaluation expansions OK')


if __name__ == '__main__':
    for p in (3, 5, 7):
        projective(p)
    for p in (7, 11, 13, 17):
        for a, b in ((1, -1), (1, 3), (-2, 3), (2, 5)):
            fourier(p, a, b)

