"""Exhaustive cap and singularity checks for the examples in Sections.md."""
from itertools import product
import numpy as np


def test_cap(p, A):
    seen = np.zeros(p**3, dtype=bool)
    index = p**np.arange(3)
    seen[A @ index] = True
    assert seen.sum() == len(A)
    t = np.arange(2, p)
    # Inspect every third point of every pair's affine line.
    for j, x in enumerate(A):
        y = A[:j]
        assert not seen[((x+(y-x)[None]*t[:, None, None]) % p) @ index].any()


def check(p):
    k = np.arange(1, p)
    sq = np.zeros(p, dtype=bool)
    sq[k*k % p] = True
    inv = np.array([0]+[pow(int(i), -1, p) for i in k])
    t, x = np.array(list(product(k[~sq[k]], k))).T
    n = np.stack((t, x, (inv[t]-1)*x*x % p), axis=1)
    assert len(n) == (p-1)**2//2
    test_cap(p, n)
    a, b = np.array(list(product(k, repeat=2))).T
    c = (-1-a-b) % p
    X = inv[np.stack((a, b, c), axis=1)[(c != 0) & (~sq[a*b*c % p])]]
    assert len(X) >= (p-2)*(p-3)//2
    test_cap(p, X)
    counts = np.zeros(3, dtype=int)
    for i in range(4):
        v = np.zeros((p**(3-i), 4), dtype=int)
        v[:, i] = 1
        v[:, i+1:] = np.array(list(product(range(p), repeat=3-i)))
        s, x, z, w = v.T
        for j, grad in enumerate([
            [z*w-x*x, -2*s*x, s*w, s*z-3*w*w],
            [z*w+x*x, -2*x*(w-s), s*w, s*z-x*x],
            [x*z+x*w+z*w, s*z+s*w+z*w, s*x+s*w+x*w, s*x+s*z+x*z]
        ]):
            counts[j] += (np.array(grad) % p == 0).all(axis=0).sum()
    assert list(counts) == [2, 3, 4]
    print(f'p={p}: graph cap {len(n)}, Cayley cap {len(X)}, singular points {list(map(int, counts))} OK')


if __name__ == '__main__':
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        check(p)

