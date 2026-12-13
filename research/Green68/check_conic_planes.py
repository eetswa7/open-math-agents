"""Numerical identities in ConicPlanes.md, using exact finite-field and rational arithmetic."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from collections import Counter
from math import gcd


def cap(p, size):
    rand = Random(1368*p+size)
    pool = list(product(range(p), repeat=4))
    rand.shuffle(pool)
    forbidden = set()
    a = []
    for x in pool:
        if x not in forbidden:
            for y in a:
                for t in range(2, p):
                    forbidden.add(tuple((u+t*(v-u)) % p for u, v in zip(x, y)))
            a.append(x)
        if len(a) == size:
            break
    return a


def moments(p, a):
    # All RREF two-row coefficient matrices on the ambient four-space.
    counts = Counter()
    for i, j in combinations(range(4), 2):
        free = [(u, k) for u, lead in enumerate([i, j]) for k in range(lead+1, 4) if k != j]
        for entries in product(range(p), repeat=len(free)):
            m = [[0]*4 for _ in range(2)]
            m[0][i] = m[1][j] = 1
            for (u, k), v in zip(free, entries):
                m[u][k] = v
            fibres = Counter(tuple(sum(u*v for u, v in zip(row, x)) % p for row in m) for x in a)
            counts.update(fibres.values())
            counts[0] += p*p-len(fibres)
    tot = sum(counts.values())
    assert tot == p**2*(p**2+1)*(p**2+p+1)
    n = len(a)
    def avg(f):
        return Fraction(sum(f(x)*c for x, c in counts.items()), tot)
    mu = Fraction(n, p*p)
    b = Fraction(n*(n-1), p*p*(p*p+1))
    assert avg(lambda x:x) == mu
    assert avg(lambda x:x*(x-1)) == b
    assert avg(lambda x:x*(x-1)*(x-2)) == b*(n-2)*Fraction(p*p-p, p**4-p)
    t = mu**2/p
    L = (44*p+40)//45
    v = avg(lambda x:(x-mu)**2)
    w = avg(lambda x:(x-mu)**3)
    assert avg(lambda x:(L-x)*(x-mu+t)**2) == (L-mu)*(v+t*t)-w-2*t*v
    return tot


def local(p):
    # Build a smooth implicit equation z-A t^2-B t z-C z^2 in random ambient slanted
    # coordinates x=t, y=u+s*z. Add terms vanishing on u=0, so that the chosen
    # plane section is a conic. Reconstruct the formal graph by iteration.
    rand = Random(113*p)
    for _ in range(100):
        A, B, C, s, m, n, zc = [rand.randrange(1, p) for _ in range(7)]
        # z = A*x^2+B*x*z+C*z^2 + (y-s*z)*(m*x+n*y+zc*z).
        def prod(a, b):
            return {i:sum(a.get(j, 0)*b.get(i-j, 0) for j in range(i+1)) % p for i in range(6)}
        def add(*vs):
            return {i:sum(c*a.get(i, 0) for c, a in vs) % p for i in range(6)}
        def scaled(r):
            x, y, z = {1:1}, {1:s*r % p}, {}
            for _ in range(5):
                z = add((A, prod(x,x)), (B, prod(x,z)), (C, prod(z,z)),
                        (1, prod(add((1,y),(-s,z)), add((m,x),(n,y),(zc,z)))))
            return z
        # Find [r^0,...,r^3] of Q(v+rw),...,J(v+rw) from exact polynomial interpolation.
        def mul(a, b):
            return [sum(a[j]*b[i-j] for j in range(i+1)) % p for i in range(4)]
        def lin(*vs):
            return [sum(c*a[i] for c,a in vs) % p for i in range(4)]
        def inv(a):
            out = [pow(a[0], -1, p),0,0,0]
            for i in range(1,4):
                out[i] = -out[0]*mul(a,out)[i] % p
            return out
        def interp(values):
            out = [0]*4
            for i, val in enumerate(values):
                b = [val,0,0,0]
                for j in range(len(values)):
                    if i != j:
                        b = lin((pow(i-j,-1,p), mul(b,[-j,1,0,0])))
                out = lin((1,out),(1,b))
            return out
        vals = [scaled(i) for i in range(6)]
        Q,U,D,J = [interp([z[j] for z in vals]) for j in range(2,6)]
        qi = inv(Q)
        q2, q3 = mul(qi,qi), mul(mul(qi,qi),qi)
        L = mul(U,qi)
        M = mul(lin((1,D),(-1,mul(U,L))), q2)
        N = lin((-1,mul(mul(U,M),q2)),(1,mul(lin((1,mul(U,mul(L,L))),(-2,mul(D,L)),(1,J)),q3)))
        t = [(Q[i]+(L[i-1] if i>0 else 0)+(M[i-2] if i>1 else 0)+(N[i-3] if i>2 else 0)) % p for i in range(4)]
        assert t == [A, B, C, 0]
    return 100


if __name__ == "__main__":
    cases = [(p,n) for p in [3,5,7] for n in [6, 12, 20]]
    print("Affine plane sections counted:", sum(moments(p, cap(p,n)) for p,n in cases))
    print("Verified all three factorial moments and the weighted inequality expansion on",len(cases),"caps")
    print("Conic graph coefficient checks through order five:", sum(local(p) for p in [7,11,13,29,43,101,211]))
    rem = min((40-i)%45 for i in range(45) if gcd(i,45) == 1)
    assert rem == 2
    print("Second term before rounding:", Fraction(8,9)-Fraction(45,44))
    print("Second term with rounding:", Fraction(40-rem,45)-Fraction(45,44))
    print("Finite checks only. The geometric and asymptotic assertions are not tested here.")
