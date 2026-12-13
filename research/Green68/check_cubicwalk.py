"""Exact finite-field checks for Secant walks and caps on cubic threefolds.
NumPy is used for the arrays. These examples do not check the asymptotics.
"""
from itertools import product
import numpy as np


def fermat(p):
    """Projective points of the smooth cubic sum X_i^3=0."""
    pts = []
    for i in range(5):
        a = np.zeros((p**(4-i), 5), dtype=np.int64)
        a[:, i] = 1
        a[:, i+1:] = list(product(range(p), repeat=4-i))
        pts.extend(a[(a**3).sum(axis=1) % p == 0])
    return np.array(pts)


def differential(p, seed=68):
    rng = np.random.default_rng(seed+p)
    pts = fermat(p)
    inv = np.array([0]+[pow(t,-1,p) for t in range(1,p)])

    def A(x):
        return x**2 % p

    def det3(C):
        return int(C[0] @ np.cross(C[1], C[2]) % p)

    def inverse(M):
        B = np.column_stack((M, np.eye(len(M), dtype=int)))
        for i in range(len(M)):
            q = np.flatnonzero(B[i:,i] % p)
            if not len(q):
                return
            j = i+q[0]
            B[[i,j]] = B[[j,i]]
            B[i] = B[i]*inv[B[i,i] % p] % p
            coeff = B[:,i].copy()
            coeff[i] = 0
            B = (B-coeff[:,None]*B[i]) % p
        return B[:,len(M):]

    def graph(y, z, W, dual, a):
        P, Q = int(A(y) @ a % p), int(A(a) @ y % p)
        L, R = int(A(z) @ a % p), int(A(a) @ z % p)
        v, ell = dual[2:] @ a % p, A(a) @ W % p
        ev = int(ell @ v % p)
        if min(P, Q, L, R, ev) == 0:
            return
        s = Q*L*int(inv[P*R % p]) % p
        c = -int(A(z) @ y)*int(inv[A(y) @ z % p]) % p
        B = (s*np.eye(3,dtype=int)+(c-s)*np.outer(v,ell)*inv[ev]) % p
        for u in W.T:
            t = (Q*inv[P]*(u-int(A(a)@u)*int(inv[Q])*y)) % p
            assert A(a) @ t % p == 0
            for i, x in enumerate((y,z)):
                P0, Q0 = int(A(x) @ a % p), int(A(a) @ x % p)
                w = (Q0*x-P0*a) % p
                assert A(w)@w % p == 0
                # Differentiate F(b,b,w)*w-F(w,w,b)*b directly at b=a.
                raw = (2*(a*w@t)*w-(A(w)@t)*a-(A(w)@a)*t) % p
                pred = ((P0*t-(A(x)@t)*a)*inv[Q0]) % p
                modx = dual @ (raw-pred*Q0**3) % p
                modx[i] = 0
                assert not np.any(modx)
                got = dual[2:] @ pred % p
                want = dual[2:] @ u % p
                if i:
                    want = B @ want % p
                np.testing.assert_array_equal(got, want)
        return B, s, c, v, ell, ev

    tests = ranks = 0
    for _ in range(1000):
        y,z,a,b = pts[rng.integers(len(pts), size=4)]
        yy, zz = A(y) @ z % p, A(z) @ y % p
        if not yy or not zz:
            continue
        W = rng.integers(p, size=(5,3))
        W = (W - np.outer(z, (A(y) @ W)*inv[yy] % p)
             - np.outer(y, (A(z) @ W)*inv[zz] % p)) % p
        dual = inverse(np.column_stack((y,z,W)))
        if dual is None:
            continue
        assert not np.any(A(y)@W % p) and not np.any(A(z)@W % p)
        a1 = graph(y,z,W,dual,a)
        a2 = graph(y,z,W,dual,b)
        if a1 is None or a2 is None:
            continue
        B,s,c,v,l,e = a1
        C,t,_,w,h,f = a2
        det = det3(B-C)
        assert (det*e*f-(s-t)*(c-t)*(s-c)*(e*f-int(l@w)*int(h@v))) % p == 0
        tests += 1
        ranks += int(det != 0)
        if tests == 150:
            break
    assert ranks > 0
    print(f'F_{p} Fermat cubic: {len(pts)} points, {tests} derivative and determinant checks, '
          f'{ranks} invertible differences')


def walk(p):
    pts = fermat(p)
    n = len(pts)
    inv = np.array([0]+[pow(t,-1,p) for t in range(1,p)])
    def key(v):
        i = (v != 0).argmax(axis=1)
        return ((v*inv[v[np.arange(n), i], None]) % p) @ p**np.arange(5)
    lookup = np.full(p**5,-1)
    lookup[key(pts)] = np.arange(n)
    r = np.full((n, n), -1)
    for i,a in enumerate(pts):
        P, Q = (pts**2) @ a % p, pts @ (a**2) % p
        w = (Q[:,None]*pts-P[:,None]*a) % p
        good = (P*Q % p != 0)
        r[i,good] = lookup[key(w)[good]]
        assert np.all(r[i,good] >= 0)
        np.testing.assert_array_equal(r[i,r[i,good]], np.where(good)[0])
    np.testing.assert_array_equal(r,r.T)
    # Test the paired operator and the Cauchy-Schwarz step on a random function.
    rng = np.random.default_rng(680+p)
    f = (rng.random(n) < 0.27).astype(float)
    g = f-f.mean()
    G = np.outer(g,g)
    def S(H):
        C = np.pad(H, ((0,1),(0,1)))
        t = np.zeros_like(H)
        for row in r:
            t += C[row[:,None],row[None,:]]
        return t/n
    SH = S(G)
    inner = (np.outer(f,f)*SH).mean()
    t = (f[None,:]*np.append(g,0)[r]).mean(axis=1)
    np.testing.assert_allclose(inner, (t*t).mean(), atol=1e-12)
    assert (f@t/n)**2 <= f.mean()*inner+1e-12
    S3H = S(S(SH))
    norm = lambda v: np.sqrt(np.mean(v*v))
    assert norm(SH)**3 <= norm(G)**2*norm(S3H)+1e-12
    print(f'F_{p} paired operator: {n*n} starting pairs, involution, correlation and norm checks OK')


def root_cover(p):
    rng = np.random.default_rng(p+780)
    inv = np.array([0]+[pow(t,-1,p) for t in range(1,p)])
    N = 3000
    for c in (0, 1):
        a, d = 2, 3
        u,v = rng.integers(1,p,(2,N))
        x,y,s,t = rng.integers(p, size=(4,N))
        D = lambda x,y: (x*x+2*y*y) % p
        Z = lambda u,x,y: (-a*D(x,y)-c*u*u-d*inv[u]) % p
        b = (a*D(x-s,y-t)+c*(u-v)**2) % p
        u3 = -d*(u-v)**2*inv[u*v*b % p] % p
        scale = (u3-u)*inv[(v-u) % p] % p
        x3, y3 = (x+scale*(s-x)) % p, (y+scale*(t-y)) % p
        z3 = (Z(u,x,y)+scale*(Z(v,s,t)-Z(u,x,y))) % p
        good = (u != v) & (b != 0) & (u3 != u) & (u3 != v)
        np.testing.assert_array_equal(z3[good], Z(u3,x3,y3)[good])
        print(f'F_{p} formula (9), c={c}: {good.sum()} different-point triples OK')


if __name__ == '__main__':
    for prime in (7, 11, 13, 17, 19, 23):
        differential(prime)
        root_cover(prime)
    for prime in (5,7):
        walk(prime)

