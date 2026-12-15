"""Exact integer checks for SpectralRecovery and the parity counts in small spaces."""
from itertools import product, combinations
from collections import Counter
from random import Random
import sympy as sp


def verify(p,seed):
    rng=Random(seed)
    zero=(0,)*5
    rays=[(0,)*j+(1,)+a for j in range(5) for a in product(range(p),repeat=4-j)]
    def mult(t,v):
        return tuple(t*x%p for x in v)
    ray={mult(t,a):a for a in rays for t in range(1,p)}
    ray[zero]=zero
    def add(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))
    def join(a,b):
        return frozenset([b]+[ray[add(a,mult(t,b))] for t in range(p)])
    rng.shuffle(rays)
    cap=set()
    banned=set()
    for a in rays:
        if a in banned: continue
        for b in cap: banned.update(join(a,b))
        cap.add(a)
    n=len(cap)
    Q=p**5
    C=[v for v in ray if ray[v] in cap]
    N=len(C)
    T=Counter(add(a,b) for a in C for b in C)
    def perp(h,a):
        return sum(x*y for x,y in zip(h,a))%p==0
    F={h:p*sum(perp(h,a) for a in cap)-n for h in rays+[zero]}
    for a in rays:
        assert n-T[a]==sum(len(cap & join(a,b))==1 for b in cap) if a not in cap else T[a]==p-2
    w={a:F[a]**2 for a in rays if -2*F[a]>n}
    g={a:p*sum(v for h,v in w.items() if perp(h,a))-sum(w.values()) for a in rays+[zero]}
    # e is the nonzero residual in (2) multiplied by 8p^16.
    e={a:8*g[a]**2-2*g[a]*p**8-p**16*(a in cap) for a in rays+[zero]}
    R=Counter()
    for a,b in product(w,repeat=2):
        for t in range(1,p):
            R[ray[add(a,mult(t,b))]]+=w[a]*w[b]
    R[zero]*=p-1
    # R counts the sum over ratios, once per nonzero output representative.
    transformed={a:8*Q*R[a]-2*p**8*Q*w.get(a,0)-p**16*F[a]-e[zero] for a in rays+[zero]}
    assert sum(transformed[v]**2 for v in ray.values())==Q*(p-1)*sum(e[a]**2 for a in rays)
    for h in rng.sample(rays,20)+[zero]:
        assert transformed[h]==p*sum(e[a] for a in rays if perp(h,a))-sum(e[a] for a in rays)
    for a,b in combinations(w,2):
        line=join(a,b)
        assert sum(F[h] for h in line)==p*p*sum(perp(a,v) and perp(b,v) for v in cap)-n
        assert sum(F[h]**2 for h in line-{a,b})*(p-1)>=(-F[a]-F[b]-n)**2
    # In sampled hyperplanes test the parity transfer after arbitrary toggles.
    U=cap.symmetric_difference(rng.sample(rays,p))
    for h in rng.sample(rays,15):
        V=[a for a in rays if perp(h,a)]
        a,b=rng.sample(V,2)
        line=join(a,b)
        planes={frozenset(line.union(*(join(v,x) for x in line))) for v in V if v not in line}
        assert len(planes)==p+1
        assert sum(len(P & U) for P in planes)==len(U.intersection(V))+p*len(line & U)
    print(f'p={p} seed={seed} cap={n} heavy rays={len(w)} recovery, pencils and toggled parity OK')


def constants():
    p,x=sp.symbols('p x')
    n=p**3/2+x*p**2
    N=n*(p-1)
    Q=p**5
    B=N**3-Q*N*(p-2)
    J=Q*n-N**2-(p-2)*n**2
    A=(n-p+2)/N
    coeff=sp.limit((A*B-J*n)/p**10,p,sp.oo)
    bound=sp.solve(coeff-(sp.Rational(1,32)-sp.Rational(1,64))*8,x)
    assert bound==[1]
    print('Coefficient on left:',coeff,'second term threshold:',bound[0])


if __name__=='__main__':
    for p in (3,5):
        for seed in (68,14):
            verify(p,seed)
    constants()
