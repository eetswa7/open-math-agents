"""Exact checks of SecantSpectrum.md. Requires SymPy."""
from itertools import product
from collections import Counter
from random import Random
import sympy as sp


def verify(p,seed):
    rng=Random(seed)
    zero=(0,)*5
    rays=[(0,)*j+(1,)+a for j in range(5) for a in product(range(p),repeat=4-j)]
    ray={tuple(t*x%p for x in a):a for a in rays for t in range(1,p)}
    ray[zero]=zero
    def add(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))
    rng.shuffle(rays)
    cap=[]
    banned=set()
    for a in rays:
        if a in banned: continue
        for b in cap:
            for t in range(1,p):
                banned.add(ray[add(a,tuple(t*x for x in b))])
        cap.append(a)
    n=len(cap)
    Q=p**5
    C=[v for v in ray if ray[v] in cap]
    N=len(C)
    assert N==n*(p-1)
    T=Counter(add(a,b) for a in C for b in C)
    assert T[zero]==N
    assert all(T[x]==p-2 if x in C else T[x]<=n for x in ray if x!=zero)
    def perp(h,a):
        return sum(x*y for x,y in zip(h,a))%p==0
    F={h:p*sum(perp(h,a) for a in cap)-n for h in rays+[zero]}
    assert F[zero]==N
    assert (p-1)*sum(F[a]**3 for a in rays)+N**3==Q*N*(p-2)
    d={a:-F[a] for a in rays if F[a]<0}
    B=(p-1)*sum(t**3 for t in d.values())
    assert B>=N**3-Q*N*(p-2)
    for refined in (False,True):
        # Multiply the shifted weight by 800n to keep arithmetic integral.
        w={a:n*(20*t+3*p*p)**2+400*t**3 if refined else t*t for a,t in d.items()}
        G=(p-1)*sum(w.values())
        D=(p-1)*sum(w[h]*d[h] for h in w)
        W=(p-1)*sum(t*t for t in w.values())
        g={a:p*sum(v for h,v in w.items() if perp(h,a))-sum(w.values()) for a in rays+[zero]}
        assert g[zero]==G and sum(g[ray[x]] for x in C)==-D
        assert sum(g[a]**2 for a in ray.values())==Q*W
        lhs=sum(v*g[ray[x]]**2 for x,v in T.items())
        rhs=(p-1)*sum(w[h]*w[k]*F[ray[add(h,tuple(t*x for x in k))]]**2
                      for h in w for k in w for t in range(1,p))
        assert lhs==rhs
        assert lhs>=N*N*W+(p-2)*(p-1)*sum(w[h]**2*d[h]**2 for h in w)
        assert lhs*N<=N*(n*Q*W+(N-n)*G*G)-(n-p+2)*D*D
        # (6) after multiplying by 25 N, with lambda = p^2/5.
        L=p*p
        assert (25*(n-p+2)+10*L)*D**2<=N*((25*Q*n-(5*N-L)**2)*W
            -(p-2)*(p-1)*sum(w[h]**2*(5*d[h]+L)**2 for h in w)
            +(25*(N-n)+L**2)*G**2)
    print(f'p={p}, seed={seed}, projective cap={n}, deficient hyperplanes={len(d)} OK')


def expansion():
    p,x=sp.symbols('p x')
    n=p**3/2+x*p**2
    N=n*(p-1)
    Q=p**5
    B=N**3-Q*N*(p-2)
    S=Q*N-N**2
    A=(n-p+2)/N
    J=Q*n-N**2-(p-2)*n**2
    b,c=sp.symbols('b c')
    shift=c*p**2
    G=(S+2*b*p**2*N+Q*b*b*p**4+B/n)/2
    bound=(A+2*shift/N)*B-J*n+J*n/B*(b/2)*p**11-(N-n+shift**2)*G**2/B
    diff=sp.factor(sp.limit(bound/p**10,p,sp.oo))
    coefficient=sp.solve(diff,x)[0]
    assert sp.expand(coefficient-(sp.Rational(3,4)-b-c+
        8*(1+2*c**2)*(sp.Rational(3,8)+b**2/2)**2))==0
    result=coefficient.subs({b:sp.Rational(3,20),c:sp.Rational(1,5)})
    assert result==sp.Rational(3377987,2000000)<sp.Rational(169,100)
    print('General coefficient:',coefficient)
    print('Second coefficient:',result)


if __name__=='__main__':
    for p in (3,5):
        for seed in (68,263283):
            verify(p,seed)
    expansion()
