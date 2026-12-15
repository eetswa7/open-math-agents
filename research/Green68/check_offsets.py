"""Exact checks for OffsetMoments.md. Pure Python, including rational comparisons."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product, combinations
from random import Random


def verify(p):
    q=p*p
    ns=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
    K=range(q)
    def encode(x,y):
        return x%p+p*(y%p)
    plus=[[encode(a+b,(a//p)+(b//p)) for b in K] for a in K]
    times=[[encode(a*b+ns*(a//p)*(b//p),a*(b//p)+b*(a//p)) for b in K] for a in K]
    neg=[encode(-x,-(x//p)) for x in K]
    bar=[encode(x,-(x//p)) for x in K]
    sq=[times[x][x] for x in K]
    tr=[2*x%p for x in K]
    inv=[0]+[times[x].index(1) for x in range(1,q)]
    etas=[1]+[p+i for i in range(p)]
    # Check the parametrization of all binary cubics and independence
    # of the four evaluations even for directions at infinity.
    vals={}
    for C,E in product(K,repeat=2):
        vals[C,E]=tuple((times[z][bar[z]]*tr[plus[times[z][C]][
            times[times[sq[bar[z]]][bar[E]]][inv[times[4%p][z]]]]])%p
            for z in etas)
    for cols in combinations(range(p+1),4):
        assert len({tuple(v[j] for j in cols) for v in vals.values()})==p**4
    rng=Random(140068+p)
    pts=list(product(K,repeat=2))
    rng.shuffle(pts)
    cap,banned=[],set()
    for x,y in pts:
        if (x,y) in banned: continue
        for z,t in cap:
            for i in range(p):
                banned.add((plus[times[i][z]][times[(1-i)%p][x]],
                            plus[times[i][t]][times[(1-i)%p][y]]))
        cap.append((x,y))
    n=len(cap)
    layers=Counter(plus[y][neg[sq[x]]] for x,y in cap)
    u={(x,y): layers[plus[y][neg[sq[x]]]] for x,y in pts}
    assert sum(u.values())==q*n and sum(Fr(q,u[P]) for P in cap)==q*len(layers)
    # Use weights scaled by p^6 and masses scaled by p^2.
    W={}
    for eta,xi in product(etas,K):
        cnt=Counter((tr[times[eta][y]]+tr[times[xi][x]])%p for x,y in cap)
        for c in range(p):
            W[eta,xi,c]=max(n-p*cnt[c],0)**2
    K4=[inv[times[4%p][z]] for z in etas]
    plane_signatures=set()
    total=0
    testing=[]
    for B,C in product(K,repeat=2):
        predicted_mass=sum(layers[plus[plus[neg[sq[v]]][times[B][bar[v]]]][C]] for v in K)
        seen=set()
        m=0
        norm=Fr(0)
        for a in K:
            def yof(v):
                return plus[plus[times[B][bar[v]]][C]][plus[times[times[2][a]][v]][sq[a]]]
            plane=[(plus[v][a],yof(v)) for v in K]
            Y=dict(plane)
            plane_signatures.add((Y[0],Y[1],Y[p]))
            assert sum(u[P] for P in plane)==predicted_mass
            weights=[]
            for j,eta in enumerate(etas):
                xi=neg[plus[times[times[2][a]][eta]][bar[times[eta][B]]]]
                c=(tr[times[eta][Y[0]]])%p
                idx=(eta,xi,c)
                assert idx not in seen
                seen.add(idx)
                assert all((tr[times[eta][y]]+tr[times[xi][x]]-c)%p==0 for x,y in plane)
                val=(c+tr[times[sq[xi]][K4[j]]])*times[eta][bar[eta]]%p
                assert val==vals[C,sq[B]][j]
                weights.append(W[idx])
            R=sum(weights)
            pair=R**2-sum(t*t for t in weights)
            if R:
                assert Fr(pair**2,R)<=pair*R
                norm+=Fr(pair**2,R)
            m+=pair
        N=sum(W[idx] for idx in seen)
        # Verify the reverse test too, over every retained hyperplane.
        N1=sum(w for (eta,xi,c),w in W.items() if
               (c+tr[times[sq[xi]][inv[times[4%p][eta]]]])*times[eta][bar[eta]]%p
               ==vals[C,sq[B]][etas.index(eta)])
        assert N==N1 and m*m<=norm*N
        total+=m
        if N: testing.append((m,N,abs(predicted_mass-n)))
    assert len(plane_signatures)==p**6
    assert total==sum(W.values())**2-sum(sum(w for idx,w in W.items() if idx[0]==z)**2 for z in etas)
    lhs=sum(m*d for m,N,d in testing)**12
    rhs=(sum(d**4 for m,N,d in testing)**3*sum(Fr(m*m,N) for m,N,d in testing)**4
         *sum(N**4 for m,N,d in testing)*total**4)
    assert lhs<=rhs
    print(f'p={p} cap={n} layers={len(layers)} cubics={len(vals)} graph planes={len(plane_signatures)}')
    print('  four evaluations, plane masses, pencil bijection, grouped weights and Holder OK')


def powers():
    # Check the exponents in the last comparison symbolically.
    a,b,c,d=(Fr(1,4),Fr(1,3),Fr(1,12),Fr(1,3))
    assert a+b+c+d==1 and 2*b+d==1 and 4*c==b
    P=6*a+4*b+8*c+4*d-1
    D=2*a+4*b+4*c+2*d
    assert (P,D)==(Fr(23,6),Fr(17,6))
    assert (4-P)/(6-D)==Fr(1,19)
    assert (4-P)/(5-D)==Fr(1,13)
    print(f'comparison powers p^{P} delta^{D}, savings 1/19 and 1/13 OK')


if __name__=='__main__':
    for p in (3,5):
        verify(p)
    powers()
