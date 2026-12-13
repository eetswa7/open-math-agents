"""Check the mixed chord parametrization and intersection counts in small fields."""
from itertools import product


def verify(p):
    squares={i*i%p for i in range(1,p)}
    q=next(i for i in range(2,p) if i not in squares)
    K=list(product(range(p),repeat=2))
    def mul(x,y):
        return ((x[0]*y[0]+q*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def sub(x,y):
        return ((x[0]-y[0])%p,(x[1]-y[1])%p)
    def scale(t,x):
        return (t*x[0]%p,t*x[1]%p)
    def det(x,y):
        return (x[0]*y[1]-x[1]*y[0])%p
    def chi(x):
        return 1 if (x[0]**2-q*x[1]**2)%p in squares else -1
    def shift(U,x):
        return {sub(u,x) for u in U}
    zero=(0,0)
    roots={u:[] for u in K}
    for u in K:
        roots[mul(u,u)].append(u)
    for b in [(1,0),next(u for u in K if u!=zero and chi(u)<0)]:
        curves={}
        for c in K:
            if not det(c,b): continue
            U,V=[],[]
            for t in range(2,p):
                rhs=scale(pow(t*(1-t),-1,p),sub(c,scale(t,b)))
                for d in roots[rhs]:
                    u,v=scale(-t,d),scale(1-t,d)
                    assert sub(scale(1-t,mul(u,u)),scale(-t,sub(mul(v,v),scale(-1,b))))==c
                    U.append(u)
                    V.append(v)
            expected=p-2-chi(b)-chi(c)-chi(sub(c,b))
            assert len(U)==len(set(U))==len(set(V))==expected
            for A,g,h in [(U,c,b),(V,sub(c,b),scale(-1,b))]:
                pts=set()
                for u in K:
                    z=mul(u,u)
                    r,s=det(z,h),det(g,z)
                    if (s*(det(g,h)+r)+r*r)%p==0:
                        pts.add(u)
                assert pts==set(A)|{zero}
            curves[c]=set(U)
        # Translation invariance lets one center be zero.
        peak=0
        for c,U in curves.items():
            for x in K:
                shifted=shift(U,x)
                for e,V in curves.items():
                    if x!=zero or e!=c:
                        peak=max(peak,len(shifted&V))
        assert peak<=16
        print(f'p={p}, character={chi(b):+}, offsets={len(curves)}, max common first endpoints={peak} OK')


if __name__=='__main__':
    for p in (7,11,13):
        verify(p)
