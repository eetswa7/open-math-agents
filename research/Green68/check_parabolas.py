"""Direct small-field checks for ParabolaFibres.md. Requires NumPy."""
from itertools import product
import numpy as np

def test(p):
    k = np.arange(p)
    chi = -np.ones(p,dtype=np.int64)
    chi[k*k%p] = 1
    chi[0] = 0
    nonsquare = np.where(chi<0)[0][0]
    V = np.array(list(product(k,repeat=2)))
    X,Y = V.T
    m = p**2
    params = np.array(list(product(k,repeat=3)))
    L = (V @ params[:,:2].T + params[:,2])%p
    z = np.r_[1,k]
    line = np.vstack([np.column_stack([np.ones(p,dtype=int),k]),[0,1]])
    vert = (line@params[:,:2].T)%p
    # Exercise full anisotropic quadratic, irregular subcap, degenerate base and a random cap.
    rng = np.random.default_rng(68)
    q = (X*X-nonsquare*Y*Y)%p
    def greedy():
        g = np.full(m,-1)
        def ix(u):
            return p*(u[0]%p) + u[1]%p
        for i in rng.permutation(m):
            bad = set()
            for j in np.where(g>=0)[0]:
                for t in k[2:]:
                    w = ix((1-t)*V[i]+t*V[j])
                    if g[w]>=0:
                        bad.add((g[w]-t*g[j])*pow(int(1-t),-1,p)%p)
            candidates = [r for r in k if r not in bad]
            if candidates:
                g[i] = rng.choice(candidates)
        return g
    configs = [q, np.where(rng.random(m)<0.42,q,-1), np.where(X==0,q,-1), greedy()]
    for g in configs:
        B = np.where(g>=0)[0]; n = len(B)
        S = chi[(g[B,None]-L[B])%p].sum(axis=0)
        W = (S**2).sum()
        assert W == p*p*(p-1)*n
        # All ordered triples of distinct points with collinear projections.
        T,sign = 0,0
        i,j = np.meshgrid(B,B)
        for t in k[2:]:
            u = ((1-t)*V[i]+t*V[j])%p
            w = p*u[:,:,0]+u[:,:,1]
            mask = (g[w]>=0)&(i!=j)
            delta = ((1-t)*g[i]+t*g[j]-g[w])[mask]%p
            assert np.all(delta!=0)
            T += len(delta)
            sign += np.sum(chi[t*(1-t)*delta%p])
        assert np.sum(S**3)==p*p*sign
        maxmass = max(max(np.bincount(v,weights=S*S,minlength=p)) for v in np.vstack((L,vert)))
        assert maxmass<=4*p*p*n
        if n>=4*p: assert T>=n**3/(4*p)
        H = np.array([chi[(s-L)%p]@((S**2)/float(W)) for s in k])
        np.testing.assert_allclose(H[g[B],B].sum()*W,p*p*sign,atol=1e-6)
        assert (H**4).mean() <= (1/p**2+16/(p*(p-1))+6*(4/(p-1))**2+(4/(p-1))**3)
        print(f"p={p:2d}, n={n:3d}, ordered triples={T:6d}, signed sum={sign:5d}, "
              f"max plane mass={maxmass/W:.5f}, scaled fourth moment={p**2*(H**4).mean():.5f}")
    for c in k:
        v1,v2,v3 = params.T
        val = np.sum(chi[v1]*chi[v2]*chi[v3]*chi[(v1+v2+v3+c)%p])
        assert abs(val)==p*abs(p*(c==0)-1)
    # Check the root condition for each parameter and quadratic coefficient.
    for t in k[2:]:
        for d in k[1:]:
            r = k[None,:]
            yes = np.any((k[:,None]+d*t*(1-t)*r*r)%p==0,axis=1)
            assert np.all(yes == (chi[t*(1-t)*k%p] != -chi[-d%p]))

if __name__ == "__main__":
    for p in [3,5,7,11,13,17]:
        test(p)
    print("All checks passed.")
