"""Small-field tests for the moment identities in ConicFibres.md. Requires NumPy."""
from itertools import product
import numpy as np

def test(p, split):
    rng = np.random.default_rng(68+p)
    k = np.arange(p)
    V = np.array(list(product(k, repeat=2)))
    U = np.array(list(product(k, repeat=3)))
    chi = -np.ones(p,dtype=int)
    chi[k*k%p]=1
    chi[0]=0
    d = 1 if split else np.where(chi==-1)[0][0]
    D = V[(V[:,0]**2-d*V[:,1]**2)%p==1]
    M=len(D)
    assert M==p-chi[d]
    psi=np.exp(2j*np.pi*k/p)
    def eq(x,y):
        np.testing.assert_allclose(x,y,atol=1e-9,rtol=0)
    # Greedily choose a cap of complete conics with nonzero independent normalizations.
    X = []
    T = 0
    cache = {}
    for idx in rng.permutation(len(V)):
        z = np.append(V[idx],1)*rng.integers(1,p)%p
        allowed=True
        tcount=0
        for i,x in enumerate(X):
            for y in X[:i]:
                pair = np.array([x,y])
                sol = V[((V@pair-z)%p==0).all(axis=1)]
                if len(sol)==0: continue
                a,b=sol[0]
                assert a*b!=0
                if (a,b) not in cache:
                    xy=(a*D[:,None,:]+b*D[None,:,:])%p
                    norms=(xy[:,:,0]**2-d*xy[:,:,1]**2)%p
                    cache[a,b]=np.any(norms==1)
                if cache[a,b]:
                    allowed=False
                    break
                tcount+=6
            if not allowed: break
        if allowed:
            X.append(z)
            T+=tcount
        if len(X)>=2*p: break
    X=np.array(X)
    n=len(X)
    Q=U@X.T%p
    L=U@U.T%p
    vals=[]
    N=0
    scaled=[]
    for beta in V[1:]:
        K=np.bincount(D@beta%p,minlength=p)-M/p
        r=(beta[0]**2 - pow(int(d),-1,p)*beta[1]**2)%p
        if r==0:
            eq(K,1/p-(k==0))
        else:
            base=chi[(r-k*k)%p]
            K0=base-base.mean()
            eq(K,chi[d]*chi[-1]*K0)
            if not any(z[0]==r for z in scaled):
                # Fourier identity, weight normalization and exact fourth moment expression.
                h=k[1:]
                inv=np.array([pow(int(4*a),-1,p) for a in h])
                eq(np.fft.fft(K0)[1:]/p,chi[-1]*psi[(r*h+h[:,None]**2*inv)%p].sum(axis=1)/p)
                S=K0[Q].sum(axis=1)
                W=np.sum(S**2)
                eq(W,p**3*n*np.mean(K0**2))
                mu=S**2/W
                H=K0[L]@mu
                eq(np.sum(S**3),W*H[(X[:,0]*p+X[:,1])*p+X[:,2]].sum())
                scaled.append((r, p**1.5*np.mean(H**4)))
        S=K[Q].sum(axis=1)
        vals.append(np.mean(S**3)-n*np.mean(K**3))
        N+=1
    eq(np.mean(vals), -M**3*T/(p**3*(p+1)))
    print(f"p={p:2d}, split={split}, n={n:2d}, ordered triples={T:4d}, "
          f"mean centered cube correction={np.mean(vals):.6f}, "
          f"max scaled fourth moment={max(x[1] for x in scaled):.6f}")
    return T

if __name__=='__main__':
    pairs=[test(p,split) for p in [3,5,7,11,13] for split in [False,True]]
    assert max(pairs)>0
    print("All checks passed.")
