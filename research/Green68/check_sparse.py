"""Checks for SparseParabolas.md. NumPy required. Finite tests, not a proof."""
from itertools import product, combinations
from collections import defaultdict
import numpy as np


def run(p, seed):
    rng = np.random.default_rng(seed)
    k = np.arange(p, dtype=np.int64)
    chi = -np.ones(p, dtype=np.int64)
    chi[k*k % p] = 1
    chi[0] = 0
    inv = np.array([0]+[pow(i, -1, p) for i in range(1,p)])
    psi = np.exp((2j*np.pi/p)*k)
    V = np.array(list(product(k,repeat=2)))
    L = np.array(list(product(k,repeat=3)))
    I = np.array(list(product(k,repeat=4)))
    def eq(a,b):
        np.testing.assert_allclose(a,b,rtol=1e-10,atol=1e-8)
    def idx(u):
        return (u%p) @ (p**np.arange(u.shape[-1]-1,-1,-1))
    def aff(l):
        return (l[...,:2] @ V.T+l[...,2,None])%p
    LA = aff(L)
    def shift(i):
        return np.column_stack((i[:,:2], (i[:,3]+i[:,2]**2)%p))
    lamb = shift(I)
    g = rng.integers(p, size=len(V)) if seed==68 else (V[:,0]**2+2*V[:,1]**2)%p

    # Construct a small cap with strongly nonuniform fibre sizes.
    T = np.zeros((p*p,p), dtype=bool)
    pts = []
    for z in rng.permutation(p**3):
        i,t = divmod(z,p)
        pt = np.r_[V[i], t, (g[i]+t*t)%p]
        if any(np.any(np.all((pt-y-(x-y)*k[2:,None])%p==0,axis=1))
               for x,y in combinations(pts,2)):
            continue
        pts.append(pt)
        T[i,t]=True
        if len(pts)>=2*p*p: break
    pts = np.array(pts)
    B = T.any(axis=1)
    n = int(B.sum())
    m = len(pts)
    dom = pts[:,:3]
    xyz = np.column_stack((dom[:,:2],2*dom[:,2],np.ones(m,dtype=int)))
    incidence = ((xyz @ I.T-pts[:,3,None])%p==0)
    cnt = incidence.sum(axis=0)
    S = cnt-m/p
    T3 = 0
    for i,j in combinations(range(m),2):
        q = (dom[i]+(dom[j]-dom[i])*k[2:,None])%p
        T3 += 2*int(T.ravel()[idx(q)].sum())
    eq(np.mean(S**2), m*(p-1)/p**2)
    eq(np.mean(S**3), (m*(p-1)*(p-2)-T3)/p**3)
    # Conditional covariance for the curved plane constraint in (3).
    for _ in range(60):
        i,j = rng.choice(len(V),size=2,replace=False)
        r = int(rng.choice(k[2:]))
        x0 = (V[j]-r*V[i])*inv[(1-r)%p]%p
        h0 = int(rng.choice(k))
        t,u = rng.choice(k,size=2)
        ii = (lamb[:,:2]@x0+lamb[:,2])%p==h0
        vals = LA[idx(lamb[ii])]
        beta = I[ii,2]
        a = ((g[i]+(t-beta)**2-vals[:,i])%p==0)
        b = ((g[j]+(u-beta)**2-vals[:,j])%p==0)
        d = r*(t-u)**2-(1-r)*(g[j]-h0-r*(g[i]-h0))
        eq(np.mean((a-1/p)*(b-1/p)), chi[d%p]/p**2)
    # Fourier identity for J and K_j, and the hyperplane pair count.
    M = min(len(I),p**2)
    chosen = np.argsort(S)[:M]
    sel = I[chosen]
    selL = lamb[chosen]
    J = np.zeros((len(V),p))
    sdata = LA[idx(selL)]-g
    for b, delta in zip(sel[:,2],sdata):
        J += p*((delta[:,None]-(k-b)**2)%p==0)-1
    J /= M
    eq((J*T).sum(),p*S[chosen].mean())
    K = np.array([np.bincount(k*k%p,weights=psi[-j*k%p].real,minlength=p)
                  -float(j==0) for j in k])
    eq(K[0],chi)
    for j in k:
        eq(np.fft.fft(J,axis=1)[:,j]/p,
           (K[j,sdata%p]*psi[-sel[:,2]*j%p,None]).mean(axis=0))
        q = k[1:]
        eq(np.fft.fft(K[j])[1:]/p,
           psi[k*k%p].sum()*chi[-q%p]/p*psi[(j*j*inv[4*q%p])%p])

    # The entire random pencil for each U,V. Explicit comparisons in (9).
    sc = chi[(g-LA)%p][:,B].sum(axis=1)
    eq(np.mean(sc**2),n*(p-1)/p)
    pstats = defaultdict(list)
    moments = np.zeros(5)
    for v, vals in zip(L,LA):
        F = ((LA-vals**2-g)%p==0)[:,B]
        dev = F.sum(axis=1)-n/p
        ll = (L[:,None,:]+2*k[None,:,None]*v)%p
        ll[:,:,2] = (ll[:,:,2]+k*k)%p
        Y = chi[-1]*sc[idx(ll)]/p
        eq(Y.sum(axis=1),dev)
        Z = np.cbrt((Y**3).sum(axis=1))
        assert np.all((dev-Z)**4/3 <= dev**4+3*Z**4-4*dev*Z**3+1e-7)
        offdiag = (Y**2).sum(axis=1)**2-(Y**4).sum(axis=1)
        assert np.all(np.maximum(0,abs(Z)-abs(Y).max(axis=1))**4 <=2*offdiag+1e-7)
        moments += [np.mean(dev**4),np.mean(np.sum(Y**4,axis=1)),
                    np.mean(dev*Z**3),np.mean(offdiag),np.mean(abs(dev-Z)**4)]
        if p<=7 and np.any(v[:2]):
            for u, lrow in zip(L,ll):
                middle = ((u[:2]-2*v[2]*v[:2])%p).tolist()+[(u[2]-v[2]**2)%p]
                vv=min(tuple(v[:2]),tuple(-v[:2]%p))
                pstats[tuple(middle)+vv].append(tuple(sorted(idx(lrow))))
    moments /= len(L)
    eq(moments[1],moments[2])
    eq(moments[1],np.mean(sc.astype(float)**4)/p**3)
    if p<=7:
        assert all(len(a)==2*p and len(set(a))==1 for a in pstats.values())

    # Distinct quadruples and their exact moment contribution in (8).
    tested=0
    for _ in range(125):
        X=rng.choice(len(V),size=4,replace=False)
        hom=np.column_stack([V[X],np.ones(4,dtype=int)])
        d=np.array([(-1)**s*int(round(np.linalg.det(np.delete(hom,s,axis=0))))
                    for s in range(4)])%p
        if min(d)==0: continue
        tested+=1
        eq(d@hom%p,0)
        M0=(V[X].T@(d[:,None]*V[X]))%p
        eq(chi[-int(round(np.linalg.det(M0)))%p],chi[d.prod()%p])
        delta=d@g[X]%p
        lhs=(((V@M0*V).sum(axis=1)+delta)%p==0).mean()-1/p
        rhs=chi[(g[X]-LA[:,X])%p].prod(axis=1).mean()
        eq(lhs,rhs)
    assert tested>0

    # Transform each actual pencil and check the null-cone criterion.
    newsum=0
    for i in sel:
        for j in sel:
            if i[2]==j[2]:
                x1=(g[:,None]+k*k-aff(i[[0,1,3]])[:,None]-2*i[2]*k)%p==0
                x2=(g[:,None]+k*k-aff(j[[0,1,3]])[:,None]-2*j[2]*k)%p==0
                newsum+=(x1&x2&B[:,None]).sum()
                continue
            v=(i[[0,1,3]]-j[[0,1,3]])*inv[2*(i[2]-j[2])%p]%p
            u=(i[[0,1,3]]-2*i[2]*v)%p
            newsum+=np.sum(((aff(u)-aff(v)**2-g)%p==0)&B)
            if np.any(v[:2]) and p>3:
                b0=next(q for q in k if q!=i[2] and q!=j[2])
                for c0 in [(u[2]+2*b0*v[2]+b0*b0)%p,rng.integers(p)]:
                    a=(i[2]-b0)%p
                    b=(j[2]-b0)%p
                    X=inv[a]*np.array([1,i[2],i[3]-c0])%p
                    Y=inv[b]*np.array([1,j[2],j[3]-c0])%p
                    x,y,z=X-Y
                    assert ((x*z+y*y)%p==0) == ((u[2]+2*b0*v[2]+b0*b0-c0)%p==0)
    eq(np.mean((J+1)**2*B[:,None]),newsum/(p*M**2))
    print(f"p={p:2} seed={seed}: {m} cap points over {n} base points, "
          f"{T3} ordered projected triples, {p**6} pencils, "
          f"fourth={moments[0]:.5f}, diagonal={moments[1]:.5f}, "
          f"residual fourth={moments[4]:.5f}",flush=True)


if __name__=="__main__":
    for seed in [18,68]:
        for p in [3,5,7,11]:
            run(p,seed)
    print("All checks passed.")
