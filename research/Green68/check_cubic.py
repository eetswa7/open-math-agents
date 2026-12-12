"""Numerical/exhaustive checks of identities in CubicGraphs.md. Requires NumPy."""
from itertools import product
import numpy as np

def test(p, d, seed):
    rng = np.random.default_rng(seed)
    V = np.array(list(product(range(p),repeat=d)), dtype=np.int64)
    k = np.arange(p)
    n = len(V)
    def code(x):
        return (x % p) @ (p**np.arange(d-1, -1, -1))
    def eq(x,y):
        np.testing.assert_allclose(x,y,rtol=0,atol=2e-11)
    def le(x,y):
        assert np.all(x <= y + 2e-11), (x,y)
    psi = np.exp((2j*np.pi/p)*k)
    f = rng.random(n) < 0.6
    phase = psi[V@V.T % p]
    F = phase.conj() @ f / n
    delta = f.mean()
    D = (f[code(V[:,None]+V[None,:])]*f) @ phase.conj()/n
    eq(np.sum(abs(D)**2,axis=1), D[:,0])
    L = phase.conj()@(F.conj()**2 * F)
    eq((f*L).mean(), sum(abs(F)**4))
    values = []
    for r in range(2,p-1):
        Kr = (f[None,:]*f[code((1-r)*V[:,None]+r*V[None,:])]*
              f[code(-r*V[:,None]+(1+r)*V[None,:])]).mean(axis=1)
        Kfr = np.sum((F[code(V[:,None]-V[None,:])]*
                      F[code(V[:,None]+r*V[None,:])]).conj()*
                      F[code(V[:,None]+(r-1)*V[None,:])],axis=1)
        eq(phase @ Kr / n, Kfr)
        z = (D*D[code(r*V)[:,None],code(-r*V)[None,:]]).conj() * \
             D[code((1+r)*V)[:,None],code((1-r)*V)[None,:]]
        eq((abs(Kr)**2).mean(), z.sum()/n)
        values.append([z[:,0].mean().real, np.abs(z[:,1:]).sum()/n])
    term0, term1 = np.mean(values,axis=0)
    le(term0, sum(abs(F)**6)+delta**3/(p-3))
    masses = D[code(k[1:,None,None]*V[None,:,:]),0].real.mean(axis=0)
    le(term1, np.mean(masses**1.5)*np.sqrt(p-1)/(p-3))
    le((masses**2).mean(), (p/(p-1))**2*(delta**4+2*delta**3/p+delta**2/p))

    # Use an arbitrary homogeneous cubic and quadratic, with ordered monomials.
    C = rng.integers(0,p,(d,d,d))
    Q = rng.integers(0,p,(d,d))
    P3 = np.einsum('ijk,xi,xj,xk->x',C,V,V,V)%p
    P2 = np.einsum('ij,xi,xj->x',Q,V,V)%p
    grad = np.einsum('ijk,xj,xk->xi',C+C.transpose(1,0,2)+C.transpose(2,0,1),V,V)%p
    P = (P3+P2)%p
    eq((V*grad).sum(axis=1)%p, 3*P3%p)
    err = col = fourth = mixed = missed = diag = 0.
    for j,v in enumerate(V):
        arg = code(V[:,None]+k[None,:,None]*v)
        fv = f[arg]
        R = np.fft.fft(fv,axis=1)/p
        h = V@v%p
        I = h[:,None]==k
        eq(R,(phase*F) @ I)
        ii = np.argmax(abs(F)[:,None]*I,axis=0)
        Z = (phase[:,ii]*F[ii])*I.any(axis=0)
        W = R-Z
        fourth += np.sum(abs(R)**4)/n**2
        mixed += np.sum(abs(Z*W)**2)/n**2
        missed += (sum(abs(F)**4)-sum(abs(Z[0])**4))/n
        le((abs(Z)**4+abs(W)**4/3).sum(), (abs(R)**4).sum())
        err += abs(R**3 - ((phase*F)**3) @ I).sum()/n**2
        if P3[j]==0:
            continue
        tau = -(V@grad[j]+P2[j])*pow(int(P3[j]),-1,p)%p
        cubic_spectrum = (R**3 * psi[tau[:,None]*k % p]).sum(axis=1)
        t = np.zeros(n)
        pv = P[arg]
        for a,b in product(k,k):
            c = (tau-a-b)%p
            t += fv[:,a]*fv[:,b]*fv[np.arange(n),c]
            diff = (pv[:,b]-pv[:,a])[:,None]*(k-a) - (b-a)*(pv-pv[:,a,None])
            mask = (a!=b)&(k!=a)&(k!=b)
            eq((diff[:,mask]%p==0), k[mask][None,:]==c[:,None])
        eq(cubic_spectrum,t/p**2)
        col += cubic_spectrum.mean().real/n
        corr = ((3*P3[j]*V - h[:,None]*grad[j])%p==0).all(axis=1)
        phase_correct = psi[-h*P2[j]*pow(int(P3[j]),-1,p)%p]
        eq(((phase**3)*psi[tau[:,None]*h % p]).mean(axis=0), corr*phase_correct)
        diag += np.sum((F**3)*corr*phase_correct)/n
    le(missed, mixed)
    le(mixed, delta**2/p)
    le(abs(col-diag), err)
    print(f"p={p:2d}  d={d}  seed={seed}  density={delta:.3f}  "
          f"fourth={fourth:.5f}  global={sum(abs(F)**4):.5f}  "
          f"collinear (incl. repeats)={col:.5f}  diagonal={diag.real:.5f}")

if __name__ == '__main__':
    for seed in [30, 68]:
        for d,ps in enumerate([[5,7,11,13,17,19], [5,7,11], [5,7]],start=1):
            for p in ps:
                test(p,d,seed)
    print("All checks passed.")
