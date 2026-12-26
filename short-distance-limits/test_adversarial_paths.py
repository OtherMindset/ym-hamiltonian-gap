# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Adversarial paths for the plaquette inequality, U(1) and SU(2).
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np
from scipy.optimize import minimize
# T-E2: sup (v+v'-4 int v)/sum T (claimed <= 6) and the false line of version 3, sup (v(U)-2v(x(1)))/sum T (claimed 4)
def expm(a):
    r=np.linalg.norm(a,axis=-1,keepdims=True); return np.concatenate([np.cos(r/2),np.sinc(r/2/np.pi)*a/2],-1)
def mul(p,q):
    a,b=p[...,:1],p[...,1:]; c,d=q[...,:1],q[...,1:]
    return np.concatenate([a*c-(b*d).sum(-1,keepdims=True),a*d+c*b+np.cross(b,d)],-1)
inv=lambda p: p*np.array([1,-1,-1,-1.]); n=8
def su2(par):
    A=par[:12].reshape(4,3); xi=par[12:].reshape(4,n,3); X=np.zeros((4,n+1,4)); X[:,0]=expm(A)
    for i in range(n): X[:,i+1]=mul(X[:,i],expm(xi[:,i]/n))
    P=mul(mul(X[0],X[1]),mul(inv(X[2]),inv(X[3]))); v=2-2*P[:,0]; return v[0]+v[-1],v,(xi**2).sum(-1).mean(1).sum()
def u1(par):
    A=par[:4]; xi=par[4:].reshape(4,n); x=np.concatenate([A[:,None],A[:,None]+np.cumsum(xi,1)/n],1)
    v=2-2*np.cos(x[0]+x[1]-x[2]-x[3]); return v[0]+v[-1],v,(xi**2).mean(1).sum()
sim=np.ones(n+1);sim[1:-1:2]=4;sim[2:-1:2]=2;sim/=3*n
rng=np.random.default_rng(3)
for name,f,d,K in(('U1',u1,4+4*n,12),('SU2',su2,12+12*n,4)):
    def A(p): s,v,T=f(p); return -(s-4*(sim@v))/(T+1e-9)
    def B(p): s,v,T=f(p); return -(v[0]-2*v[-1])/(T+1e-9)
    for lab,g in(('new',A),('old',B)):
        best=min(minimize(g,rng.normal(size=d)*10**rng.uniform(-1.2,.2),method='L-BFGS-B',options=dict(maxiter=200)).fun for _ in range(K))
        print(name,lab,'sup =',round(-best,4),flush=True)
