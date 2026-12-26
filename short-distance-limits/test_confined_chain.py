# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Coupling of a confined chain and other one-dimensional tests.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, math
b=lambda n: math.log(math.comb(4*n,n))-math.log(3*n+1)
print('E1 sup_n n*binom(4n,n)/(3n+1)/(4e)^n =',max(math.exp(math.log(n)+b(n)-n*math.log(4*math.e)) for n in range(1,400)))
B=6.;S=50.; x=np.linspace(-12,12,240001); ga=np.exp(-x*x/2); mu=np.exp(-x*x/2-S*np.clip(abs(x)-B,0,None)**2); ga/=ga.sum();mu/=mu.sum()
a=abs(x)<=B; b2=abs(x)<=2*B
print('S(c) max|mu/ga-1| on |x|<=B:',abs(mu/ga-1)[a].max(),' on |x|<=2B:',abs(mu/ga-1)[b2].max(),' tails',ga[~a].sum(),mu[~a].sum())
for N in(8,16,32,64):
    X=np.arange(N+1); prof=N**3*np.minimum(X,N-X).astype(float)
    act=0.5*(N*(np.diff(prof)**2).sum()+N*(prof**2).sum())
    act2=0.5*3*(N+1)**3*(4*3*N**5+4*N**2.5)**2
    print('L(i) N',N,'log_N action (example)',round(math.log(act,N),3),' log_N worst case',round(math.log(act2,N),3),' ratio action/(N^10/2)',round(act/(N**10/2),4))
rng=np.random.default_rng(1); z=rng.normal(size=(400000,2,3)); h=rng.normal(size=(2,3)); h/=np.linalg.norm(h)
o=(z[:,0]**2).sum(1)-3; e=[]
for t in(.4,.2):
    G=np.einsum('ijk,jk->i',z,h)*t; e.append(np.mean(o*(np.exp(G-t*t/2)-1))/t**2)
print('K3 exact |h1|^2 =',round((h[0]**2).sum(),4),'MC',np.round(e,3))
o=z[:,0,0]; G=np.einsum('ijk,jk->i',z,h)*.2; print('K3 non-invariant o: shift/t (linear term survives)',round(np.mean(o*(np.exp(G-.02)-1))/.2,3),'h=',round(h[0,0],3))
# T-E5/T1 infinite N_t: P(some bad) with fixed cell probability p
print('E5: 1-(1-p)^#: p=1e-6,#=1e4,1e6,1e8:',[round(1-(1-1e-6)**k,4) for k in(10**4,10**6,10**8)])
# D4 toy: coupling of two confined convex laws: contraction of the difference (synchronous), 1-d chain
n=60; H=2.2*np.eye(n)-np.eye(n,k=1)-np.eye(n,k=-1); l=np.zeros(n); l[0]=5; X=np.zeros(n);Y=np.zeros(n); dt=.02
for s in range(6000):
    dB=rng.normal(size=n)*np.sqrt(2*dt); v=lambda q: 100*np.sign(q)*np.clip(abs(q)-1.5,0,None)*(abs(q)>1.5)*0.2
    X=X+dt*(-H@X-v(X))+dB; Y=Y+dt*(-H@Y-v(Y)+l)+dB
print('D4(iv) toy |x-y| at distance 0,10,20,30:',[f'{abs(X-Y)[i]:.1e}' for i in(0,10,20,30)])
