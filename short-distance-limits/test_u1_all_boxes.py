# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Corollary 1.1(iv) in the quadratic theory: unequal boxes, integer sides, real couplings.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

# quadratic Hamiltonian U(1), all boxes and real lambda: log Z_quad - bulk vs log Z_M(1;x)
import numpy as np
def e0():
    n=4000; k=(np.arange(n)+.5)*np.pi/n
    s=4*np.sin(k/2)**2; t=0.
    for v in s: t+=np.sqrt(v+s).sum()
    return t/n/n
def logZq(lam,L1,L2,T):
    a=4*np.sin(np.pi*np.arange(L1)/L1)**2; b=4*np.sin(np.pi*np.arange(L2)/L2)**2
    w=np.sqrt(2*lam)*np.sqrt(a[:,None]+b[None,:]).ravel()[1:]
    n=np.arange(-60,61)
    fl=np.log(np.exp(-T*n*n*L1/L2/2).sum())+np.log(np.exp(-T*n*n*L2/L1/2).sum())+np.log(np.exp(-lam*T*(2*np.pi*n)**2/(L1*L2)).sum())
    return fl-(w*T/2+np.log1p(-np.exp(-w*T))).sum()
def logZM(l1,l2,T):   # lambda_0=1
    u=np.sqrt(2.); n=np.arange(-60,61); m=np.arange(-300,301)
    r=((l1*m[:,None])**2+(l2*m[None,:])**2); r[300,300]=np.inf
    # tail of |n|^-3 sum by integral outside ellipse-free box: Richardson via R cut circle
    def ES(R): 
        q=r**-1.5; q=np.where(r<=R*R,q,0); return q.sum()+2*np.pi/(l1*l2)/R
    R0=min(l1,l2)*290; Es=-l1*l2/2/np.pi*np.mean([ES(R0*f) for f in np.linspace(.6,1,81)])
    k=np.sqrt((2*np.pi*m[:,None]/l1)**2+(2*np.pi*m[None,:]/l2)**2).ravel(); k=k[k>0]
    fl=np.log(np.exp(-T*n*n*l1/l2/2).sum())+np.log(np.exp(-T*n*n*l2/l1/2).sum())+np.log(np.exp(-T*(2*np.pi*n)**2/(l1*l2)).sum())
    return fl-u*T/2*Es-np.log1p(-np.exp(-u*T*k)).sum()
E0=[None]
# e0 with Richardson-free midpoint
E0=e0()
for (l1,l2,T) in [(1.,1.,1.),(.6,1.7,.8),(2.3,1.1,1.9)]:
    lim=logZM(l1,l2,T)
    for lam in [37.3,151.,613.,2477.]:
        L1,L2=round(l1*lam**.5),round(l2*lam**.5); x=(L1/lam**.5,L2/lam**.5)
        d=logZq(lam,L1,L2,T)+.5*np.sqrt(2*lam)*E0*L1*L2*T-logZM(x[0],x[1],T)
        print((l1,l2,T),lam,L1,L2,"diff",d,"diff*lambda",d*lam)
