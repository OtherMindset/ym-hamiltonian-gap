# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Line covariances of two block sizes differ by a constant diagonal term.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
# D_m(theta): covariance (in units g'^2) of straight-line holonomies on the coarse lattice, transverse part irrelevant (gauge = Feynman with full h)
def hsym_batch(k,c):
    d=1-np.exp(1j*k); lam=np.abs(d)**2; mu=lam[:,1]+lam[:,2]; Om=np.sqrt(c*c*mu/2)
    small=Om<1e-6; Os=np.where(small,1,Om)
    fs=np.where(small,1-Om**2/6,Os/np.sinh(Os)); mg=np.where(small,c*c/2,(Os/np.sinh(Os))*(2*np.cosh(Os)-2)/np.where(mu>0,mu,1))
    n=len(k); h=np.zeros((n,3,3),complex)
    E=np.zeros((n,2,3),complex); E[:,0,0]=-d[:,1];E[:,0,1]=d[:,0];E[:,1,0]=-d[:,2];E[:,1,2]=d[:,0]
    nn=np.where(mu[:,None]>1e-14,d[:,1:]/np.sqrt(np.maximum(mu,1e-300))[:,None],0)
    PL=np.einsum('ni,nj->nij',nn,nn.conj()); I=np.eye(2)[None]
    W=PL+fs[:,None,None]*(I-PL)
    h+=np.einsum('nia,nij,njb->nab',E.conj(),W,E)
    F=np.zeros((n,3),complex);F[:,1]=-d[:,2];F[:,2]=d[:,1]
    h+=mg[:,None,None]*np.einsum('na,nb->nab',F.conj(),F)
    return h,d
def Dm(theta,m,c):
    K=np.array(list(itertools.product(range(m),repeat=3)));k=(theta+2*np.pi*K)/m
    h,d=hsym_batch(k,c)
    G=np.linalg.inv(h+np.einsum('na,nb->nab',d.conj() if False else d.conj(),d) if False else h+np.einsum('na,nb->nab',d,d.conj()))
    T=np.where(np.abs(d)>1e-12,(1-np.exp(1j*theta))/np.where(np.abs(d)>1e-12,d,1),m)
    return np.einsum('na,nab,nb->ab',T.conj(),G.conj(),T)/m**4, 1-np.exp(1j*theta), h,d
# sanity of gauge direction: h d = 0 ?
k=np.random.default_rng(0).uniform(-3,3,(3,3)); h,d=hsym_batch(k,0.7)
print('h d =',np.abs(np.einsum('nab,nb->na',h,d)).max(),' h dbar=',np.abs(np.einsum('nab,nb->na',h,d.conj())).max())
def proj(D,v):  # inverse form modulo gradients v
    Di=np.linalg.inv(D); s=v.conj()@Di@v; return Di-np.outer(Di@v,v.conj()@Di)/s
for c in (0.5,1.4142):
  for m in (4,8,16):
    out=[]
    for th in ([1.0,0.7,-0.4],[2.5,-1.3,3.0],[0.3,2.2,0.1]):
        th=np.array(th); D1,v,_,_=Dm(th,m,c); D2,v,_,_=Dm(th,2*m,c)
        out.append(np.diag(D2-D1).real)
        off=np.abs((D2-D1)-np.diag(np.diag(D2-D1))).max()
    out=np.array(out); 
    print('c',c,'m',m,'diag(D_2m - D_m) at three theta:',np.round(out,4).tolist(),'offdiag',round(off,4))
