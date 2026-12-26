# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Covariance difference of two spacings, non-constant even symbols.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
# T-G3: centred symbols, non-constant even positive M(k); n*remainder on transverse J, n = 2..16, theta generic to tiny
rng=np.random.default_rng(5)
def randM():
    B=rng.normal(size=(3,3)); return B@B.T/3+0.6*np.eye(3),[(lambda X:(X+X.T)/2*0.06)(rng.normal(size=(3,3))) for _ in range(3)]
def cr(ds):
    C=np.zeros((len(ds),3,3),complex); C[:,0,1]=-ds[:,2];C[:,0,2]=ds[:,1];C[:,1,0]=ds[:,2];C[:,1,2]=-ds[:,0];C[:,2,0]=-ds[:,1];C[:,2,1]=ds[:,0]; return C
def D(n,th,M0,C):
    rs=np.array(list(itertools.product(range(-(n//2),n-n//2),repeat=3)),float); ks=(th+2*np.pi*rs)/n
    M=M0[None]+sum((np.cos(ks[:,i])-1)[:,None,None]*C[i][None] for i in range(3))
    ds=2j*np.sin(ks/2); S=np.sin(th/2)[None]*(-1.)**rs/np.sin(ks/2); c=cr(ds)
    G=np.linalg.inv(np.swapaxes(c.conj(),1,2)@M@c+ds[:,:,None]*ds.conj()[:,None,:]); return np.einsum('ia,iab,ib->ab',S,G,S)/n**4
ph=2*np.pi*np.arange(4096)/4096
def smu(M0):
    s=[]
    for mu in range(3):
        om=np.zeros((len(ph),3)); o=[i for i in range(3) if i!=mu]; om[:,o[0]]=np.cos(ph);om[:,o[1]]=np.sin(ph); c=cr(1j*om)
        s.append(np.log(2)/(2*np.pi)*np.linalg.inv(np.swapaxes(c.conj(),1,2)@M0@c+om[:,:,None]*om[:,None,:])[:,mu,mu].real.mean())
    return np.diag(s)
def rem(n,th,M0,C,s):
    dc=np.sin(th/2); P=np.eye(3)-np.outer(dc,dc)/(dc@dc); return np.linalg.norm(P@(D(2*n,th,M0,C)-D(n,th,M0,C)-s)@P,2)
ths=[np.array(v,float)+1e-9 for v in((1,2,3),(np.pi,np.pi,np.pi),(3.1,1e-3,1e-3),(1e-4,2e-4,3e-4),(1e-3,0,0),(1e-5,3.0,1.0))]
for t in range(2):
    M0,C=randM(); s=smu(M0); print('symbol',t,'s=',np.diag(s).round(4))
    for n in(2,4,8,16): print(' n',n,'n*remainder:',[round(float(n*rem(n,th,M0,C,s)),4) for th in ths],flush=True)
