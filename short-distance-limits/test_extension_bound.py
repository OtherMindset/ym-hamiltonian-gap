# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Test of Lemma 6.3.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np
def kap(y):
    t=np.clip(y-1,0,1); return 1-(10*t**3-15*t**4+6*t**5)
def ext(rho,N,mode):
    R=int(N/(16 if mode=='new' else 8))+3; s=np.arange(N+1); r=np.arange(-1,R+1)
    r1,r2=np.meshgrid(np.abs(r),np.abs(r),indexing='ij'); out=np.zeros((N+1,len(r),len(r)))
    if mode=='new': sg=np.sqrt(1+r1**2+r2**2); D=s*(N-s)/N
    else: sg=np.maximum(r1,r2)+1.0; D=np.minimum(s,N-s).astype(float)
    for v in np.unique(sg):
        with np.errstate(divide='ignore',invalid='ignore'):
            y=np.where(D>0,8*(v-1)/np.where(D>0,D,1),np.inf)
        S=np.where((y<2)&(s>0)&(s<N))[0]
        if len(S)==0: continue
        T=int(np.ceil(v))-1; t=np.arange(-T,T+1)
        w=(1-(t/v)**2)**2 if mode=='new' else (v-np.abs(t)); w=w/w.sum()
        idx=S[:,None]+t[None]; assert idx.min()>=0 and idx.max()<=N
        vals=kap(y[S])*(rho[idx]@w)
        a,b=np.where(sg==v)
        out[S[:,None],a[None],b[None]]=vals[:,None]
    return out
def ratios(rho,N,mode):
    E=ext(rho,N,mode); s=(np.diff(rho)**2).sum(); f=0;g=0
    for ax in range(3): f+=(np.diff(E,axis=ax)**2).sum(); g+=(np.diff(E,2,axis=ax)**2).sum()
    for a,b in((0,1),(0,2),(1,2)): g+=(np.diff(np.diff(E,axis=a),axis=b)**2).sum()
    return f/(N*N*s), g/s, g/(np.log(2*N)*s)
rng=np.random.default_rng(0)
for N in (64,128,256,512,1024):
    s=np.arange(N+1)
    prof={'plateau':np.minimum(1,np.minimum(s,N-s)/(N/4)),'tent':np.minimum(s,N-s)/(N/2),'sqrt':np.sqrt(np.minimum(s,N-s)),'sin':np.sin(np.pi*s/N)}
    b=np.cumsum(rng.normal(size=N+1)); b=b-b[0]-(b[-1]-b[0])*s/N; prof['bridge']=b
    for mode in('old','new'): print(N,mode,{k:tuple(round(float(x),3) for x in ratios(p,N,mode)) for k,p in prof.items()},flush=True)
