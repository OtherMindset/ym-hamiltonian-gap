# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Locality of the quadratic form, both kinds of step.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools, scipy.sparse as sp, scipy.sparse.linalg as sla
# T-LL: linear localisation. e_c^Y (energy of a cell in the minimiser with coarse data A') for Y = boxes of radius r cells around c; difference to the largest box
def geom(N,L):
    links={}
    for z in itertools.product(range(N*L+1),repeat=3):
        for m in range(3):
            if z[m]<N*L: links[(z,m)]=len(links)
    ro=[];co=[];va=[];pl=[]
    for z in itertools.product(range(N*L+1),repeat=3):
        for m in range(3):
            for k in range(m+1,3):
                if z[m]<N*L and z[k]<N*L:
                    zm=list(z);zm[m]+=1;zk=list(z);zk[k]+=1
                    for key,s in(((z,m),1),((tuple(zm),k),1),((tuple(zk),m),-1),((z,k),-1)): ro.append(len(pl));co.append(links[key]);va.append(s)
                    pl.append((z,m,k))
    return links,pl,sp.csr_matrix((va,(ro,co)),shape=(len(pl),len(links)),dtype=float)
rng=np.random.default_rng(0); N=2; Rm=3
coarse={}   # one global random coarse field on coarse links of the big box, coordinates centred at cell 0
def Aval(q,m):
    if (q,m) not in coarse: coarse[(q,m)]=rng.choice([-1.,1.])
    return coarse[(q,m)]
def blk(r,noise,far):
    L=2*r+1; s0=2; NN=N if not noise else s0
    links,pl,d=geom(NN,L)
    c0=tuple([NN*r]*3)
    inC=np.array([all(c0[j]<=p[0][j]+(0 if j in p[1:] else 0) and p[0][j]+(1 if j in p[1:] else 0)<=c0[j]+NN for j in range(3)) for p in pl])
    if not noise:
        fr=[];fixed=np.zeros(len(links))
        for (z,m),i in links.items():
            ob=all(z[j]%N==0 for j in range(3) if j!=m)
            if ob and z[m]%N==N-1:
                q=tuple((z[j]//N)-r for j in range(3)); fixed[i]=Aval(q,m)*(1 if max(abs(x) for x in q)>=far else 0)
            elif not ob: 
                rr=[z[j]%N for j in range(3)]
                if not(all(rr[j]==0 for j in range(m)) and rr[m]<N-1): fr.append(i)
        dF=d[:,fr]; H=(dF.T@dF).tocsc(); b=-dF.T@(d@fixed); x=sla.spsolve(H,b); F=d@fixed+dF@x
        return (F[inC]**2).sum()
    A=np.zeros(len(links))
    for (z,m),i in links.items():
        q=tuple(z[j]-NN*r for j in range(3)); A[i]=Aval(q,m)*(1 if max(abs(x) for x in q)>=far*NN else 0)
    H=(sp.identity(len(links))/0.11+d.T@d).tocsc(); y=sla.spsolve(H,d.T@(d@A)); F=d@(A-y)
    return (F[inC]**2).sum()
for noise in(False,True):
    vals=[blk(r,noise,0) for r in(1,2,3,4)]
    print('noise' if noise else 'block','e_c for r=1..4:',[round(v,8) for v in vals],'| differences to r=4:',[f'{abs(v-vals[-1]):.2e}' for v in vals[:-1]],flush=True)
