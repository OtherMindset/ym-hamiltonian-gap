# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Comb tree: loop areas and least eigenvalue.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
import scipy.sparse as sp
from scipy.optimize import linprog
# T-D1: comb tree on half-open blocks; explicit filling areas; least eigenvalue of H = dF^T dF; LP: max x_e subject to |dA|<=1
def test(N,cells):
    L=[N*c for c in cells]; links={}
    for z in itertools.product(*[range(l+1) for l in L]):
        for m in range(3):
            if z[m]<L[m]: links[(z,m)]=len(links)
    ro=[];co=[];va=[];np_=0
    for z in itertools.product(*[range(l+1) for l in L]):
        for m in range(3):
            for k in range(m+1,3):
                if z[m]<L[m] and z[k]<L[k]:
                    zm=list(z);zm[m]+=1;zk=list(z);zk[k]+=1
                    for key,s in(((z,m),1),((tuple(zm),k),1),((tuple(zk),m),-1),((z,k),-1)): ro.append(np_);co.append(links[key]);va.append(s)
                    np_+=1
    d=sp.csr_matrix((va,(ro,co)),shape=(np_,len(links)),dtype=float); free=[]; amax=0
    for (z,m),i in links.items():
        r=[c%N for c in z]
        if all(r[j]==0 for j in range(3) if j!=m): continue
        if all(r[j]==0 for j in range(m)) and r[m]<N-1: continue
        free.append(((z,m),i))
        area=[N*(r[1]+r[2]), r[0]+N*r[2], r[0]+r[1]][m]; amax=max(amax,area)
    idx=[i for _,i in free]; dF=d[:,idx]; ev=np.linalg.eigvalsh((dF.T@dF).toarray())[0]; lp=None
    if N<=5:
        A=sp.vstack([dF,-dF]); lp=0
        cand=sorted(range(len(free)),key=lambda j:-(free[j][0][1]==0)*sum(free[j][0][0]))[:4]
        for e in cand:
            cst=np.zeros(len(idx)); cst[e]=-1
            lp=max(lp,-linprog(cst,A_ub=A,b_ub=np.ones(A.shape[0]),bounds=[(None,None)]*len(idx),method='highs').fun)
    return dict(N=N,cells=cells,free=len(free),min_eig=round(float(ev),6),lower=round(1/(9*N**5),7),maxarea=amax,bound=3*N*N,LP=lp)
for N,c in((2,(1,1,1)),(3,(1,1,1)),(4,(1,1,1)),(5,(1,1,1)),(6,(1,1,1)),(2,(2,2,1)),(3,(2,2,1)),(8,(1,1,1))): print(test(N,c),flush=True)
