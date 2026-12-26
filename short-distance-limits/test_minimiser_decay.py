# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Decay of the minimiser per layer of cells.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, time
# K3: decay of influence in a block with zero line sums along all coarse edges (Lemma E), prescribed tangential data on the outer faces
def run(N,cells,seed=0):
    n=N*cells; S=n+1                       # sites 0..n in each direction
    idx=-np.ones((3,S,S,S),int); c=0
    for mu in range(3):
        rng=[range(S)]*3; rng[mu]=range(n)
        for x in range(S if mu else n):
            for y in range(S if mu!=1 else n):
                for z in range(S if mu!=2 else n):
                    idx[mu,x,y,z]=c; c+=1
    nl=c
    # plaquettes
    I=[];J=[];V=[];pc=[];p=0
    e=np.eye(3,dtype=int)
    for mu in range(3):
        for nu in range(mu+1,3):
            for x in range(S):
                for y in range(S):
                    for z in range(S):
                        s=np.array([x,y,z])
                        if s[mu]>=n or s[nu]>=n: continue
                        a=idx[(mu,*s)]; b=idx[(nu,*(s+e[mu]))]; c1=idx[(mu,*(s+e[nu]))]; d=idx[(nu,*s)]
                        for j,v in((a,1),(b,1),(c1,-1),(d,-1)): I.append(p);J.append(j);V.append(v)
                        pc.append(s+0.5*(e[mu]+e[nu])); p+=1
    C=sp.csr_matrix((V,(I,J)),shape=(p,nl)); pc=np.array(pc)
    # boundary links: tangential links on outer faces
    fixed=np.zeros(nl,bool)
    for mu in range(3):
        for nu in range(3):
            if nu==mu: continue
            for side in (0,n):
                sl=[slice(None)]*3; sl[nu]=side
                q=idx[(mu,*sl)]; fixed[q[q>=0]]=True
    A0=np.zeros(nl); r=np.random.default_rng(seed)
    # data: random smooth+rough tangential field on the coarse face (cell cc,cc) of the face x=0, links strictly inside that coarse face
    cc=cells//2
    for mu in (1,2):
        for y in range(cc*N,(cc+1)*N+1):
            for z in range(cc*N,(cc+1)*N+1):
                yy=[0,y,z]
                if yy[mu]>=(cc+1)*N: continue
                o=3-mu
                if yy[o] in (cc*N,(cc+1)*N): continue
                A0[idx[(mu,*yy)]]=1.0+0.5*r.normal()
    # coarse edges line sums = 0 (interior edges not on the outer boundary)
    rows=[];cols=[];ne=0
    for mu in range(3):
        o=[k for k in range(3) if k!=mu]
        for i in range(cells):
            for u in range(1,cells):
                for w in range(1,cells):
                    for t in range(N):
                        s=[0,0,0]; s[mu]=i*N+t; s[o[0]]=u*N; s[o[1]]=w*N
                        rows.append(ne); cols.append(idx[(mu,*s)])
                    ne+=1
    L=sp.csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(ne,nl))
    free=~fixed; Cf=C[:,free]; Lf=L[:,free]; b=C[:,fixed]@A0[fixed]
    H=(Cf.T@Cf).tocsc(); m=H.shape[0]
    # penalty for line sums + tiny regularisation of the gauge directions, solved by CG
    pen=1e3
    M=H+pen*(Lf.T@Lf)+1e-7*sp.identity(m)
    t=time.time(); x=np.zeros(m); rhs=-(Cf.T@b)
    dinv=sp.diags(1/M.diagonal())
    x,info=sla.cg(M,rhs,rtol=1e-10,maxiter=60000,M=dinv)
    F=C[:,free]@x+b
    d=np.floor(pc[:,0]/N-1e-9).astype(int); d=np.clip(d,0,cells-1)
    En=[float((F[d==k]**2).sum()) for k in range(cells)]
    return En,info,time.time()-t,float(np.abs(Lf@x).max())
for N,cells in ((2,5),(3,5),(4,5),(6,4)):
    En,info,t,ls=run(N,cells)
    print('N',N,'energy per layer of cells',['%.2e'%v for v in En],'ratios',[round(En[i]/En[i+1],1) for i in range(len(En)-1)],'cg',info,'%.0fs'%t,'max line sum %.1e'%ls,flush=True)
