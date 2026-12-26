# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Time decimation combined with noise.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _u1_c():
    # extremal tests for the combined step "time decimation by rho + noise" (Lemma N0rho): (M2),(M3),(M4),(M6),(M8), decay (M5)/(M7)
    import numpy as np, itertools
    rng=np.random.default_rng(0)
    def build(Lx,Ly,Lq,rho):
        Lt=Lq*rho; idx=lambda x,y,t,m:(((x%Lx)*Ly+(y%Ly))*Lt+(t%Lt))*3+m; NL=Lx*Ly*Lt*3
        e=np.eye(3,dtype=int)
        plaq=[]
        for x in range(Lx):
            for y in range(Ly):
                for t in range(Lt):
                    for a,b in((0,1),(0,2),(1,2)):
                        z=np.array([x,y,t]); plaq.append((idx(*z,a),idx(*(z+e[a]),b),idx(*(z+e[b]),a),idx(*z,b),(x,y,t,a,b)))
        d=np.zeros((len(plaq),NL))
        for i,(p,q,r,s,_) in enumerate(plaq): d[i,p]+=1; d[i,q]+=1; d[i,r]-=1; d[i,s]-=1
        # coordinates y: all links except tree (temporal links with t mod rho < rho-1); X=-y, X=0 on the tree
        free=[idx(x,y,t,m) for x in range(Lx) for y in range(Ly) for t in range(Lt) for m in range(3) if not(m==2 and t%rho<rho-1)]
        coarse=[(x,y,q,m) for x in range(Lx) for y in range(Ly) for q in range(Lq) for m in range(3)]
        dec=np.zeros((len(coarse),NL))
        for i,(x,y,q,m) in enumerate(coarse):
            if m<2: dec[i,idx(x,y,q*rho,m)]=1
            else:
                for r in range(rho): dec[i,idx(x,y,q*rho+r,2)]=1
        return idx,NL,plaq,d,np.array(free),coarse,dec
    for rho in (2,4,8):
        idx,NL,plaq,d,free,coarse,dec=build(3,3,3 if rho<8 else 2,rho)
        E=np.zeros((NL,len(free))); E[free,np.arange(len(free))]=-1   # X=-y
        F=np.vstack([d@E,-dec@E])            # curvatures, y_b
        H=F.T@F; ev=np.linalg.eigvalsh(H)[0]
        nz=(np.abs(d@E)>0).sum(1).max()
        # (M2) max|y_e| given |F|<=1 : explicit bound rho ; LP
        from scipy.optimize import linprog
        best=0
        for j in range(0,len(free),max(1,len(free)//25)):
            c=np.zeros(len(free)); c[j]=-1
            r=linprog(c,A_ub=np.vstack([F,-F]),b_ub=np.ones(2*F.shape[0]),bounds=[(None,None)]*len(free),method='highs'); best=max(best,-r.fun)
        # (M6): |d'A'|^2 <= C min Q
        print(f"rho={rho}: least eig of H={ev:.4f} (bound 1/(4 rho^2)={1/(4*rho**2):.4f}), max |y_e| for |F|<=1: {best:.3f} (bound rho={rho}), max # of y in a curvature={nz}, rank of dec on free coords={np.linalg.matrix_rank(dec)} of {len(coarse)}")
        # (M8): cube Q_x side R=2 at a random corner; axial tree 3,2,1
        R=2; x0=np.array([0,0,1]); links=[];tree=set()
        for z in itertools.product(range(R+1),repeat=3):
            for m in range(3):
                zz=np.array(z); 
                if z[m]<R:
                    links.append((z,m))
                    if (m==2 and z[0]==0 and z[1]==0) or (m==1 and z[0]==0) or m==0: pass
        # tree: path 3 first, then 2, then 1 from corner => links: dir3 at (0,0,*), dir2 at (0,*,*), dir1 all
        istree=lambda z,m:(m==2 and z[0]==0 and z[1]==0) or (m==1 and z[0]==0) or m==0
        off=[(z,m) for z,m in links if not istree(z,m)]
        Lx=3
        def rad(X): # gauge transform X to axial gauge on Q
            phi={}
            for z in itertools.product(range(R+1),repeat=3):
                s=0; p=[0,0,0]
                for m in (2,1,0):
                    for _ in range(z[m]): s+=X[idx(*(x0+np.array(p)),m)]; p[m]+=1
                phi[z]=s
            out=[]
            for z,m in off:
                z2=list(z); z2[m]+=1; out.append(X[idx(*(x0+np.array(z)),m)]-(phi[tuple(z2)]-phi[z]))
            return np.array(out)
        h=rng.normal(size=len(off)); Xh=np.zeros(NL)
        for (z,m),v in zip(off,h): Xh[idx(*(x0+np.array(z)),m)]+=v
        # to tree gauge: phi(x, rho q + r) = -sum_{r'<r} X_3 ; then y=-X
        Lt=(3 if rho<8 else 2)*rho; X=Xh.copy()
        phi=np.zeros((3,3,Lt))
        for a in range(3):
            for b in range(3):
                for t in range(Lt):
                    if t%rho: phi[a,b,t]=phi[a,b,t-1]-Xh[idx(a,b,t-1,2)]
        for a in range(3):
            for b in range(3):
                for t in range(Lt):
                    X[idx(a,b,t,0)]+=phi[(a+1)%3,b,t]-phi[a,b,t]; X[idx(a,b,t,1)]+=phi[a,(b+1)%3,t]-phi[a,b,t]; X[idx(a,b,t,2)]+=phi[a,b,(t+1)%Lt]-phi[a,b,t]
        y=-X[free]; Xb=E@y
        print("   (M8) pi(iota(h))=h:",np.allclose(rad(Xb),h)," |y|_max/|h|_max=",round(np.abs(y).max()/np.abs(h).max(),2)," tree links zero:",np.allclose(X,Xb))
        # without noise the constrained map is not onto:
        con=dec@E; ns=np.linalg.svd(con)[2][np.linalg.matrix_rank(con):].T
        M=np.array([rad(E@ns[:,j]) for j in range(ns.shape[1])]).T
        print("   without noise: rank of pi =",np.linalg.matrix_rank(M,tol=1e-9),"of",len(off))
    # decay of the minimiser: long time/space torus, A' = one coarse link
    rho=4; idx,NL,plaq,d,free,coarse,dec=build(7,7,4,rho)
    E=np.zeros((NL,len(free))); E[free,np.arange(len(free))]=-1
    dfree=d@E; H=dfree.T@dfree+(dec@E).T@(dec@E)
    for m in (0,2):
        i0=coarse.index((0,0,0,m)); 
        A0=np.zeros(NL)
        if m<2:
            for t in range(rho): A0[idx(0,0,t,m)]=1       # any field with dec A = A'
        else: A0[idx(0,0,rho-1,2)]=1
        J=d@A0; y=-np.linalg.solve(H,dfree.T@J); Fb=J+dfree@y
        dist=lambda x,y_:max(min(x,7-x),min(y_,7-y_))
        e=[np.sqrt(sum(Fb[i]**2 for i,p in enumerate(plaq) if dist(p[4][0],p[4][1])==r)) for r in range(4)]
        print("decay in space, source direction",m+1,[f"{v:.2e}" for v in e])
_u1_c()
