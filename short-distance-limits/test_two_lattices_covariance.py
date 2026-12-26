# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Covariance difference of the Hamiltonian and of Wilson lattice.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

# U1 test (b): D_n^H - D_n^W with the EXACT level-0 symbol (closed formula for Q_min, S sub-steps), rho = 2^s, c = 1/(rho sqrt(2 beta)); kappa=c^2 beta = 1/(2 rho^2) for BOTH groups
def _u1_b():
    import numpy as np, time
    def level0_w(Lam, S, rho):
        # returns alpha(Lam), gam(Lam): alpha=<1,(1+2kap Lam g)^-1 1>, gam=<s,(..)^-1 s> in avg' product
        kap=1/(2*rho**2); i=np.arange(S+1)
        g=np.minimum.outer(i,i)*(S-np.maximum.outer(i,i))/S**3
        wt=np.ones(S+1)/S; wt[0]=wt[-1]=0.5/S
        # g is symmetric; diagonalise interior
        ev,U=np.linalg.eigh(g[1:-1,1:-1])
        one=np.ones(S+1); s=i/S
        a1=U.T@one[1:-1]; as_=U.T@s[1:-1]
        Lam=np.asarray(Lam); den=1/(1+2*kap*Lam[...,None]*ev)
        # f0 (end values) untouched by g
        # (1+z g)^-1 f = f - z g (1+z g)^-1 f ; g rows vanish at ends; end entries of f do not enter (g columns 0)
        al=(wt.sum()-wt[1]*np.sum(a1**2*(1-den),-1))
        ga=(np.sum(wt*s*s)-wt[1]*np.sum(as_**2*(1-den),-1))
        be=(np.sum(wt*s)-wt[1]*np.sum(a1*as_*(1-den),-1))
        return al,be,ga,kap
    def Dmat(theta,n,rho,S,wilson):
        nv=np.array([n,n,rho*n])
        r=[np.arange(N) for N in nv]
        k=[(theta[m]+2*np.pi*r[m])/nv[m] for m in range(3)]
        k=[np.where(x>np.pi,x-2*np.pi,x) for x in k]
        # careful with the sign convention: products are invariant, sin(k/2) flips with k->k+2pi together with t
        s=[2*np.sin(x/2) for x in k]
        st=[2*np.sin(theta[m]/2)*np.where(((theta[m]+2*np.pi*r[m])/nv[m])>np.pi,-1,1) for m in range(3)]
        # j_mu = J_mu sin(theta/2)/sin(k/2) with k=(theta+2pi r)/n UNREDUCED; sin((k-2pi)/2)=-sin(k/2)
        t=[]
        for m in range(3):
            kk=(theta[m]+2*np.pi*r[m])/nv[m]
            q=np.where(np.abs(np.sin(kk/2))<1e-14, nv[m], np.sin(theta[m]/2)/np.where(np.abs(np.sin(kk/2))<1e-14,1,np.sin(kk/2)))
            q=q*np.where(kk>np.pi,-1,1)   # d_mu computed with reduced k flips sign: compensate
            t.append(q/nv[m])
        d1,d2,d3=np.meshgrid(*s,indexing='ij')
        t1,t2,t3=np.meshgrid(*t,indexing='ij')
        if wilson: w12=np.ones_like(d1); wt_=1.0
        else:
            al,be,ga,kap=level0_w(d1**2+d2**2,S,rho)
            w12=2*kap*(al-2*(be-ga)*(d3**2/2))*rho      # scaled by rho: action (1/2 eps)
            wt_=float(rho)
        # h = wt|F13|^2+wt|F23|^2+w12|F12|^2 ; gauge fixing chi=(d1,d2,rho^2 d3)/sqrt(rho)
        h=np.zeros(d1.shape+(3,3))
        def add(v,w):
            for a in range(3):
                for b in range(3): h[...,a,b]+=w*v[a]*v[b]
        z=np.zeros_like(d1)
        add([-d2,d1,z],w12); add([-d3,z,d1],wt_); add([z,-d3,d2],wt_); add([d1,d2,rho**2*d3],1/rho)
        G=np.linalg.inv(h)
        T=np.array([1,1,rho]); G=G*np.outer(T,T)/rho    # hat G(q), q=p/n
        tt=np.stack([t1,t2,t3],-1)
        return np.einsum('abci,abcj,abcij->ij',tt,tt,G)/n**2
    rng=np.random.default_rng(1)
    thetas=[np.array([np.pi]*3),np.array([1e-3,2e-3,-1.5e-3]),np.array([0,0,1.0]),np.array([1.0,0,0]),np.array([1e-4,2.,3.])]+[rng.uniform(-np.pi,np.pi,3) for _ in range(12)]
    out=[]
    for rho in (4,8):
        for S in (16,64):
            for n in (4,8,16,32) if rho==4 else (4,8,16):
                Ds=[Dmat(t,n,rho,S,False)-Dmat(t,n,1,1,True) for t in thetas]
                # fit diag e by least squares on transverse J (complex phases: centred d' = 2 i sin, real up to i)
                A=[];b=[]
                Ps=[]
                for t,D in zip(thetas,Ds):
                    d=2*np.sin(t/2); d=d/np.linalg.norm(d); P=np.eye(3)-np.outer(d,d); Ps.append(P)
                    for i in range(3):
                        for j in range(i,3):
                            A.append([P[i,m]*P[m,j] for m in range(3)]); b.append((P@D@P)[i,j])
                e,*_=np.linalg.lstsq(np.array(A),np.array(b),rcond=None)
                spread=max(np.abs(np.linalg.eigvalsh(P@(D-np.diag(e))@P)).max() for P,D in zip(Ps,Ds))
                print(f"rho={rho} S={S} n={n:3d} e={np.round(e,5)} spread={spread:.5f} n*spread={n*spread:.4f}")
    # sanity: M(0): w12*rho... at k->0 should be 1/rho; reversal identity alpha=2 beta'
    al,be,ga,kap=level0_w(np.array([0.,1.,8.]),64,4); print("alpha-2beta'",al-2*be, "2 kap rho^2=",2*kap*16)
_u1_b()
