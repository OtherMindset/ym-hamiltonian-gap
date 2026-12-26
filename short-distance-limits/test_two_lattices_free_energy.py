# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1) free energies of the Hamiltonian and of Wilson lattice, order by order (data of both panels of Figure 2).
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _u1_a():
    import numpy as np
    # ---- explicit constant e (S,rho -> infinity)
    k=(np.arange(400000)+0.5)/400000*np.pi; x=2*np.sin(k/2)
    e1=np.mean(1/x*(1-2/np.sqrt(x*x+4)))*2*np.pi/(4*np.pi)
    print("e_1=e_2 (closed integral, S,rho->oo) =",e1," e_3 = 0")
    # ---- U(1), box ell=(l1,l2,l3) physical, g^2=1, eps = 1/m ; quadratic theory exact incl. electric/magnetic flux sums, plus FIRST-ORDER quartic (cosine) correction
    def th(a): 
        q=np.arange(-60,61); return np.log(np.sum(np.exp(-a*q*q)))
    def logs(l,m,quart=True):
        eps=1/m; n=[int(round(v*m)) for v in l]; V=n[0]*n[1]*n[2]; T=l[2]
        kk=[2*np.sin(np.pi*np.arange(N)/N) for N in n]
        kp2=(kk[0][:,None]**2+kk[1][None,:]**2)
        w=np.sqrt(kp2[kp2>1e-20]); om=w/eps
        ls=lambda z: z+np.log1p(-np.exp(-2*z))
        flux_e=th(T*n[0]/n[1]/2)+th(T*n[1]/n[0]/2); flux_m=th((2*np.pi)**2*T/(2*l[0]*l[1]))
        ZH=-np.sum(ls(om*T/2))+flux_e+flux_m
        # Wilson
        k2=kp2[:,:,None]+kk[2][None,None,:]**2; k2f=k2.copy(); k2f[0,0,0]=1
        ZW=np.log(2*np.pi/eps)-0.5*np.sum(np.log(k2f))+sum(th((2*np.pi)**2*n[c]/(2*eps*n[a]*n[b])) for a,b,c in((0,1,2),(0,2,1),(1,2,0)))
        dH=dW=0.; uH=uW=0
        if quart:
            lam=1/(2*eps**2)
            F2=np.sum(w*w/(2*om)/np.tanh(om*T/2))/(n[0]*n[1]); dH=lam*T*n[0]*n[1]/4*F2**2; uH=F2/eps
            for a,b in((0,1),(0,2),(1,2)):
                sh=[None]*3; 
                A=kk[a].reshape([-1 if i==a else 1 for i in range(3)])**2; B=kk[b].reshape([-1 if i==b else 1 for i in range(3)])**2
                u=np.sum((A+B)/k2f)/V; dW+=(1/(2*eps))/4*V*(eps*u)**2; uW=u
        return ZH,ZW,dH,dW,V,uH,uW
    print("U(1): r0 = log Z_H - log Z_W (quadratic), r1 = first-order quartic part; Gamma eliminated between boxes A,B (same eps): r(A)-(V_A/V_B) r(B)")
    A=(1.,1.,3.);B=(2.,2.,2.);C=(3.,1.,1.)
    for m in (4,8,16,32,48):
        a=logs(A,m);b=logs(B,m);c=logs(C,m)
        f=a[4]/b[4]
        r0=(a[0]-a[1])-f*(b[0]-b[1]); r1=(a[2]-a[3])-f*(b[2]-b[3])
        ex0=a[0]-c[0]; ex1=a[2]-c[2]
        # defect type: 
        print(f"1/eps={m:3d} r0={r0:+.3e} r1={r1:+.3e} | exchange Z_H(1,1;3)/Z_H(3,1;1): quad {ex0:+.3e} quartic {ex1:+.3e} | <F^2>/eps: H spatial {b[5]:.5f}, W {b[6]:.5f}")
    print("relative renormalisation = -<F^2>/2 = -eps*u/2 : coupling and velocity mismatch are O(eps)")
_u1_a()

def _u1_q():
    # q^H_ex (noise s^H) against q^W_ex (noise s^W), s^W-s^H=e : sup |q^H-q^W|/|d'A'|^2 , ideal symbol S,rho->oo replaced by rho=4,S=32
    import numpy as np
    def level(Lam,S,rho):
        kap=1/(2*rho**2); i=np.arange(S+1); g=np.minimum.outer(i,i)*(S-np.maximum.outer(i,i))/S**3
        wt=np.ones(S+1)/S; wt[0]=wt[-1]=.5/S; ev,U=np.linalg.eigh(g[1:-1,1:-1]); s=i/S
        a1=U.T@np.ones(S-1); a2=U.T@s[1:-1]; den=1/(1+2*kap*Lam[...,None]*ev)
        al=1-np.sum(a1**2*(1-den),-1)/S; ga=np.sum(wt*s*s)-np.sum(a2**2*(1-den),-1)/S
        return 2*kap*rho, al, ga
    def D(th,n,rho,S,wil):
        nv=(n,n,rho*n); s=[];t=[]
        for m in range(3):
            kk=(th[m]+2*np.pi*np.arange(nv[m]))/nv[m]; sn=np.sin(kk/2); s.append(2*sn); t.append(np.sin(th[m]/2)/sn/nv[m])
        d1,d2,d3=np.meshgrid(*s,indexing='ij'); tt=np.stack(np.meshgrid(*t,indexing='ij'),-1)
        if wil: w12=1+0*d1; wt=1.
        else:
            c,al,ga=level(d1**2+d2**2,S,rho); w12=c*(al-(al-2*ga)*(d3**2/2)); wt=float(rho)
        h=np.zeros(d1.shape+(3,3)); z=0*d1
        for v,w in (([-d2,d1,z],w12),([-d3,z,d1],wt),([z,-d3,d2],wt),([d1,d2,rho**2*d3],1/rho)):
            for a in range(3):
                for b in range(3): h[...,a,b]+=w*v[a]*v[b]
        T=np.array([1,1,rho]); G=np.linalg.inv(h)*np.outer(T,T)/rho
        return np.einsum('abci,abcj,abcij->ij',tt,tt,G)/n**2
    def q(Dm,th):
        d=2*np.sin(th/2); u,_,_=np.linalg.svd(np.outer(d,d)); B=u[:,1:]
        return np.linalg.inv(B.T@Dm@B)/(d@d),B
    rng=np.random.default_rng(3); ths=[rng.uniform(-np.pi,np.pi,3) for _ in range(20)]+[rng.normal(size=3)*10.**(-p) for p in (1,2,3)]+[np.array([3.14,3.14,3.14])]
    e=np.array([0.05534,0.05534,0.0]); sH=np.ones(3); sW=sH+e
    for n in (4,8,16,32):
        a=max(np.abs(np.linalg.eigvalsh(q(D(t,n,4,32,False)+np.diag(sH),t)[0]-q(D(t,n,1,1,True)+np.diag(sW),t)[0])).max() for t in ths)
        a0=max(np.abs(np.linalg.eigvalsh(q(D(t,n,4,32,False)+np.diag(sH),t)[0]-q(D(t,n,1,1,True)+np.diag(sH),t)[0])).max() for t in ths)
        print(f"n={n:2d} sup|q^H-q^W|/|d'A'|^2 = {a:.3e} (n*= {n*a:.4f}) ; with EQUAL noise (no matching): {a0:.3e}")
_u1_q()
