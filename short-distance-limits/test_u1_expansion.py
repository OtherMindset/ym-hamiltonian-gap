# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1): interpolation formula, flux inequality, topology, lattice sums.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _f5_d():
    import numpy as np, itertools
    from math import pi,log,sqrt,exp
    # 1 certified grid for D on [4,10.3] : |dD/dlog x|<=8.5
    logR=0.7269233439840915
    x=np.exp(np.arange(log(4),log(10.3)+1e-4,1e-4)); k=np.arange(1,40)[:,None]
    th=lambda x:1+2*np.exp(-2*pi**2*k*k/x).sum(0)
    D=7*logR+7*log(2*pi)+log(2)-7*np.log(x)+24*np.log(th(x))-3*np.log(th(2*x))
    print("grid min",D.min(),"certified >=",D.min()-8.5*.5e-4)
    # 2 Stein identity on 2 sites, strongly coupled w (not small): <G>_t=<G>_0 - t int dtau sum_xy C_xy <d_x P_tau G w'(y)>_t
    C=np.array([[1.,-.45],[-.45,.8]]); z,wt=np.polynomial.hermite_e.hermegauss(60); wt=wt/wt.sum()
    A=np.linalg.cholesky(C); Z=np.array(np.meshgrid(z,z,indexing='ij')).reshape(2,-1); W=np.outer(wt,wt).ravel(); X=A@Z
    w=lambda f:.2*np.log(np.cosh(f))*1.0+.1*f**2; dw=lambda f:.2*np.tanh(f)+.2*f
    t=1.; dens=W*np.exp(-t*(w(X[0])+w(X[1]))); dens/=dens.sum()
    G=lambda a,b:np.cos(a)*np.exp(.3*b); G1=lambda a,b:-np.sin(a)*np.exp(.3*b); G2=lambda a,b:.3*np.cos(a)*np.exp(.3*b)
    lhs=(dens*G(*X)).sum()-(W*G(*X)).sum()
    u,uw=np.polynomial.legendre.leggauss(30); r=(u+1)/2; uw=uw/2   # r=e^-tau, e^-tau dtau = dr
    rhs=0
    for ri,wi in zip(r,uw):
        Y0=ri*X[0][:,None]+sqrt(1-ri*ri)*X[0][None,:]; Y1=ri*X[1][:,None]+sqrt(1-ri*ri)*X[1][None,:]
        g1=(G1(Y0,Y1)*W).sum(1); g2=(G2(Y0,Y1)*W).sum(1)
        rhs-=t*wi*(dens*(g1*(C[0,0]*dw(X[0])+C[0,1]*dw(X[1]))+g2*(C[1,0]*dw(X[0])+C[1,1]*dw(X[1])))).sum()
    print("Stein identity",lhs,rhs)
    # 3 topology: projection of closed integer cochains, L=3
    for L in (2,3,5):
        E=2*L*L; i=lambda x,y:(x%L)+L*(y%L); d0=np.zeros((E,L*L))
        for a in range(L):
            for b in range(L):
                d0[i(a,b),i(a,b)]-=1; d0[i(a,b),i(a+1,b)]+=1; d0[L*L+i(a,b),i(a,b)]-=1; d0[L*L+i(a,b),i(a,b+1)]+=1
        n=np.zeros(E); n[[i(0,b) for b in range(L)]]=1
        g=n-d0@np.linalg.lstsq(d0,n,rcond=None)[0]; print("L",L,"|P n|^2",g@g,"constant 1/L on dir 1:",np.allclose(g[:L*L],1/L) and np.allclose(g[L*L:],0))
    # 4 flux inequality in a 1-slice model: 3 plaquettes, sum f=0; vhat = F^2+W, convex with vhat''>=1
    W4=lambda F:(2-2*np.cos(F)-F**2)*np.exp(-(F/.8)**8)
    F=np.linspace(-3,3,60001); q=F**2+W4(F); print("min vhat''",np.gradient(np.gradient(q,F),F)[5:-5].min())
    a=np.linspace(-2.5,2.5,801); a1,a2=np.meshgrid(a,a); lam=6.
    phi=lambda M:log(sum(np.exp(-lam*sum((M+f)**2+W4(M+f) for f in (a1,a2,-a1-a2)))).sum()) if False else log(np.exp(-lam*sum((M+f)**2+W4(M+f) for f in (a1,a2,-a1-a2))).sum())
    p0=phi(0.); print("flux:",[(M,round(phi(M)-p0,4),"<=",round(-.5*lam*3*M*M,4)) for M in (.1,.3,.6,1.,1.5)])
    # 5 lattice sum of |khat| : (S_L - L^2 e0) L -> 2 pi zeta2(-1/2)
    def S(L):
        k=2*pi*np.arange(L)/L; s=4*np.sin(k/2)**2; return np.sqrt(s[:,None]+s[None,:]).sum()
    e0=S(4096)/4096**2+2*pi*.22882431/4096**3
    for L in (8,16,32,64,128): print(L,(S(L)-L*L*e0)*L,end=" ")
    print("target",-2*pi*.22882431)
_f5_d()
