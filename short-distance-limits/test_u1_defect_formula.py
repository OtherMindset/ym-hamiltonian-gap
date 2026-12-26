# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1): the formula for the limit of the defect, its minimum, symmetry of the limit.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _f5_a():
    import numpy as np
    from scipy.special import erfc
    try:
        import mpmath as mp
    except ImportError:
        mp=None
    from math import pi,log,sqrt,exp
    # 2D Epstein zeta(-1/2) by Poisson:  -(1/(4 pi^2)) sum' |n|^-3 ; and sum'|n|^-3 = 4 zeta(3/2) beta(3/2)
    from scipy.special import zeta
    S3=4*zeta(1.5,1)*4**-1.5*(zeta(1.5,.25)-zeta(1.5,.75)); z2=-S3/(4*pi**2)
    M=8; m=[(a,b) for a in range(-M,M+1) for b in range(-M,M+1) if (a,b)!=(0,0)]
    logR=-pi*z2-sum(np.log1p(-exp(-2*pi*sqrt(a*a+b*b))) for a,b in m)
    # E3'(0) by theta splitting: E3(s)=pi^s/Gamma(s)[ -1/s -1/(3/2-s)+ sum'(int_1^oo (t^{s-1}+t^{1/2-s})e^{-pi n^2 t}dt)]
    from scipy.integrate import quad
    from collections import Counter
    c=Counter(a*a+b*b+d*d for a in range(-4,5) for b in range(-4,5) for d in range(-4,5)); c.pop(0)
    I=sum(v*quad(lambda t:(1/t+t**.5)*exp(-pi*n*t),1,40)[0] for n,v in c.items() if n<=14)
    g=0.5772156649015329
    # pi^s/Gamma(s)= s(1+ (g+log pi) s+..)  => E3'(0)= -(g+log pi) -2/3 + I
    E3p=-(g+log(pi))-2/3+I
    print("zeta2(-1/2)",z2,"logR",logR,"log2pi+E3'(0)/2",log(2*pi)+E3p/2,"E3'(0)",E3p)
    th=lambda x: 1+2*sum(exp(-2*pi**2*k*k/x) for k in range(1,60))
    D=lambda x:7*logR+7*log(2*pi)+log(2)-7*log(x)+24*log(th(x))-3*log(th(2*x))
    print("const",3.5*(E3p+log(2*pi))-.5*log(2), "D(200)-3.5log",D(200)-3.5*log(200))
    xs=np.exp(np.linspace(log(.5),log(200),60001)); d=np.array([D(x) for x in xs]); i=d.argmin(); print("min D",d[i],"at",xs[i], [(x,round(D(x),6)) for x in (1,2,4,5,6,7,8,10,16)])
    print("analytic bound 7logR-.5log2",7*logR-.5*log(2))
    # exchange of sides
    def logZ(l1,l2,l3,g2,K=14):
        ks=[(2*pi*a/l1,2*pi*b/l2) for a in range(-K,K+1) for b in range(-K,K+1) if (a,b)!=(0,0)]
        # zeta-regularised sum |k| = -(l1 l2/(2 pi)) sum' 1/|(l1 n1,l2 n2)|^3 : by Ewald-type split
        N=400; n=np.arange(-N,N+1); X,Y=np.meshgrid(l1*n,l2*n); r=np.hypot(X,Y); R0=N*min(l1,l2); sel=(r>0)&(r<=R0)
        s=(r[sel]**-3).sum()+2*pi/(l1*l2)/R0
        cas=-(l1*l2/(2*pi))*s
        osc=-.5*l3*cas-sum(np.log1p(-exp(-l3*np.hypot(*k))) for k in ks)
        e=lambda c:log(sum(exp(-c*j*j) for j in range(-80,81)))
        return osc+e(g2*l3*l1/(2*l2))+e(g2*l3*l2/(2*l1))+e(2*pi**2*l3/(g2*l1*l2))
    for g2 in (.7,3.): print("exchange",g2,logZ(1,1.3,2.1,g2),logZ(2.1,1.3,1,g2),logZ(1,2.1,1.3,g2))
_f5_a()
