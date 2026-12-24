"""Propagation with rigorous rounding. Every stored bound is a double read as an exact dyadic rational. Linear combinations: math.fsum (correctly rounded) + one ulp outwards.
Everything else: Arb balls (python-flint, 80 bits), upper/lower end point rounded outwards to a double. Rules (E1)-(E8), (F1)-(F5), (S), (B): see README and reports3/H2.md."""
import math,sys,os,re,glob,json,itertools; from fractions import Fraction as Fr; from functools import lru_cache; import numpy as np
from flint import arb,fmpq,ctx; ctx.prec=80
D0=os.environ.get('H2_WORK',os.path.dirname(os.path.abspath(__file__)))+'/'; INF=math.inf; nx=math.nextafter
def X(x): return x if isinstance(x,arb) else (arb(fmpq(x.numerator,x.denominator)) if isinstance(x,Fr) else arb(x))
def hi(x):
    v=float(x.upper()); assert v==v; return nx(v,INF)
def lo(x):
    v=float(x.lower()); assert v==v; return nx(v,-INF)
def su(*a): return INF if INF in a else nx(math.fsum(a),INF)        # upper bound of the exact sum (terms are doubles, 2x and x/2 are exact)
def sd(*a): return -INF if -INF in a else nx(math.fsum(a),-INF)
LG2=lo(arb(2).log())
@lru_cache(None)
def y(d):                                                             # y(d)=x/(1+sqrt(1-x^2)), x=e^d-1; increasing on [0,log 2)
    d=max(d,0.)
    if d>=.693: return INF
    x=X(d).expm1(); return hi(x/(1+(1-x*x).sqrt()))
@lru_cache(None)
def f(d):
    v=y(d); return hi(2*(X(v)**2).log1p()) if v<INF else INF
@lru_cache(None)
def C(D,R):                                                           # C(D,R)=log(1+E sqrt(delta))+log(1+delta^2)/2, delta=y(R), E=(e^D-1)/(1-e^D sqrt(delta))
    D=max(D,0.); q=y(max(R,0.))
    if q==INF or D>5: return INF
    s=X(q).sqrt(); e=1-X(D).exp()*s
    if not e>arb(1e-9): return INF
    return hi((X(D).expm1()/e*s).log1p()+(X(q)**2).log1p()/2)
@lru_cache(None)
def lf(r): return hi((X(r)**2).log1p())                               # log(1+rho^2)
@lru_cache(None)
def G(d,r):                                                           # item 2 of Lemma F: -log(1-v^2), v=(1+rho^2)e^d-1
    if d>1 or r>1: return INF
    v=(1+X(r)**2)*X(d).exp()-1
    v=max(hi(v),0.); return hi(-(-X(v)**2).log1p()) if v<.999 else INF
FS=[f_ for f_ in itertools.product((0,1),repeat=3) if any(f_)]; EE=[(1,0,0),(0,1,0),(0,0,1)]
def mv(n,i,e): m=list(n); m[i]+=e; return tuple(m)
TOL=1e-11
class Eng:
    """centre-averaged recursion on tori 2^(a+1) x 2^(b+1) at time T0 2^c. U,L: log Zhat; D: dhat_i = 2 log Zhat(n)-log Zhat(D_i n); R: rho_f"""
    def __init__(s,A,C_):
        s.A,s.C=A,C_; s.box=[(a,b,c) for a in range(A+1) for b in range(A+1) for c in range(C_+1)]; s.S=set(s.box); s.U={n:INF for n in s.box}; s.L={n:-INF for n in s.box}
        s.D={(n,i):INF for n in s.box for i in range(3)}; s.R={(n,f_):1. for n in s.box for f_ in FS}
    def run(s,sweeps=40):
        U,L,D,R,S_=s.U,s.L,s.D,s.R,s.S
        for sw in range(sweeps):
            ch=False
            for n in s.box:
                for i in range(3):
                    p=mv(n,i,1)
                    if p not in S_: continue
                    r=R[n,EE[i]]; d=D[n,i]; d=min(d,su(2*U[n],-L[p]))                              # (E1)
                    q=mv(n,i,-1)
                    if q in S_ and D[q,i]<INF: d=min(d,G(D[q,i],R[q,EE[i]]))                        # (E2)
                    for j in range(3):
                        if j!=i:
                            q=mv(n,j,-1)
                            if q in S_: d=min(d,su(2*D[q,i],D[mv(q,i,1),j],2*lf(R[q,EE[j]])))        # (E3)
                    if d<D[n,i]-TOL: D[n,i]=d; ch=True
                    d=D[n,i]; l=lf(r)
                    x=su(2*U[n],l)                                                                   # (E4)
                    if x<U[p]-TOL: U[p]=x; ch=True
                    x=sd(2*L[n],-d)                                                                  # (E5)
                    if x>L[p]+TOL: L[p]=x; ch=True
                    x=su(.5*U[p],.5*d)                                                               # (E6)
                    if x<U[n]-TOL: U[n]=x; ch=True
                    x=sd(.5*L[p],-.5*l)                                                              # (E7)
                    if x>L[n]+TOL: L[n]=x; ch=True
                    if d<3:                                                                          # (E8)
                        e=X(d).exp()
                        for f_ in FS:
                            if f_[i]==0: x=2*X(R[n,f_])**2*e
                            else:
                                f1=list(f_); f1[i]=0; f1=tuple(f1); x=(X(R[n,f_])+X(R[n,f1]))**2*e/2 if any(f1) else (1+X(R[n,f_]))**2*e-1
                            x=min(1.,max(hi(x),0.))
                            if x<R[p,f_]*(1-1e-9)-1e-14: R[p,f_]=x; ch=True
            if not ch: break
    def LR(s,n): return hi(X(su(*[s.R[n,f_] for f_ in FS])).log1p())                                 # log(1+sum rho_f) >= log(Z/Zhat)
    def Delta(s,n):
        b=INF
        for (i,j,k) in itertools.permutations(range(3)):
            a=mv(n,i,1); c=mv(a,j,1); b=min(b,su(4*s.D.get((n,i),INF),2*s.D.get((a,j),INF),s.D.get((c,k),INF)))
        return su(b,8*s.LR(n))
class Free:
    """ordinary traces on boxes 2^a x 2^b, X in ff,pf,pp (p = ring), time T0 2^c. D[key,i]: 2F(n)-F(D_i n) (periodic, time) or F_f(n)+F_p(D_i n)/2-F_f(D_i n) (free)"""
    def __init__(s,A,C_):
        s.A,s.C=A,C_; s.keys=[(Y,a,b,c) for Y in ('ff','pf','pp') for a in range(A+1) for b in range(A+1) for c in range(C_+1) if not (Y[0]=='p' and a==0) and not (Y[1]=='p' and b==0)]
        s.K=set(s.keys); s.U={k:INF for k in s.keys}; s.L={k:-INF for k in s.keys}; s.D={(k,i):INF for k in s.keys for i in range(3)}; s.plan=None
    @staticmethod
    def can(k): return ('pf',k[2],k[1],k[3]) if k[0]=='fp' else k
    def mk(s):
        """precomputed index structure: for each (k,i) the boxes entering the rules"""
        P=[]; can=s.can; per=lambda k,i:((('p' if i==0 else k[0][0])+('p' if i==1 else k[0][1])),)+k[1:]
        def dk(k,i): return (can(k),(1-i if i<2 else 2) if k[0]=='fp' else i)
        def m_(k,i,e): z=list(k); z[i+1]+=e; return tuple(z)
        for k in s.keys:
            for i in range(3):
                n2=m_(k,i,1)
                if n2 not in s.K: continue
                fr=i<2 and k[0][i]=='f'; pk=can(per(n2,i)) if fr else None; m=m_(k,i,-1); sq=None
                if m in s.K: sq=((m,i),dk(per(k,i),i) if fr else None)
                ot=[]
                for j in range(3):
                    if j==i: continue
                    m=m_(k,j,-1)
                    if m not in s.K or m_(m,i,1) not in s.K: continue
                    ot.append(((m,i),dk(per(k,j),i) if j<2 and k[0][j]=='f' else None,(m_(m,i,1),j)))
                P.append((k,i,n2,fr,pk,sq,ot))
        s.plan=P
    def run(s,sweeps=60):
        if s.plan is None: s.mk()
        U,L,D=s.U,s.L,s.D
        for sw in range(sweeps):
            ch=False
            for (k,i,n2,fr,pk,sq,ot) in s.plan:
                d=D[k,i]
                d=min(d,su(U[k],.5*U[pk],-L[n2]) if fr else su(2*U[k],-L[n2]))                       # (F1)
                if sq: a=D[sq[0]]; d=min(d,(C(a,D[sq[1]]) if fr else f(a)) if a<INF else INF)         # (F2)
                for (a,b,e) in ot: d=min(d,su(D[a],.5*D[b],D[e]) if b else su(2*D[a],D[e]))          # (F3)
                if d<-1e-7: raise ValueError(('inconsistent input',k,i,d))
                d=max(d,0.)
                if d<D[k,i]-TOL: D[k,i]=d; ch=True
                d=D[k,i]; Up,Lp=(U[pk],L[pk]) if fr else (0.,0.)
                x=su(U[k],.5*Up) if fr else su(2*U[k])                                               # (F4)
                if x<U[n2]-TOL: U[n2]=x; ch=True
                x=sd(L[k],.5*Lp,-d) if fr else sd(2*L[k],-d)
                if fr and sq: x=max(x,sd(2*L[k],L[k],-2*U[sq[0][0]]))                                 # (F5) convexity in a free length: F(4m)>=3F(2m)-2F(m)
                if x>L[n2]+TOL: L[n2]=x; ch=True
                if d<INF and U[n2]<INF and Lp>-INF:
                    x=su(U[n2],d,-.5*Lp) if fr else su(.5*U[n2],.5*d)
                    if x<U[k]-TOL: U[k]=x; ch=True
            if not ch: break
        return sw
# ---- explicit constants for the infimum over all scales (report, section 4)
def ratio_y(d0): return y(d0)/d0*(1+1e-14)                            # y convex, y(0)=0: y(d)<=ratio*d on [0,d0]
def kC(D0,R0):
    """C(D,R) <= p*D*sqrt(R)+q*R^2 for 0<=D<=D0, 0<=R<=R0"""
    a=X(ratio_y(R0)); s=(a*X(R0)).sqrt(); E=(X(D0).expm1()/X(D0))/(1-X(D0).exp()*s); return hi(E*a.sqrt()),hi(a*a/2)
def strip_const(U0=.02):
    """kappa: if D<=U, R<=U^2, U<=U0 then G_f(D,R)<=kappa U^2, G_2(R)<=(kappa U^2)^2 and y(3D+R/2+C(D,R))<=kappa U"""
    u=X(U0); p,q=kC(U0,hi(u*u)); cC=X(p)+X(q)*u*u; cA=1+u/2+cC*u; ay=X(ratio_y(hi(cA*u))); k1=2*ay**2*cA**2+2*cC
    a1=X(ratio_y(hi(u*u))); cB=2+2*a1**2*u*u; a2=X(ratio_y(hi(cB*u*u))); k2=(4*a1**2+2*a2**2*cB**2).sqrt(); cX=3+u/2+cC*u; k3=X(ratio_y(hi(cX*u)))*cX; return max(hi(k1),hi(k2),hi(k3))
KS=strip_const()
def box_const(v0=.005):
    """kb: D<=v, h<=v^2, R<=v^4, v<=v0 is reproduced with v' = kb v^2 (h'=h); cs: the strip seeds (u,r) satisfy max(u,sqrt r)<=cs v"""
    v=X(v0); v2=v*v; v4=v2*v2; p,q=kC(hi(v2),hi(v4)); c=X(p)+X(q)*v4                                     # C(h,R)<=c v^4
    p1,q1=kC(v0,hi(v2)); c1=X(p1)+X(q1)*v2                                                              # C(D,h)<=c1 v^2
    F=lambda cf,arg: 2*(X(ratio_y(hi(arg)))*cf)**2                                                      # f(cf*w)<=F*w^2, arg>=cf*w
    z=1+v2/2+c*v2; Q=F(z,z*v2); z=2+v2+2*c*v2+Q*v2; hn=F(z,z*v2)+2*Q+4*c                                 # h_new<=hn v^4
    f1=F(X(1),v4); z=2+f1*v4; Q1=F(z,z*v4); z=4+2*f1*v4+Q1*v4; Rn=F(z,z*v4)+2*Q1+4*f1                    # R'<=Rn v^8
    ca=1+v/2+c1*v; cb=1+v2/2+c*v2; p2,q2=kC(hi(ca*v),hi(cb*v2)); B=X(p2)*ca*cb.sqrt()+X(q2)*cb**2*v2+c1+c*v2/2; z=1+v+v2*v/4+B*v; Dn=F(z,z*v)+2*B
    kb=max(hi(hn.sqrt()),hi(Rn.sqrt().sqrt()),hi(Dn)); cs=max(hi(3+v/2+c1*v),hi((3+v2/2+c*v2).sqrt())); return kb,cs
KB,CS=box_const(); assert CS*.005<=.02
def lgi(v,t):                                                         # lower bound of log(1/v)/t
    return lo(-X(v).log()/X(t)) if v<1 else 0.
def strip(D,R,t):
    """gap of every free length N>=2n at fixed width, from the strip seeds (D,R) at (n,t)"""
    g=INF; D=max(D,1e-300); R=max(R,1e-300)
    for j in range(60):
        if D==INF or R==INF: return 0.
        c=C(D,R); x=su(3*D,.5*R,c)
        if not x<.69: return 0.
        g=min(g,lgi(y(x),t)); m=max(D,hi(X(R).sqrt()))
        if m<=.02: return max(0.,min(g,lgi(nx(KS*m,INF),t)))
        a=f(R); D,R=su(f(su(D,.5*R,c)),2*c),su(2*a,f(su(2*R,a))); t=2*t
    return 0.
def boxes(D,h,R,t):
    """gap of all free N1>=N2 with N2 in [2^(k+1)n,2^(k+2)n], k>=0, from the box seeds (D,h,h'=h,R) at (n,n,t)"""
    g=INF
    for k in range(60):
        if INF in (D,h,R): return 0.
        c=C(h,R); c1=C(D,h)
        if INF in (c,c1) or R>.6: return 0.
        u,r=su(3*D,.5*h,c1),su(3*h,.5*R,c); g=min(g,strip(u,r,t)); v=max(D,hi(X(max(h,0.)).sqrt()),hi(X(max(R,0.)).sqrt().sqrt()))
        if g==0: return 0.
        if v<=.005: return max(0.,min(g,lgi(nx(max(KB,KS*CS*(1+1e-15))*v,INF),t)))
        a=f(R); Q1=f(su(2*R,a)); R1=su(f(su(4*R,2*a,Q1)),2*Q1,4*a); Q=f(su(h,.5*R,c)); h1=su(f(su(2*h,R,2*c,Q)),2*Q,4*c)
        B=su(C(su(D,.5*h,c1),su(h,.5*R,c)),c1,.5*c)
        if B==INF: return 0.
        D,h,R=su(f(su(D,h,.25*R,B)),2*B),h1,R1; t=2*t
    return 0.
def allrect(F,T):
    """lower bounds of the gap for six families covering all free N1>=N2>=1 except 1x1"""
    A,C_=F.A,F.C; d=lambda Y,a,b,c,i: F.D.get(((Y,a,b,c),i),INF); pieces={}; best=lambda fn: max([0.]+[fn(c) for c in range(0,C_-1)])
    gp=lambda v,c: (lgi(max(y(v),1e-300),T*2**c) if v<.69 else 0.)
    Ds=lambda a,b,c: su(2*d('ff',a,b,c,0),d('ff',a+1,b,c,2)); Rs=lambda a,b,c: su(2*d('pf',a+1,b,c,0),d('pf',a+2,b,c,2))
    def family(cl,b,m0):
        if cl=='one': q=lambda fn,ex: fn(b)                                                          # N2=2^b
        elif cl=='mid': q=lambda fn,ex: su(.5*fn(b+1),.5*fn(b+2),ex)                                 # N2=3 (b=0)
        else: q=lambda fn,ex: max(fn(b+1),su(fn(b+2),2*ex))                                          # N2 in [2^(b+1),2^(b+2)]
        aW=lambda a,c: q(lambda z:d('ff',a,z,c,2),d('ff',a,b,c+1,1)); cW=lambda a,c: q(lambda z:d('ff',a,z,c,0),d('ff',a+1,b,c,1))
        DW=lambda a,c: q(lambda z:Ds(a,z,c),d('ff',a+1,b,c+1,1)); RW=lambda a,c: q(lambda z:Rs(a,z,c),d('pf',a+2,b,c+1,1)); out=0.; low=1.5
        for M in range(m0,A):
            out=max(out,min(low,best(lambda c: strip(DW(M-1,c),RW(M-1,c),T*2**c))))
            low=min(low,best(lambda c: gp(max(aW(M,c),su(aW(M+1,c),2*cW(M-1,c+1))),c)))
        return out
    pieces['N2=1']=family('one',0,1); pieces['N2=2']=family('one',1,1); pieces['N2=3']=family('mid',0,1); pieces['4..8']=family('win',1,2); pieces['8..16']=family('win',2,3)
    def seeds(a,c):
        return (su(2*d('ff',a,a,c,0),d('pf',a+1,a,c,1),2*d('ff',a+1,a,c,1),d('ff',a+1,a+1,c,2)),su(4*d('pf',a+1,a,c,1),2*d('pf',a+1,a+1,c,0),d('pf',a+2,a+1,c,2)),su(4*d('pp',a+1,a+1,c,0),2*d('pp',a+2,a+1,c,1),d('pp',a+2,a+2,c,2)))
    pieces['>=16']=best(lambda c: boxes(*seeds(3,c),T*2**c)); return pieces

# ---- tori: from Delta(L,T)=8F(L,L,T)-F(2L,2L,2T) to every shape
def G2(e): a=f(e); return su(2*a,f(su(2*e,a)))
def G3(e): a=f(e); b=f(su(2*e,a)); return su(4*a,2*b,f(su(4*e,2*a,b)))
def g_consts(e0=.05):
    """k2: G2(e)<=k2 e^2 and y(e)<=k2 e; k3: G3(e)<=k3 e^2, for 0<e<=e0 (y convex, so f(cf e)<=2(ratio cf)^2 e^2)"""
    F=lambda cf: 2*(X(ratio_y(hi(cf*X(e0))))*cf)**2; a=F(X(1)); b=F(2+a*X(e0)); c=F(4+(2*a+b)*X(e0)); return hi(2*a+b),hi(4*a+2*b+c)
K2,K3=g_consts()
def shape(D,T):
    """gap of all tori M1 x M2 with L<=M2<=2L, M1>=L, given Delta(L,T)<=D"""
    g=INF; e=max(D,1e-300); t=T
    for j in range(60):
        if not e<.69: return 0.
        g=min(g,lgi(y(e),t))
        if e<=.01: return max(0.,min(g,lgi(nx(K2*e,INF),t)))
        e=G2(e); t=2*t
    return 0.
def tori(S,T,amin):
    """S[a,c]>=Delta(2^(a+1),T 2^c). Bound for all M1,M2>=2^(amin+1): windows [2^(a+1),2^(a+2)] of the shorter side, all scales from a* on by Delta_{k+1}<=K3 Delta_k^2"""
    best=(0.,0)
    for ast in sorted({a for a,_ in S if a>=amin}):
        ind=max([0.]+[lgi(nx(K3*D,INF),T*2**c) for (a,c),D in S.items() if a==ast and D<=.05]); g=min([ind]+[max([0.]+[shape(D,T*2**c) for (a,c),D in S.items() if a==x]) for x in range(amin,ast)]); best=max(best,(g,ast))
    return best
