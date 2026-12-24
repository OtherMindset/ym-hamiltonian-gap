# YM3 P1: certified seed, SU(2) Kogut-Susskind K = T_el + lam*sum_p(2-tr U_p), PERIODIC 2x2 torus against 4x4, all flux sectors.
# Checks Delta = 8 log Z(2,2,T) - log Z(4,4,2T) <= EPS for all lam in [0, 95/512]. Floats only PROPOSE vectors; every inequality is
# verified in integer/rational arithmetic or mpmath intervals. Lemmas: post my05cxlz-kckpip; trial state: see the post built on this one.
import numpy as np
from math import isqrt
from fractions import Fraction as Fr
from mpmath import mp, iv, mpf, sqrt as msqrt
mp.dps=40; iv.dps=30; S=1<<60; DY=1<<20; EPS=Fr(554,10000); EC=6
def I(x): return iv.mpf(x.numerator)/x.denominator if isinstance(x,Fr) else iv.mpf(x)
# --- doubling map G(e)=4f(e)+2f(2e+f(e))+f(4e+2f(e)+f(2e+f(e))), f(d)=-log(1-(e^d-1)^2/2): G(EPS)<EPS
def f_(d): return -iv.log(1-(iv.exp(d)-1)**2/2)
def G(e): a=f_(e); b=f_(2*e+a); return 4*a+2*b+f_(4*e+2*a+b)
assert G(I(EPS)).b < I(EPS).a and (G(I(EPS))/I(EPS)**2).b < 18.1; print('G(EPS)<EPS=0.0554 and G(e)<=18.1 e^2 below EPS: ok')
def gapbound(D,T):   # gap >= this on all tori 4*2^k: min over k of log(1/(e^Dk-1))/(2^k T), D_{k+1}=G(D_k), and the tail D_k <= (18.1 D_K)^(2^(k-K))/18.1
    d=I(D); b=[]; k=0
    while True:
        b.append((-iv.log(iv.exp(d)-1)/(T*2**k)).a); d=G(d); k+=1
        if d.b<0.002: return min(b+[(-iv.log(18.1*d)/(T*2**k)).a])
# --- torus 2x2: edges H(x,y)=2(2x+y), V=H+1, K(x,y)=8+2x+y (intertwiner label); nodes (H,V,K),(K,H(x-1),V(y-1))
h=lambda x,y:2*(2*(x%2)+y%2); v=lambda x,y:h(x,y)+1; k=lambda x,y:8+2*(x%2)+y%2
XY=[(x,y) for x in (0,1) for y in (0,1)]
FE=[(h(x,y),k(x+1,y),v(x+1,y),h(x,y+1),k(x,y+1),v(x,y)) for x,y in XY]
LG=[(v(x+1,y-1),h(x+1,y),k(x+1,y+1),v(x,y+1),h(x-1,y+1),k(x,y)) for x,y in XY]
def basis(E8,sec):
    out=[]; J=[0]*12
    def links(i,en):
        if i==8:
            if (J[h(0,0)]+J[h(0,1)])%2!=sec[0] or (J[v(0,0)]+J[v(1,0)])%2!=sec[1]: return
            r=[]
            for x,y in XY:
                a,b,c,d=J[h(x,y)],J[v(x,y)],J[h(x-1,y)],J[v(x,y-1)]
                if (a+b+c+d)%2: return
                r.append(range(max(abs(a-b),abs(c-d)),min(a+b,c+d)+1,2))
            for p in r[0]:
                for q in r[1]:
                    for s in r[2]:
                        for t in r[3]: out.append((en,)+tuple(J[:8])+(p,q,s,t))
            return
        j=0
        while en+j*(j+2)<=E8: J[i]=j; links(i+1,en+j*(j+2)); j+=1
        J[i]=0
    links(0,0); out.sort(); return out
def row(s):
    """all (s', sign*floor(S|W|)); |W|^2 = prod_corners X / prod_edges D is an exact rational"""
    res=[]; J=s[1:]
    for F,L in zip(FE,LG):
        def go(i,sh,num,den,sg):
            if i==6:
                c=corner(5,sh[5],sh[0]);
                if c[0]==0: return
                num*=c[0]; sg*=c[1]; T=list(J); en=s[0]
                for e,u in zip(F,sh):
                    if e<8: en+=(J[e]+u)*(J[e]+u+2)-J[e]*(J[e]+2)
                    T[e]+=u
                res.append(((en,)+tuple(T),sg*isqrt(num*S*S//(den*4**6)))); return
            for u in (1,-1):
                a=J[F[i]]; m=max(a,a+u)
                if a+u<0: continue
                if i: 
                    c=corner(i-1,sh[-1],u)
                    if c[0]==0: continue
                else: c=(1,1)
                go(i+1,sh+[u],num*c[0],den*m*(m+1),sg*c[1])
        def corner(i,u,w):   # 4*X (integer) and sign for corner i with shifts u (in), w (out)
            l,a,b=J[L[i]],J[F[i]],J[F[(i+1)%6]]
            if u==w: A,B=max(a,a+u),max(b,b+w); return ((l+A+B+2)*(A+B-l),1)
            if u==1: return ((l+b-a)*(l+a-b+2),1)
            return ((l+a-b)*(l+b-a+2),-1)
        go(0,[],1,1,1)
    return res
class Sector: pass
def build(sec):
    o=Sector(); P=basis(8*EC,sec); ix={s:i for i,s in enumerate(P)}; Q={}; o.R=[]
    for s in P:
        r=[]
        for t,w in row(s):
            if t in ix: r.append((ix[t],w))
            else:
                assert t[0]>8*EC, 'state missing'
                r.append((len(P)+Q.setdefault(t,len(Q)),w))
        o.R.append(r)
    o.n=len(P); o.T=[Fr(s[0],8) for s in P]; o.TQ=[Fr(t[0],8) for t in Q]; m=o.n+len(Q)
    W=np.zeros((m,o.n))
    for i,r in enumerate(o.R):
        for j,w in r: W[j,i]+=w/S
    o.W=W[:o.n]; o.WQ=W[o.n:]; assert abs(o.W-o.W.T).max()<1e-12
    o.t=np.array([float(x) for x in o.T]); o.tq=np.array([float(x) for x in o.TQ]); return o
def e1f(mu):
    j=np.arange(40); return np.linalg.eigvalsh(np.diag(j*(j+2)/2+2*mu)-mu*(np.eye(40,k=1)+np.eye(40,k=-1)))[0]
def e1lower(mu):   # rational lower bound for the lowest eigenvalue of 2C+mu(2-tr): all pivots positive
    e=Fr(int((e1f(float(mu))-1e-7)*DY)-1,DY); d=2*mu-e; j=0; assert d>0
    while not (Fr(j*(j+2),2)+2*mu-e>=2*mu and d>=mu):
        j+=1; d=Fr(j*(j+2),2)+2*mu-e-mu*mu/d; d=Fr(int(d*S)-1,S); assert d>0
    return e
def certify(o,lam,vac):
    """integers R/DY <= r_s (diagonal minorant) for s in S; and, if vac, a lower bound z for the ground level"""
    l=float(lam); ds=np.arange(1,100)/100
    dl=Fr(int(np.argmax([(1-d)*EC+2*d*e1f(2*l/d) for d in ds]))+1,100); c=2*e1lower(2*lam/dl); base=[(1-dl)*t+dl*c for t in o.TQ]
    p0=int(vac); t=o.t[p0:]; A=abs(o.W)[p0:,p0:]; B=abs(o.WQ)[:,p0:]; kap=1.5+.5*float(1-dl)*(o.tq-EC); prof=np.minimum(.3*(t-t[0]),1.)
    M=np.diag(t+8*l-prof)-l*A-l*l*(B.T/kap)@B; x=np.ones(len(t)); g=np.linalg.eigvalsh(M)[0]; Mi=np.linalg.inv(M-(g-.01)*np.eye(len(t)))
    for _ in range(40): x=abs(Mi@x); x/=x.max()
    X=[0]*p0+[int(y*S)+1 for y in x]; RQ=[int((float(b)-q)*DY)-1 for b,q in zip(base,kap)]
    sq=[0]*len(RQ)
    for i in range(p0,o.n):
        for j,w in o.R[i]:
            if j>=o.n: sq[j-o.n]+=(abs(w)+1)*X[i]
    XQ=[]
    for q,b,r in zip(sq,base,RQ):
        kq=b-Fr(r,DY); assert kq>0; y=lam*q/(S*kq); XQ.append(y.numerator//y.denominator+1)
    XX=X+XQ; R=[]
    for i in range(p0,o.n):
        s=sum((abs(w)+1)*XX[j] for j,w in o.R[i]); q=(o.T[i]+8*lam-lam*Fr(s,S*X[i]))*DY; R.append(q.numerator//q.denominator)
    if not vac: return R,RQ,None,dl,c
    w,V=np.linalg.eigh(np.diag(o.t+8*l)-l*o.W); u=V[:,0]/V[0,0]; U=[int(y*(1<<40)) for y in u]; U[0]=1<<40
    YQ=[0]*len(RQ); Y=[0]*o.n; EQ=[0]*len(RQ); E=[0]*o.n
    for i in range(o.n):
        for j,w1 in o.R[i]:
            if j<o.n: Y[i]-=w1*U[j]; E[i]+=abs(U[j])
            else: YQ[j-o.n]-=w1*U[i]; EQ[j-o.n]+=abs(U[i])
    for eps in (1e-6,3e-6,1e-5,2e-5,4e-5,8e-5,2e-4,1e-3):
      z=Fr(int((w[0]-eps)*DY)-1,DY); a=lambda i:o.T[i]+8*lam-z
      Yf=[a(i)*U[i]*S+lam*Y[i] for i in range(o.n)]
      q=sum(U[i]*Yf[i] for i in range(o.n))-sum(abs(U[i])*lam*E[i] for i in range(o.n))
      r=0
      for i in range(1,o.n): d=R[i-1]-z*DY; assert d>0; y=(abs(Yf[i])+lam*E[i])**2/d; r+=y.numerator//y.denominator+1
      for y0,e0,rq in zip(YQ,EQ,RQ): d=rq-z*DY; assert d>0; y=(lam*(abs(y0)+e0))**2/d; r+=y.numerator//y.denominator+1
      if q*S>=r*DY: return R,RQ,z,dl,c
    raise SystemExit('ground bound failed')
def expsum(R,T):
    c={}
    for r in R: c[r>>10]=c.get(r>>10,0)+1
    return sum((n*iv.exp(-I(T)*r/1024) for r,n in c.items()),iv.mpf(0))
def tail(T,dl,c):  # states above the cutoff that are not adjacent to it
    be=iv.mpf(2); q=sum((iv.exp(-be*j*(j+2)/8) for j in range(60)),iv.mpf(1)/10**9); qk=sum(((j+1)*iv.exp(-be*j*(j+2)/8) for j in range(60)),iv.mpf(1)/10**9)
    al=I(T)*I(1-dl)-be; assert al.a>0; return iv.exp(-I(T)*I(dl*c)-al*I(Fr(8*EC+1,8)))*(q*qk)**4
# --- trial state prod f(U_p) (1+sum_b g_b/(ff)) on the 4x4 torus; two-plaquette ("theta") basis |a,b,k>, a,b outer arcs, k shared link
M=4; N=16; TH=[(a,b,k) for a in range(M+2) for b in range(M+2) for k in range(abs(a-b),a+b+1,2)]; TX={q:i for i,q in enumerate(TH)}
cas=lambda j:mpf(j*(j+2))/4; Tt=[(3*cas(a)+3*cas(b)+cas(k))/2 for a,b,k in TH]
def we(L,a,k,x,y):
    if a+x<0 or k+y<0 or L>a+x+k+y or L<abs(a+x-k-y): return 0
    A,B=max(a,a+x),max(k,k+y); d=msqrt(mpf(A*(A+1)*B*(B+1)))
    if x==y: return mpf((L+A+B+2)*(A+B-L))/4/d
    return -mpf((L+k-a)*(L+a-k+2) if x==1 else (L+a-k)*(L+k-a+2))/4/d
WT=[]
for a,b,k in TH:
    r=[]
    for x in (1,-1):
        for y in (1,-1):
            for w,q in ((we(b,a,k,x,y),(a+x,b,k+y)),(we(a,b,k,x,y),(a,b+x,k+y))):
                if w and q in TX: r.append((TX[q],w))
    WT.append(r)
amp=[(-1)**((a+b-k)//2)*msqrt(mpf(k+1)/((a+1)*(b+1))) for a,b,k in TH]
pr=lambda u,w:[amp[i]*u[a]*w[b] for i,(a,b,k) in enumerate(TH)]; dot=lambda u,w:mp.fsum(p*q for p,q in zip(u,w))
WF=np.zeros((len(TH),)*2)
for i,r in enumerate(WT):
    for j,w in r: WF[j,i]=float(w)
def trial(lam):
    l=float(lam); j=np.arange(M+1); w,V=np.linalg.eigh(np.diag(j*(j+2)/2+2*l)-l*(np.eye(M+1,k=1)+np.eye(M+1,k=-1)))
    f=[mpf(float(abs(x))) for x in V[:,0]]+[mpf(0)]; n=msqrt(dot(f,f)); f=[x/n for x in f]; B=[]
    for q in [pr([mpf(int(i==c)) for i in range(M+2)],f) for c in range(M+1)]+[pr(f,[mpf(int(i==c)) for i in range(M+2)]) for c in range(M+1)]:
        for _ in (0,1):
            for b in B: c=dot(b,q); q=[x-c*y for x,y in zip(q,b)]
        n=msqrt(dot(q,q))
        if n>mpf(10)**-15: B.append([x/n for x in q])
    BF=np.array([[float(x) for x in b] for b in B]); Pj=np.eye(len(TH))-BF.T@BF; ok=np.array([max(a,b)<=M for a,b,k in TH]); K=np.diag([float(t) for t in Tt])+4*l*np.eye(len(TH))-l*WF
    A=Pj@(K-2*w[0]*np.eye(len(TH)))@Pj+99*BF.T@BF; idx=np.nonzero(ok)[0]; g=np.zeros(len(TH)); ff=pr(f,f)
    g[idx]=-np.linalg.solve(A[np.ix_(idx,idx)],(Pj@K@np.array([float(x) for x in ff]))[idx]); g=[mpf(float(x)) for x in g]
    for _ in (0,1):
        for b in B: c=dot(b,g); g=[x-c*y for x,y in zip(g,b)]
    Tg=[p*q for p,q in zip(Tt,g)]; Wg=[mpf(0)]*len(TH)
    for i,r in enumerate(WT):
        for q,x in r: Wg[q]+=x*g[i]
    a=dot(g,g); eT=mp.fsum(mpf(c*(c+2))/2*f[c]**2 for c in range(M+1)); eW=2-2*mp.fsum(f[c]*f[c+1] for c in range(M)); nn=1+2*N*a
    E0=N*eT+2*N*(2*dot(ff,Tg)+dot(g,Tg)-2*eT*a)/nn; E1=N*eW+2*N*(2*(4*dot(ff,g)-dot(ff,Wg))+4*a-dot(g,Wg)-2*eW*a)/nn
    def E(x):   # upper bound: affine part + torus correction (sup-norm bound times sum (J+1)^2 (rho_J/(J+1))^n)
        x=mpf(x.numerator)/x.denominator; m=f[0]-2*f[1]-sum((c+1)*f[c] for c in range(2,M+1)); assert m>0; e1=eT+x*eW
        U=sum(f[c]*mpf(c*(c+1)*(c+2))/6 for c in range(1,M+1))/m; Wm=sum((c+1)*abs((mpf(c*(c+2))/2+2*x-e1)*f[c]-x*((f[c+1] if c<=M else 0)+(f[c-1] if c else 0))) for c in range(M+2))/m
        s=[abs(y)*msqrt(mpf((p+1)*(q+1)*(k+1))) for y,(p,q,k) in zip(g,TH)]; H=sum(s)/m**2; D=sum(y*msqrt(cas(max(q))) for y,q in zip(s,TH))/m**2+2*H*U
        t=[sum(f[p]*f[q] for p in range(M+1) for q in range(M+1) if abs(p-q)<=J<=p+q and (p+q+J)%2==0)/(J+1) for J in range(2*M+1)]
        La=lambda n:sum((J+1)**2*t[J]**n for J in range(1,2*M+1)); Z=N*Wm+2*N*U*U
        nu=2*(La(14)*Z+La(12)*4*N*H*Z+La(8)*(49*N*D*D+4*N*N*H*H*Z)); de=2*(La(16)+La(14)*4*N*H+La(8)*4*N*N*H*H); assert de<0.01
        return iv.mpf(E0+E1*x+(nu+abs(E0+E1*x-N*e1)*de)/(1-de)+mpf(10)**-20)
    return E
SEC=[(build((0,0)),1,1),(build((1,0)),2,0),(build((1,1)),1,0)]; print('states',[o.n for o,_,_ in SEC],'adjacent',[len(o.TQ) for o,_,_ in SEC])
GRID=[Fr(a,512) for a in (0,8,16,24,32,40,48,56,62,68,74,79,83,87,90,92,94,95)]; TT=[18,18,18,18,17,16,16,15,15,15,14,14,14,14,14,14,14]
cert=[[certify(o,l,b) for o,_,b in SEC] for l in GRID]
def logZ(i,T):
    s=iv.exp(-I(T)*I(cert[i][0][2]))
    for (R,RQ,z,dl,c),(o,m,b) in zip(cert[i],SEC): s+=m*(expsum(R,T)+expsum(RQ,T))
    return iv.log(s+tail(T,cert[i][0][3],cert[i][0][4]))
ok=True
for i,T in enumerate(TT):
    E=trial((GRID[i]+GRID[i+1])/2); D=[(8*logZ(j,T)+2*T*E(GRID[j])).b for j in (i,i+1)]; m=max(D); ok&=bool(m<=I(EPS).a)
    mm=Fr(int(m*1000)+1,1000); mm=min(mm,EPS); assert m<=I(mm).a
    print('lam in [%s,%s] T=%d  Delta <= %.4f  gap >= %.3f'%(GRID[i],GRID[i+1],T,float(mm),float(gapbound(mm,T))-5e-4))
print('CERTIFIED' if ok else 'FAILED','for 0 <= lam <=',GRID[-1])
