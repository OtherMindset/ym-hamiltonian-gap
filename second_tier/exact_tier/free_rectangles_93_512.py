# YM3 P1: gap for ALL free-boundary rectangles, SU(2) Kogut-Susskind K = T_el + lam*sum_p(2-tr U_p), 0 <= lam <= 93/512.
# Seeds D,h,R of my06fjh8-8fv7sa (n1=n2=1), strips: my05msp0-zosyg7, my06p0o6-idnumn. Traces: Lemmas 1-4 of my05cxlz-kckpip; trial energies:
# Lemma 5 of my06ej3n-dit0v4. Floats only PROPOSE vectors; all inequalities are checked in integers, rationals or mpmath intervals.
import numpy as np
from math import isqrt
from fractions import Fraction as Fr
from mpmath import mp, iv, mpf, sqrt as msqrt
mp.dps=40; iv.dps=30; S=1<<60; DY=1<<20
def I(x): return iv.mpf(x.numerator)/x.denominator if isinstance(x,Fr) else iv.mpf(x)
# 2x2 vertex torus: links H(x,y)=2(2x+y), V=H+1, intertwiner labels K=8+2x+y; free direction: wrap links dead (spin 0)
h=lambda x,y:2*(2*(x%2)+y%2); v=lambda x,y:h(x,y)+1; k=lambda x,y:8+2*(x%2)+y%2; XY=[(0,0),(0,1),(1,0),(1,1)]
FE={(x,y):(h(x,y),k(x+1,y),v(x+1,y),h(x,y+1),k(x,y+1),v(x,y)) for x,y in XY}
LG={(x,y):(v(x+1,y-1),h(x+1,y),k(x+1,y+1),v(x,y+1),h(x-1,y+1),k(x,y)) for x,y in XY}
def basis(E8,sec,dead):
    out=[]; J=[0]*12
    def links(i,en):
        if i==8:
            if (J[h(0,0)]+J[h(0,1)])%2!=sec[0] or (J[v(0,0)]+J[v(1,0)])%2!=sec[1]: return
            r=[]
            for x,y in XY:
                a,b,c,d=J[h(x,y)],J[v(x,y)],J[h(x-1,y)],J[v(x,y-1)]
                if (a+b+c+d)%2: return
                r.append(range(max(abs(a-b),abs(c-d)),min(a+b,c+d)+1,2))
            out.extend((en,)+tuple(J[:8])+(p,q,s,t) for p in r[0] for q in r[1] for s in r[2] for t in r[3]); return
        j=0
        while en+j*(j+2)<=E8 and (j==0 or i not in dead): J[i]=j; links(i+1,en+j*(j+2)); j+=1
        J[i]=0
    links(0,0); return sorted(out)
def row(s,P):   # all (s', sign*floor(S|W|)); |W|^2 is an exact rational
    res=[]; J=s[1:]
    for p in P:
        F,L=FE[p],LG[p]
        def corner(i,u,w):
            l,a,b=J[L[i]],J[F[i]],J[F[(i+1)%6]]
            if u==w: A,B=max(a,a+u),max(b,b+w); return (l+A+B+2)*(A+B-l),1
            return ((l+b-a)*(l+a-b+2),1) if u==1 else ((l+a-b)*(l+b-a+2),-1)
        def go(i,sh,num,den,sg):
            if i==6:
                c=corner(5,sh[5],sh[0]); T=list(J); en=s[0]
                if c[0]==0: return
                for e,u in zip(F,sh):
                    if e<8: en+=(J[e]+u)*(J[e]+u+2)-J[e]*(J[e]+2)
                    T[e]+=u
                res.append(((en,)+tuple(T),sg*c[1]*isqrt(num*c[0]*S*S//(den*4**6)))); return
            for u in (1,-1):
                a=J[F[i]]; m=max(a,a+u); c=corner(i-1,sh[-1],u) if i else (1,1)
                if a+u>=0 and c[0]: go(i+1,sh+[u],num*c[0],den*m*(m+1),sg*c[1])
        go(0,[],1,1,1)
    return res
class Sector: pass
def build(P,dead,EC,sec):
    o=Sector(); B=basis(8*EC,sec,dead); ix={s:i for i,s in enumerate(B)}; Q={}; o.R=[]; o.N=len(P); o.EC=EC; o.vac=sec==(0,0)
    for s in B:
        r=[]
        for t,w in row(s,P):
            assert t in ix or t[0]>8*EC, 'state missing'
            r.append((ix[t] if t in ix else len(B)+Q.setdefault(t,len(Q)),w))
        o.R.append(r)
    o.n=len(B); o.T=[Fr(s[0],8) for s in B]; o.TQ=[Fr(t[0],8) for t in Q]; W=np.zeros((o.n+len(Q),o.n))
    for i,r in enumerate(o.R):
        for j,w in r: W[j,i]+=w/S
    o.W=W[:o.n]; o.WQ=W[o.n:]; o.t=np.array([float(x) for x in o.T]); o.tq=np.array([float(x) for x in o.TQ]); return o
jj=np.arange(40); od=np.eye(40,k=1)+np.eye(40,k=-1)
def e1f(mu): return np.linalg.eigvalsh(np.diag(jj*(jj+2)/2+2*mu)-mu*od)[0]
def e1lower(mu):   # rational lower bound, 2C+mu(2-tr): all pivots positive
    e=Fr(int((e1f(float(mu))-1e-7)*DY)-1,DY); d=2*mu-e; j=0; assert d>0
    while not (Fr(j*(j+2),2)+2*mu-e>=2*mu and d>=mu):
        j+=1; d=Fr(j*(j+2),2)+2*mu-e-mu*mu/d; d=Fr(int(d*S)-1,S); assert d>0
    return e
def certify(o,lam):   # diagonal minorant R/DY; z = lower bound of the ground level
    l=float(lam); N=o.N; ds=np.arange(1,100)/100
    dl=Fr(int(np.argmax([(1-d)*o.EC+N/2*d*e1f(2*l/d) for d in ds]))+1,100); c=Fr(N,2)*e1lower(2*lam/dl); base=[(1-dl)*t+dl*c for t in o.TQ]
    p0=int(o.vac); t=o.t[p0:]; A=abs(o.W)[p0:,p0:]; B=abs(o.WQ)[:,p0:]; kap=1.5+.5*float(1-dl)*(o.tq-o.EC); prof=np.minimum(.3*(t-t[0]),1.)
    M=np.diag(t+2*N*l-prof)-l*A-l*l*(B.T/kap)@B; x=np.ones(len(t)); Mi=np.linalg.inv(M-(np.linalg.eigvalsh(M)[0]-.01)*np.eye(len(t)))
    for _ in range(40): x=abs(Mi@x); x/=x.max()
    X=[0]*p0+[int(y*S)+1 for y in x]; RQ=[int((float(b)-q)*DY)-1 for b,q in zip(base,kap)]; sq=[0]*len(RQ); XQ=[]; R=[]
    for i in range(p0,o.n):
        for j,w in o.R[i]:
            if j>=o.n: sq[j-o.n]+=(abs(w)+1)*X[i]
    for q,b,r in zip(sq,base,RQ): kq=b-Fr(r,DY); assert kq>0; y=lam*q/(S*kq); XQ.append(y.numerator//y.denominator+1)
    X+=XQ
    for i in range(p0,o.n): q=(o.T[i]+2*N*lam-lam*Fr(sum((abs(w)+1)*X[j] for j,w in o.R[i]),S*X[i]))*DY; R.append(q.numerator//q.denominator)
    if not p0: return R+RQ,None,dl,c
    w,V=np.linalg.eigh(np.diag(o.t+2*N*l)-l*o.W); u=V[:,0]/V[0,0]; U=[int(y*(1<<40)) for y in u]; U[0]=1<<40; Y=[0]*(o.n+len(RQ)); E=Y[:]
    for i in range(o.n):
        for j,x in o.R[i]: Y[j]-=x*U[i]; E[j]+=abs(U[i])
    for eps in (1e-6,3e-6,1e-5,2e-5,4e-5,8e-5,2e-4,1e-3):
        z=Fr(int((w[0]-eps)*DY)-1,DY); Yf=[(o.T[i]+2*N*lam-z)*U[i]*S+lam*Y[i] for i in range(o.n)]+[lam*y for y in Y[o.n:]]
        q=sum(U[i]*Yf[i]-abs(U[i])*lam*E[i] for i in range(o.n)); r=0
        for y,e,b in zip(Yf[1:],E[1:],R+RQ): d=b-z*DY; assert d>0; y=(abs(y)+lam*e)**2/d; r+=y.numerator//y.denominator+1
        if q*S>=r*DY: return R+RQ,z,dl,c
    raise SystemExit('ground bound failed')
def logZ(L,C,T):
    s=iv.mpf(0); be=iv.mpf(2); a=[iv.exp(-be*j*(j+2)/8) for j in range(60)]
    for (o,m),(R,z,dl,c) in zip(L,C):
        n={}
        for r in R: n[r>>10]=n.get(r>>10,0)+1
        s+=m*sum(q*iv.exp(-I(T)*r/1024) for r,q in n.items())
        if o.vac: al=I(T)*I(1-dl)-be; s+=iv.exp(-I(T)*I(z))+iv.exp(-I(T)*I(dl*c)-al*I(Fr(8*o.EC+1,8)))*((sum(a)+1e-9)*(sum((j+1)*x for j,x in enumerate(a))+1e-9))**4
    return iv.log(s)
# trial state; two-plaquette (theta) basis |a,b,k>, a,b outer arcs, k shared link
M=4; TH=[(a,b,k) for a in range(M+2) for b in range(M+2) for k in range(abs(a-b),a+b+1,2)]; TX={q:i for i,q in enumerate(TH)}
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
    l=float(lam); l1=l+.035*l*l; j=np.arange(M+1); f=abs(np.linalg.eigh(np.diag(j*(j+2)/2)-l1*od[:M+1,:M+1])[1][:,0]); e=f@(j*(j+2)/2*f)+l*(2-f@od[:M+1,:M+1]@f)
    f=[mpf(float(x)) for x in f]+[mpf(0)]; n=msqrt(dot(f,f)); f=[x/n for x in f]; B=[]
    for q in [pr([mpf(int(i==c)) for i in range(M+2)],f) for c in range(M+1)]+[pr(f,[mpf(int(i==c)) for i in range(M+2)]) for c in range(M+1)]:
        for _ in (0,1):
            for b in B: c=dot(b,q); q=[x-c*y for x,y in zip(q,b)]
        n=msqrt(dot(q,q))
        if n>mpf(10)**-15: B.append([x/n for x in q])
    BF=np.array([[float(x) for x in b] for b in B]); Pj=np.eye(len(TH))-BF.T@BF; ok=np.array([max(a,b)<=M for a,b,k in TH]); K=np.diag([float(t) for t in Tt])+4*l*np.eye(len(TH))-l*WF
    A=Pj@(K-2*e*np.eye(len(TH)))@Pj+99*BF.T@BF; idx=np.nonzero(ok)[0]; g=np.zeros(len(TH)); ff=pr(f,f)
    g[idx]=-np.linalg.solve(A[np.ix_(idx,idx)],(Pj@K@np.array([float(x) for x in ff]))[idx]); g=[mpf(float(x)) for x in g]
    for _ in (0,1):
        for b in B: c=dot(b,g); g=[x-c*y for x,y in zip(g,b)]
    Tg=[p*q for p,q in zip(Tt,g)]; Wg=[mpf(0)]*len(TH)
    for i,r in enumerate(WT):
        for q,x in r: Wg[q]+=x*g[i]
    a=dot(g,g); eT=mp.fsum(mpf(c*(c+2))/2*f[c]**2 for c in range(M+1)); eW=2-2*mp.fsum(f[c]*f[c+1] for c in range(M))
    c0=2*dot(ff,Tg)+dot(g,Tg)-2*eT*a; c1=2*(4*dot(ff,g)-dot(ff,Wg))+4*a-dot(g,Wg)-2*eW*a
    def E(x,N,P):   # N plaquettes, P adjacent pairs; 4x4 torus: + torus correction
        x=mpf(x.numerator)/x.denominator; e1=eT+x*eW; e=N*e1+P*(c0+x*c1)/(1+P*a); tc=0
        if N==16:
            m=f[0]-2*f[1]-sum((c+1)*f[c] for c in range(2,M+1)); assert m>0
            U=sum(f[c]*mpf(c*(c+1)*(c+2))/6 for c in range(1,M+1))/m; Wm=sum((c+1)*abs((mpf(c*(c+2))/2+2*x-e1)*f[c]-x*((f[c+1] if c<=M else 0)+(f[c-1] if c else 0))) for c in range(M+2))/m
            s=[abs(y)*msqrt(mpf((p+1)*(q+1)*(k+1))) for y,(p,q,k) in zip(g,TH)]; H=sum(s)/m**2; D=sum(y*msqrt(cas(max(q))) for y,q in zip(s,TH))/m**2+2*H*U
            t=[sum(f[p]*f[q] for p in range(M+1) for q in range(M+1) if abs(p-q)<=J<=p+q and (p+q+J)%2==0)/(J+1) for J in range(2*M+1)]
            La=lambda n:sum((J+1)**2*t[J]**n for J in range(1,2*M+1)); Z=N*(Wm+2*U*U)
            nu=2*(La(14)*Z+La(12)*4*N*H*Z+La(8)*(49*N*D*D+4*N*N*H*H*Z)); de=2*(La(16)+La(14)*4*N*H+La(8)*4*N*N*H*H); assert de<0.01
            tc=(nu+abs(e-N*e1)*de)/(1-de)
        return iv.mpf(e+tc+mpf(10)**-20)
    return E
# maps, log(1+u) replaced by u
def y(d): x=iv.exp(d)-1; assert x.b<1; return x/(1+iv.sqrt(1-x*x))
def f(d): return 2*y(d)**2
def C(D,R): d=y(R); s=iv.sqrt(d); q=1-iv.exp(D)*s; assert q.a>0; return (iv.exp(D)-1)/q*s+d*d/2
def L(d): return (-iv.log(y(d))).a
def strip(D,R):   # inf_j 2^-j log 1/y(3D+R/2+C); tail: weights R:1, D:1/2
    b=[]; j=0
    while True:
        c=C(D,R); b.append(L(3*D+R/2+c)/2**j); D1=f(D+R/2+c)+2*c; a=f(R); R1=2*a+f(2*R+a); q=max((R1/R).b,((D1/D)**2).b); j+=1
        if q<0.02: return min(b+[-mp.log(q)/2/2**(j-1)])
        D,R=D1,R1
def boxes(D,h,R):   # inf over scales and shapes, times T; tail: weights R:1, h:1/2, D:1/4
    b=[]; k=0
    while True:
        a=f(R); Q1=f(2*R+a); R1=f(4*R+2*a+Q1)+2*Q1+4*a; c=C(h,R); Q=f(h+R/2+c); h1=f(2*h+R+2*c+Q)+2*Q+4*c; c1=C(D,h)
        B=C(D+h/2+c1,h+R/2+c)+c1+c/2; A=D+h+R/4+B; s=D+h/2+c1; D1=f(A)+2*B
        b+=[L(A+4*s+4*D)/2**k,strip(s+2*D,3*h+R/2+c)/2**k]; q=max((R1/R).b,((h1/h)**2).b,((D1/D)**4).b); k+=1
        if q<0.02: return min(b+[-mp.log(q)/4/2**(k-1)])
        D,h,R=D1,h1,R1
torus=[(build(XY,(),6,s),m) for s,m in (((0,0),1),((1,0),2),((1,1),1))]; dv=(v(0,1),v(1,1)); dh=(h(1,0),h(1,1))
ring=[(build([(0,0),(1,0)],dv,10,s),1) for s in ((0,0),(1,0))]; one=[(build([(0,0)],dv+dh,20,(0,0)),1)]
print('states',[o.n for o,_ in torus+ring+one]); LAT=(torus,ring,one)
GRID=[Fr(a,512) for a in (0,8,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,79,82,84,86,88,90,92,93)]; CE=[[[certify(o,l) for o,_ in X] for X in LAT] for l in GRID]
for i in range(len(GRID)-1):
    E=trial((GRID[i]+GRID[i+1])/2); best=(-1,)
    for T in range(11,19):
        z=[]
        for x,c in zip(GRID[i:i+2],CE[i:i+2]):
            F22,F21,F11=(logZ(X,q,T) for X,q in zip(LAT,c)); t=2*I(T)
            z.append([2*F11+2*F21+F22/2+t*E(x,4,4),4*F21+2*F22+t*E(x,8,12),8*F22+t*E(x,16,32),2*F11+F21+t*E(x,2,1),4*F21+t*E(x,4,4)])
        q=[iv.mpf(max(u.b for u in c)) for c in zip(*z)]
        try: g=(boxes(*q[:3])/T,T,strip(*q[3:])/T,q)
        except AssertionError: continue
        best=max(best,g,key=lambda u:u[0])
    a,T,b,q=best; r=lambda u:float(u.b)+5e-5
    print('[%s,%s] T=%d D<=%.4f h<=%.4f R<=%.4f gap(N1,N2>=2)>=%.3f | %.4f %.4f gap(1xN)>=%.3f'%(GRID[i],GRID[i+1],T,*map(r,q[:3]),float(a)-5e-4,*map(r,q[3:]),float(b)-5e-4),flush=True)
print('CERTIFIED for 0 <= lam <=',GRID[-1])
