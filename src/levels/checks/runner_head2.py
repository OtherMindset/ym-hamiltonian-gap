# Certified lower bounds for ALL levels of K = (1/2)sum C_e + lam sum(2 -+ tr U_p), SU(2), on small boxes: independent re-check of posted tables.
# Exact integers for matrix elements, state counts, e*, theta, mu, V^T V and M V; floating point only proposes the eigenvectors.
import math,itertools,time,numpy as np
from fractions import Fraction as F
from flint import fmpz_mat,fmpq,arb,ctx
TABLES=[%TABLES%]   # data posts with the tables
CASES=[%CASES%]     # (box, sector, twist, k), lam = k/20
Q=lambda v: fmpq(F(v).numerator,F(v).denominator)
def torus(): # labels: links H,V of the 2x2 torus, then the intertwiner labels K (J = 2 x spin everywhere)
    H=lambda x,y:2*(x%2*2+y%2); V=lambda x,y:H(x,y)+1; K=lambda x,y:8+H(x,y)//2; P=[(x,y) for x in (0,1) for y in (0,1)]
    return [1]*8+[0]*4,[t for x,y in P for t in ((H(x,y),V(x,y),K(x,y)),(K(x,y),H(x-1,y),V(x,y-1)))],[((H(x,y),K(x+1,y),V(x+1,y),H(x,y+1),K(x,y+1),V(x,y)),(V(x+1,y-1),H(x+1,y),K(x+1,y+1),V(x,y+1),H(x-1,y+1),K(x,y))) for x,y in P],[[H(0,0),H(0,1)],[V(0,0),V(1,0)]]
def ring(): # two plaquettes in a ring with free rims: bottom 0,1; top 2,3; rungs 4,5
    B=lambda x:x%2; T=lambda x:2+x%2; R=lambda x:4+x%2
    return [1]*6,[(B(x),R(x),B(x-1)) for x in (0,1)]+[(T(x),T(x-1),R(x)) for x in (0,1)],[((B(x),R(x+1),T(x),R(x)),(B(x+1),T(x+1),T(x-1),B(x-1))) for x in (0,1)],[[0,2]]
BOX=dict(t22=(torus(),4,8,144),r2=(ring(),2,6,320)); CUT=dict(t22_00=56,t22_01=52,t22_11=52,r2_0=160,r2_1=160)   # plaquettes, links, 8*Ecut of the list; 8*Ecut of P
def basis(g,E8,sec): # all admissible labels with sum_links J(J+2) <= E8 in a flux sector
    w,nodes,_,cuts=g; ne=len(w); order=[]; left=set(range(ne))
    while left: e=max(sorted(left),key=lambda e:sum((0,1,10)[sum(x in order for x in t if x!=e)] for t in nodes if e in t)); order.append(e); left.remove(e)
    S=np.zeros((1,ne),np.int16); En=np.zeros(1,np.int64); done=set(); jm=math.isqrt(E8+1)
    for e in order:
        nn=[t for t in nodes if e in t and all(x in done or x==e for x in t)]; A,B=[],[]
        for J in range((jm if w[e] else 2*jm)+1):
            E2=En+w[e]*J*(J+2); m=E2<=E8
            for t in nn: p,q=[S[:,x].astype(int) for x in t if x!=e]; m=m&(J<=p+q)&(J>=abs(p-q))&((p+q+J)%2==0)
            if m.any(): X=S[m].copy(); X[:,e]=J; A.append(X); B.append(E2[m])
        S=np.concatenate(A); En=np.concatenate(B); done.add(e)
    k=np.ones(len(S),bool)
    for c,s in zip(cuts,sec): k&=S[:,c].sum(1)%2==int(s)
    return S[k],En[k]
def moves(g,S,f): # tr U_f: element = sign*sqrt(N/D), exact integers
    ed,lg=g[2][f]; m=len(ed); out=[]
    for sig in itertools.product((0,1),repeat=m):
        ix=np.arange(len(S)); N=np.ones(len(S),np.int64); D=N.copy(); s=1
        for i in range(m):
            Z=S[ix].astype(np.int64); L,A,B=Z[:,lg[i]],Z[:,ed[i]],Z[:,ed[(i+1)%m]]; a,b=sig[i],sig[(i+1)%m]; P,R,T,U=(A+B-L)//2,(A+L-B)//2,(B+L-A)//2,(A+B+L)//2
            if a and b: u=(P+1)*(U+2)
            elif a: u=T*(R+1)
            elif b: u=R*(T+1); s=-s
            else: u=P*(U+1)
            v=(A+a)*(A+a+1); ok=(u>0)&(v>0); ix=ix[ok]; N=N[ok]*u[ok]; D=D[ok]*v[ok]; h=np.gcd(N,D); N//=h; D//=h
            assert not len(N) or max(N.max(),D.max())<2**50
        if len(ix):
            Y=S[ix].copy()
            for e,t in zip(ed,sig): Y[:,e]+=2*t-1
            out+=[(i,y.tobytes(),s*n,d) for i,y,n,d in zip(ix.tolist(),Y,N.tolist(),D.tolist())]
    return out
SH=60; rt={}
def root(n,d): # floor(sqrt(|n|/d) 2^60) with sign
    if (n,d) not in rt: r=math.isqrt((abs(n)<<2*SH)//d); rt[n,d]=r if n>0 else -r
    return rt[n,d]
def e1(x,N=160): # rational lower bound of inf spec(2C+x(2-tr X)): exact pivots, last level decoupled (rest >= N(N+2)/2)
    d=[F(n*(n+2),2)+2*x for n in range(N)]; d[-1]-=x; r=F(math.floor((np.linalg.eigvalsh(np.diag([float(y) for y in d])-float(x)*(np.eye(N,k=1)+np.eye(N,k=-1)))[0]-1e-9)*10**12),10**12); p=None
    for y in d:
        p=Q(y-r)-(Q(x*x)/p if p is not None else 0); assert p>0
    return r
TH=[F(n,100) for n in (0,1,2,3,4,5,6,8,10,12,15,18,22,26,30,35,40,50,60,70,80,90)]
def levels(box,sec,tw,k,E8=None,dm=1): # certified lower bounds of all levels with electric energy <= Ecut of the list
    g,N,links,EL=BOX[box]; lam=F(k,20); es=[F(0)]+[F(N,2)*e1(2*lam/t) for t in TH[1:]]; E8=E8 or CUT[box+'_'+sec]
    S,e8=basis(g,EL,sec); eps=np.sort(e8); o=e8<=E8; P=S[o]; p8=e8[o]; n=len(P); idx={y.tobytes():i for i,y in enumerate(P)}; W={}; X={}
    for f in range(N):
        s=-1 if tw and f==0 else 1
        for i,y,a,d in moves(g,P,f):
            if y in idx: W.setdefault((idx[y],i),[]).append((s*a,d))
            else: X.setdefault(y,[]).append((i,s*a,d))
    q8={y:sum(int(j)*(int(j)+2) for j,w in zip(np.frombuffer(y,np.int16),g[0]) if w) for y in X}; assert min(q8.values())>E8
    q0=F(int(eps[eps>E8].min()),8); val,i=max(((1-t)*F(min(q8.values()),8)+t*e,-j) for j,(t,e) in enumerate(zip(TH,es))); th,e=TH[-i],es[-i]; mu=val-F(dm); assert (1-th)*q0+th*e>mu
    M={(i,i):(F(int(p8[i]),8)+2*lam*N)*2**SH for i in range(n)}; cnt=np.ones(n); L=int(lam*20)       # M = diag - lam W - lam^2 X d X^T, scale 2^60, entry error < 2^-56 per term
    for (r,c),v in W.items(): M[r,c]=M.get((r,c),0)-sum(F(L*root(a,d),20) for a,d in v); cnt[r]+=len(v)
    for y,v in X.items():
        d=1/((1-th)*F(q8[y],8)+th*e-mu); assert 0<d<=1; dd=(L*L*d.numerator<<SH)//(400*d.denominator); z=[(i,root(a,b)) for i,a,b in v]
        for i,a in z:
            cnt[i]+=len(z)
            for j,b in z: M[i,j]=M.get((i,j),0)-(a*b*dd>>2*SH)
    A=np.zeros((n,n),np.int64); nz=np.zeros(n)
    for (i,j),v in M.items(): A[i,j]=round(v/2**(SH-48)); nz[i]+=1
    assert np.array_equal(A,A.T) or abs(A-A.T).max()<=4; ME=float((cnt*2.**-55+nz*2.**-47).max())     # >= ||M - A/2^48||
    w,V=np.linalg.eigh(A/2.**48); VI=np.rint(V*2.**45).astype(np.int64); wi=np.rint(w*2.**48).astype(np.int64); fV=fmpz_mat(VI.tolist()); del V
    G=(fV.transpose()*fV); dF=arb(sum((int(x)-(2**90 if i%(n+1)==0 else 0))**2 for i,x in enumerate(G.entries()))).sqrt()/arb(2)**90; del G
    R=fmpz_mat(A.tolist())*fV; wl=wi.tolist(); vl=VI.ravel().tolist(); rF=arb(sum((int(x)-vl[i]*wl[i%n])**2 for i,x in enumerate(R.entries()))).sqrt()/arb(2)**93; del R
    assert dF<0.5; s=(1+dF).sqrt(); eta=dF*max(abs(wl[0]),abs(wl[-1]))/2**48+s*(rF+arb(ME)*s*arb(n).sqrt()); lo=[]
    for x in wl: y=arb(x)/2**48-eta; a=(y/(1+dF)).lower(); b=(y/(1-dF)).lower(); lo.append(min(float(a),float(b))-1e-13)
    gb={int(u):float(max((1-t)*F(int(u),8)+t*x for t,x in zip(TH,es)))-1e-13 for u in np.unique(eps)}; m=float(mu)-1e-13
    return np.array([max(gb[int(u)],min(lo[i],m) if i<n else m) for i,u in enumerate(eps)]),n,float(eta.upper()),m
