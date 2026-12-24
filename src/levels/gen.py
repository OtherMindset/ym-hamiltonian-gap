"""H1 generator: spin-network cutoff spaces of small boxes and tr U_p with EXACT entries sign*sqrt(N/D), N, D integers.
Written from the formulas, not from the round-2 programs.  Doubled spins J=2j everywhere; electric energy 8*eps = sum_e w_e J_e(J_e+2) (integer).
Corner rule (external leg L, boundary labels A->A', B->B' in the order of the boundary walk), num/(quartic roots):
  down,down: ((L+A+B)/2+1)*((A+B-L)/2)      up,up:   ((L+A+B)/2+2)*((A+B-L)/2+1)
  up,down  : ((L+B-A)/2)*((L+A-B)/2+1)      down,up: -((L+A-B)/2)*((L+B-A)/2+1)
and every boundary label contributes 1/sqrt(J(J+1)) if it goes down, 1/sqrt((J+1)(J+2)) if it goes up (two corners, a quartic root each)."""
import itertools, math, numpy as np
from fractions import Fraction

class G: pass
def torus22():
    g=G(); a=b=2; n=4
    H=lambda x,y: 2*((x%a)*b+y%b); V=lambda x,y: H(x,y)+1; K=lambda x,y: 2*n+H(x,y)//2
    P=[(x,y) for x in range(a) for y in range(b)]
    g.w=[1]*8+[0]*4; g.nodes=[t for x,y in P for t in ((H(x,y),V(x,y),K(x,y)),(K(x,y),H(x-1,y),V(x,y-1)))]
    g.faces=[((H(x,y),K(x+1,y),V(x+1,y),H(x,y+1),K(x,y+1),V(x,y)),(V(x+1,y-1),H(x+1,y),K(x+1,y+1),V(x,y+1),H(x-1,y+1),K(x,y))) for x,y in P]
    g.cuts=[[H(0,y) for y in range(b)],[V(x,0) for x in range(a)]]; g.N=4; return g
def ring2():
    """2 plaquettes in a ring, free rims.  labels: B0,B1 (bottom rim), T0,T1 (top rim), R0,R1 (rungs)"""
    g=G(); B=lambda x: x%2; T=lambda x: 2+x%2; R=lambda x: 4+x%2
    g.w=[1]*6; g.nodes=[(B(x),R(x),B(x-1)) for x in (0,1)]+[(T(x),T(x-1),R(x)) for x in (0,1)]
    g.faces=[((B(x),R(x+1),T(x),R(x)),(B(x+1),T(x+1),T(x-1),B(x-1))) for x in (0,1)]
    g.cuts=[[B(0),T(0)]]; g.N=2; return g
def free21():
    """two plaquettes sharing a link: theta graph, a (3 links), b (shared link), c (3 links)"""
    g=G(); g.w=[3,1,3]; g.nodes=[(0,1,2),(0,1,2)]; g.faces=[((0,1),(2,2)),((2,1),(0,0))]; g.cuts=[]; g.N=2; return g
BOX=dict(t22=torus22,r2=ring2,ff10=free21)

def basis(g,E8,sector=None):
    """all admissible labellings with 8*eps <= E8 (integers only), sorted by (energy, labels)"""
    ne=len(g.w); order=[]; left=set(range(ne))
    while left:
        e=max(sorted(left),key=lambda e: sum((0,1,10)[sum(x in order for x in t if x!=e)] for t in g.nodes if e in t)); order.append(e); left.remove(e)
    S=np.zeros((1,ne),np.int16); En=np.zeros(1,np.int64); done=set()
    for e in order:
        nn=[t for t in g.nodes if e in t and all(x in done or x==e for x in t)]; A,B=[],[]
        # largest admissible value: from the energy if w>0, else from the triangle inequality with two links
        Jm=int(math.isqrt(E8//g.w[e]+1)) if g.w[e]>0 else 2*int(math.isqrt(E8//min(w for w in g.w if w>0)+1))   # k <= J1+J2 for two links
        for J in range(Jm+1):
            E2=En+g.w[e]*J*(J+2); m=E2<=E8
            for t in nn:
                p,q=[S[:,x].astype(int) for x in t if x!=e]; m=m&(J<=p+q)&(J>=abs(p-q))&((p+q+J)%2==0)
            if m.any(): X=S[m].copy(); X[:,e]=J; A.append(X); B.append(E2[m])
        S=np.concatenate(A); En=np.concatenate(B); done.add(e)
    if sector is not None:
        k=np.ones(len(S),bool)
        for c,s in zip(g.cuts,sector): k&=S[:,c].sum(1)%2==s
        S,En=S[k],En[k]
    o=np.lexsort(tuple(S.T[::-1])+(En,)); return S[o],En[o]

def moves(g,S,f):
    """tr U_f applied to the states S: list of (index of source, target labels, sign, N, D) with element sign*sqrt(N/D)"""
    ed,lg=g.faces[f]; m=len(ed); src,tgt,sg,NN,DD=[],[],[],[],[]
    for sig in itertools.product((0,1),repeat=m):
        idx=np.arange(len(S)); N=np.ones(len(S),np.int64); D=np.ones(len(S),np.int64); s=1
        for i in range(m):
            j=(i+1)%m; Z=S[idx].astype(np.int64); L,A,B=Z[:,lg[i]],Z[:,ed[i]],Z[:,ed[j]]; a,b=sig[i],sig[j]
            if   (a,b)==(0,0): u=((L+A+B)//2+1)*((A+B-L)//2)
            elif (a,b)==(1,1): u=((L+A+B)//2+2)*((A+B-L)//2+1)
            elif (a,b)==(1,0): u=((L+B-A)//2)*((L+A-B)//2+1)
            else: u=((L+A-B)//2)*((L+B-A)//2+1); s=-s
            v=A*(A+1) if a==0 else (A+1)*(A+2)
            ok=(u>0)&(v>0); idx=idx[ok]; N=N[ok]*u[ok]; D=D[ok]*v[ok]
            if len(idx): assert N.max()<2**62//2000 and D.max()<2**62//2000
            h=np.gcd(N,D); N//=h; D//=h
            if not len(idx): break
        if not len(idx): continue
        Y=S[idx].copy()
        for e,t in zip(ed,sig): Y[:,e]+=2*t-1
        assert Y.min()>=0
        src.append(idx); tgt.append(Y); sg.append(np.full(len(idx),s,np.int64)); NN.append(N); DD.append(D)
    return np.concatenate(src),np.concatenate(tgt),np.concatenate(sg),np.concatenate(NN),np.concatenate(DD)

def rows(S): S=np.ascontiguousarray(S.astype(np.int16)); return S.view(np.dtype((np.void,S.shape[1]*2))).ravel()
class Block:
    """P = {8 eps <= E8} in one sector.  W: list of (row,col,plaquette,sign,N,D) inside P;  X: the same from P (row) to the shell (col)."""
    def __init__(s,name,E8,sector=None,shell=True):
        g=s.g=BOX[name](); s.name=name; s.E8=E8; s.S,s.e8=basis(g,E8,sector); n=s.n=len(s.S); s.N=g.N
        key=rows(s.S); o=np.argsort(key); sk=key[o]; assert n<2 or np.all(sk[1:]!=sk[:-1])
        Wl,Xl,Ys=[],[],[]
        for f in range(g.N):
            c,Y,sg,N,D=moves(g,s.S,f); k=rows(Y); p=np.minimum(np.searchsorted(sk,k),n-1); r=o[p]; ok=sk[p]==k
            assert np.array_equal(s.S[r[ok]],Y[ok])
            Wl.append(np.stack([r[ok],c[ok],np.full(ok.sum(),f),sg[ok],N[ok],D[ok]])); q=~ok
            Xl.append(np.stack([c[q],np.zeros(q.sum(),np.int64),np.full(q.sum(),f),sg[q],N[q],D[q]])); Ys.append(Y[q])
        s.W=np.concatenate(Wl,axis=1); s.X=np.concatenate(Xl,axis=1); Y=np.concatenate(Ys)
        u,first,inv=np.unique(rows(Y),return_index=True,return_inverse=True); s.X[1]=inv; s.QS=Y[first]
        s.q8=(s.QS.astype(np.int64)*(s.QS.astype(np.int64)+2))@np.array(g.w); assert np.all(s.q8>E8); s.nq=len(u)
        # exact symmetry of W: the set of (r,c,f,sign,N,D) is invariant under r<->c
        a=s.W[:, np.lexsort(s.W[::-1])]; b=s.W[[1,0,2,3,4,5]]; b=b[:,np.lexsort(b[::-1])]; assert np.array_equal(a,b)

def value_table(*blocks):
    """unique (N,D) of the given entry arrays -> enclosures [lo,hi] of sqrt(N/D), checked in exact integer arithmetic; returns lo,hi and index arrays"""
    ND=np.concatenate([b[4:6] for b in blocks],axis=1); u,inv=np.unique(ND,axis=1,return_inverse=True); inv=inv.ravel(); lo=[];hi=[]
    for N,D in u.T.tolist():
        r=math.sqrt(N/D); a=math.nextafter(r,0.); b=math.nextafter(r,math.inf)
        while Fraction(a)**2*D>N: a=math.nextafter(a,0.)
        while Fraction(b)**2*D<N: b=math.nextafter(b,math.inf)
        t=math.isqrt(N*D)
        if t*t==N*D and Fraction(t,D)==Fraction(r): a=b=r           # rational square root, exactly representable
        assert a>=0 and Fraction(a)**2*D<=N<=Fraction(b)**2*D; lo.append(a);hi.append(b)
    p=np.cumsum([0]+[b.shape[1] for b in blocks]); return np.array(lo),np.array(hi),[inv[p[i]:p[i+1]] for i in range(len(blocks))]

# ---- independent exact count of gauge-invariant states: multiplicity of the trivial representation by weight counting
def mult(js):
    """dim Inv(J1 x J2 x ...) = #(weight 0) - #(weight 2) in the tensor product (doubled units)"""
    c={0:1}
    for J in js:
        d={}
        for m,k in c.items():
            for a in range(-J,J+1,2): d[m+a]=d.get(m+a,0)+k
        c=d
    return c.get(0,0)-c.get(2,0)
def count_t22(E8):
    """number of gauge-invariant states of the 2x2 torus by (h,v) sector and energy 0..E8; link spins summed exactly, vertices by mult()"""
    Jm=math.isqrt(E8+1)-1+1; Js=range(Jm+1); prs=[(a,b) for a in Js for b in Js if a*(a+2)+b*(b+2)<=E8]; e=np.array([a*(a+2)+b*(b+2) for a,b in prs]); p=np.array([a%2 for a,b in prs])
    c={}
    def mm(t):
        t=tuple(sorted(t))
        if t not in c: c[t]=mult(t)
        return c[t]
    A=np.array([[mm(h+v) for v in prs] for h in prs],dtype=np.int64); n=len(prs)       # vertex (x,y): links H(0,y),H(1,y),V(x,0),V(x,1)
    out={s:np.zeros(E8+1,dtype=object) for s in itertools.product((0,1),repeat=2)}
    for i in range(n):
        for j in range(n):
            r=E8-e[i]-e[j]
            if r<0: continue
            w=A[:,i]*A[:,j]; B=[np.bincount(e[(p==t)&(e<=r)],weights=w[(p==t)&(e<=r)],minlength=r+1).astype(np.int64) for t in (0,1)]; v=int((p[i]+p[j])%2)
            for h,(x,y) in ((0,(0,0)),(0,(1,1)),(1,(0,1)),(1,(1,0))):
                pol=np.convolve(B[x],B[y])[:r+1]; out[h,v][e[i]+e[j]:e[i]+e[j]+r+1]+=pol
    return out
def count_small(name,E8):
    """same for ring2 and free21 by direct summation over link spins"""
    g=BOX[name](); out={}
    rng=[range(math.isqrt(E8//w+1)+1) for w in g.w]
    for J in itertools.product(*rng):
        E=sum(w*j*(j+2) for w,j in zip(g.w,J))
        if E>E8: continue
        k=1
        for t in g.nodes:
            k*=mult([J[x] for x in t])
            if not k: break
        if k:
            s=tuple(sum(J[x] for x in c)%2 for c in g.cuts); out.setdefault(s,{}); out[s][E]=out[s].get(E,0)+k
    return out
