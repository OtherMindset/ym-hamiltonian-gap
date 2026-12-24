"""Independent check of rig.cpp's enclosures: no symmetry reduction, no floating point. Expands the stored orbit coefficients to every configuration, computes N, D exactly (rationals)
and W, V in Arb at 200 bits with a separately written matrix element, and tests membership in rig's intervals. usage: check_small.py name j [name j ...]"""
import sys,struct,itertools; from fractions import Fraction as Fr; from flint import arb,fmpq,ctx; ctx.prec=200
import os; D=os.environ.get('H2_WORK',os.path.dirname(os.path.abspath(__file__)))+'/'
def graph(fn):
    t=iter(open(fn).read().split()); I=lambda:int(next(t)); ne,nf,ng=I(),I(),I(); w=[I() for _ in range(ne)]; F=[]
    for _ in range(nf): k,s=I(),I(); F.append((s,[I() for _ in range(k)],[I() for _ in range(k)]))
    nodes=[tuple(I() for _ in range(3)) for _ in range(I())]; cuts=[[I() for _ in range(I())] for _ in range(I())]; G=[]
    for _ in range(ng): p=[I() for _ in range(ne)]; G.append((p,[I() for _ in range(I())]))
    return ne,nf,w,F,nodes,cuts,G
def vec(fn):
    b=open(fn,'rb').read(); n=struct.unpack_from('<Q',b,0)[0]; L=[struct.unpack_from('<3Q',b,8+24*i) for i in range(n)]; o=8+24*n; nl=struct.unpack_from('<q',b,o)[0]; js=struct.unpack_from('<%di'%nl,b,o+8); a=memoryview(b)[o+8+4*nl:].cast('f'); return L,js,a
def moves(s,F):
    """all (s', sign, rational |W|^2) of eta tr U_f from s, straight from the definition with j = s/2"""
    for eta,E,L in F:
        k=len(E)
        for sh in itertools.product((1,-1),repeat=k):
            q=Fr(1); sg=eta
            for i in range(k):
                l=L[i]; a,b=s[E[i]],s[E[(i+1)%k]]; u,v=sh[i],sh[(i+1)%k]; l=s[l]
                if a+u<0 or b+v<0: q=0; break
                A,B=max(a,a+u),max(b,b+v)
                if u==v: q*=Fr(l+A+B+2,2)*Fr(A+B-l,2)
                elif u==1: q*=Fr(l+b-a,2)*Fr(l+a-b+2,2)
                else: q*=Fr(l+a-b,2)*Fr(l+b-a+2,2); sg=-sg
                if q==0: break
                q/=A*(A+1)          # each edge is counted once, at the corner where it comes in
            if q:
                t=list(s)
                for e,u in zip(E,sh): t[e]+=u
                yield tuple(t),sg,q
def run(name,j):
    ne,nf,w,F,nodes,cuts,G=graph(D+'graphs/%s.txt'%name); L,js,a=vec(D+'vec/%s.vec'%name); nl=len(js); q=js.index(j); psi={}
    for i,p in enumerate(L):
        s=[(p[e//16]>>(4*(e%16)))&15 for e in range(ne)]; c=Fr(float(a[i*nl+q]))
        for (perm,A) in G:
            t=[0]*ne
            for e in range(ne): t[perm[e]]=s[e]
            t=tuple(t); v=c*(-1)**(sum(s[e] for e in A)%2); assert psi.get(t,v)==v; psi[t]=v
    X=lambda x: arb(fmpq(x.numerator,x.denominator)); el=lambda s: Fr(sum(w[e]*s[e]*(s[e]+2) for e in range(ne)),8)
    N=sum(v*v for v in psi.values()); Dn=sum(v*v*el(s) for s,v in psi.items()); Wv={}; cache={}
    for s,v in psi.items():
        if v:
            for t,sg,r in moves(s,F):
                if r not in cache: cache[r]=X(r).sqrt()
                Wv[t]=Wv.get(t,arb(0))+cache[r]*X(sg*v)
    W=sum((Wv.get(s,arb(0))*X(v) for s,v in psi.items()),arb(0))
    r=[l.split() for l in open(D+'energies/%s.txt'%name) if l.startswith('RIG %d '%j)][0]; h=[float.fromhex(x) for x in r[4:12]]; c=Fr(h[7]); lam=Fr(j,int(r[2]))
    V=arb(0)
    for s in set(psi)|set(Wv): y=X((el(s)+2*nf*lam-c)*psi.get(s,Fr(0)))-X(lam)*Wv.get(s,arb(0)); V+=y*y
    inI=lambda x,n,h: (x>=X(-Fr(n))) and (x<=X(Fr(h)))
    ok=[inI(X(N),h[0],h[1]),inI(X(Dn),h[2],h[3]),inI(W,h[4],h[5]),bool(V<=X(Fr(h[6])))]
    print(name,'lambda=%d/80'%j,'configurations',len(psi),'with shell',len(set(psi)|set(Wv)),'N,D,W inside, V below bound:',ok,'widths %.1e %.1e %.1e'%(h[0]+h[1],h[2]+h[3],h[4]+h[5]),'V/bound',(V/X(Fr(h[6]))).str(6),flush=True); assert all(ok)
if __name__=='__main__':
    for n,j in zip(sys.argv[1::2],sys.argv[2::2]): run(n,int(j))
