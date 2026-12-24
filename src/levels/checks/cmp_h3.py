"""exact comparison of my integer tables (sign, N/D) with H3's proved formula (refgen.py, signs with orientation, conjugated by D_X)"""
import sys,numpy as np; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','matrix_elements'))
import gen, refgen
def run(name,E8,sec,L,mp,facemap):
    b=gen.Block(name,E8,sec); g=refgen.lattice(*L); XS=g.sign_set(); assert XS is not None; assert g.nf==b.N
    col=np.array([mp(n) for n in g.names]); S=b.S[:,col].astype(np.int64)                       # my states in H3's label order
    # completeness against H3's own enumeration
    if E8<=56:
        B=refgen.basis(g,E8); B=np.array(B); w=np.array(g.w); fl=np.ones(len(B),bool)
        inv={}; [inv.setdefault(c,i) for i,c in enumerate(col)]
        for c,s in zip(b.g.cuts,sec or ()): fl&=sum(B[:,inv[x]] for x in c)%2==s
        assert set(map(tuple,B[fl]))==set(map(tuple,S)); nb=int(fl.sum())
    else: nb=None
    T=np.concatenate([b.S,b.QS]); keyT={bytes(r):i for i,r in enumerate(T[:,col].astype(np.int64))}
    mine={}
    for Z,off in ((b.W,None),(b.X,b.n)):
        for r,c,f,s,N,D in Z.T.tolist():
            if off is None: mine[c,r,f]=(s,N,D)          # W: column c -> row r
            else: mine[r,c+off,f]=(s,N,D)                # X: source r (row) -> shell state c
    cnt=0; par=lambda A: (-1)**(A[:,XS].sum(1)%2) if XS else np.ones(len(A),int)
    for p in range(g.nf):
        f=facemap(g.plaq[p])
        for d,sg,num,den in g.apply_array(p,S):
            nz=np.nonzero(num)[0]; Y=S[nz]+d; sgn=sg*par(S[nz])*par(Y); h=np.gcd(num[nz],den[nz])
            for i,y,s,N,D in zip(nz.tolist(),Y,sgn.tolist(),(num[nz]//h).tolist(),(den[nz]//h).tolist()):
                t=mine.pop((i,keyT[y.tobytes()],f)); assert t==(s,N,D),(t,s,N,D); cnt+=1
    assert not mine; print(name,sec,'8eps<=',E8,'states',b.n,'(H3 enumeration: %s)'%nb,'entries equal exactly:',cnt,flush=True)
H=lambda x,y: 2*(x%2*2+y%2)
def t22(n): k,x,y=n; return {'H':H(x,y),'V':H(x,y)+1,'K':8+H(x,y)//2}[k]
def r2(n): k,x,y=n; return {'H':x%2+2*y,'V':4+x%2}[k]
def f21(n): k,x,y=n; return (0 if x==0 else 2) if k=='H' else x
for s,E in (((0,0),56),((0,1),52),((1,1),52),((0,0),88)): run('t22',E,s,(2,1,2,1),t22,lambda p:p[0]*2+p[1])
for s in ((0,),(1,)): run('r2',160,s,(2,1,1,0),r2,lambda p:p[0])
run('r2',56,(0,),(2,1,1,0),r2,lambda p:p[0]); run('ff10',320,None,(2,0,1,0),f21,lambda p:p[0]); run('ff10',640,None,(2,0,1,0),f21,lambda p:p[0])
