"""H1 driver: certified level tables.  usage: run.py box ks [sector ...]     (lambda = k/20)
Exact rational arithmetic (fmpq / Fraction) for e*, theta, mu, energies, thresholds, multiplicities; ver.c (directed rounding) for the eigenvalue
enclosure; numpy/LAPACK only proposes V, Lambda and trial vectors."""
import os; os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import sys,time,math,itertools,struct,subprocess,tempfile,json,numpy as np,scipy.sparse as sp; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from flint import fmpq,arb,ctx
from scipy.linalg import eigh,eigh_tridiagonal
from gen import *
HERE=os.environ.get('H1_WORK',os.path.dirname(os.path.abspath(__file__)))+'/'; TAB=os.environ.get('H1_TAB',HERE+'tables/'); os.makedirs(TAB,exist_ok=True); os.makedirs(HERE+'data',exist_ok=True)
Q12=10**12
def dn12(v): return Fr(math.floor(v*Q12),Q12)
def up12(v): return Fr(math.ceil(v*Q12),Q12)
def dec(v,nd=12):
    v=Fr(v); n=v*10**nd; assert n.denominator==1; n=int(n); s='-' if n<0 else ''; n=abs(n); return f'{s}{n//10**nd}.{n%10**nd:0{nd}d}'
def dlo(v):      # largest-type double <= v (exact check)
    d=float(v)
    while Fr(d)>v: d=math.nextafter(d,-math.inf)
    return d
def dhi(v):
    d=float(v)
    while Fr(d)<v: d=math.nextafter(d,math.inf)
    return d
fq=lambda v: fmpq(Fr(v).numerator,Fr(v).denominator)
def neg_count(diag,off2,r):
    """number of negative pivots of the tridiagonal matrix diag - r (squared off-diagonal off2), exact rationals; None if a pivot vanishes"""
    p=None; c=0
    for d in diag:
        p=fq(d)-fq(r)-(fq(off2)/p if p is not None else 0)
        if p==0: return None
        c+= p<0
    return c
def one_diag(x,N):
    """one plaquette 2C + x(2-tr X), characters n=0..N-1 (j=n/2), decoupled from the rest by lowering the last diagonal entry by x"""
    d=[Fr(n*(n+2),2)+2*x for n in range(N)]; d[-1]-=x; return d
def e1_low(x,N=160):
    """rational r with r <= inf spec(2C+x(2-tr X)): all pivots of J_N - r positive (exact); the decoupled rest is >= N(N+2)/2 (Gershgorin)"""
    if x==0: return Fr(0)
    d=one_diag(x,N); f=np.array([float(y) for y in d]); w=eigh_tridiagonal(f,-float(x)*np.ones(N-1),select='i',select_range=(0,0),eigvals_only=True)[0]
    r=dn12(Fr(w)-Fr(1,10**11)); assert neg_count(d,x*x,r)==0 and Fr(N*(N+2),2)>r; return r
TH=[Fr(n,100) for n in (0,1,2,3,4,5,6,8,10,12,15,18,22,26,30,35,40,50,60,70,80,90)]
_es={}
def estar(lam,N):
    """e*(theta): K >= (1-theta) D + theta e*, e* = N/2 E0(2 lam/theta)"""
    if (lam,N) not in _es: _es[lam,N]=[Fr(0) if th==0 else dn12(Fr(N,2)*e1_low(2*lam/th)) for th in TH]
    return _es[lam,N]
def trace_const(s,links):
    """upper bound (decimal) of links*log sum_{n>=1} n^2 exp(-s(n^2-1)/8)"""
    ctx.prec=100; S=arb(0); M=80
    for n in range(1,M): S+=n*n*(-(arb(s.numerator)/s.denominator)*(n*n-1)/8).exp()
    S+=arb(10)**-30; assert s>=1        # n>=80: n^2 exp(-(n^2-1)/8) summed < 1e-300
    v=(S.log()*links).upper(); return up12(Fr(*map(int,v.fmpq().__repr__()[5:-1].split(',')))) if False else up12(arb_to_fr(v))
def arb_to_fr(v): m,e=v.man_exp(); m,e=int(m),int(e); return Fr(m)*Fr(2)**e
def T_lines(lam,N,links,E):
    es=estar(lam,N) if lam>0 else [Fr(0)]*len(TH)
    return [(th,e,s,trace_const(s,links),E) for th,e in zip(TH,es) for s in (Fr(1),Fr(3,2),Fr(2),Fr(5,2),Fr(3)) if lam>0 or th==0]
def write(box,sec,tw,k,levels,T,R=(),note=()):
    fn=f'L_{box}_{sec}_{tw}_{k:02d}.txt'; n=sum(m for _,m in levels)
    assert all(a[0]<=b[0] for a,b in zip(levels,levels[1:]))
    with open(TAB+'.'+fn,'w') as f:
        print('# certified lower bounds for all levels; format: FORMAT.md; session H1',file=f)
        for x in note: print('#',x,file=f)
        print('BOX',box,file=f);print('SECTOR',sec,file=f);print('TWIST',tw,file=f);print('LAMBDA',Fr(k,20),file=f);print('NLEV',n,file=f)
        for v,m in levels: print('L',dec(v),m,file=f)
        for t in T: print('T',*[dec(x) for x in t],file=f)
        for r in R: print('R',*r,file=f)
        print('END',file=f)
    os.rename(TAB+'.'+fn,TAB+fn)
def core(mode,n,nq,c,lam,eP,dl,dh,W,X,w,V):
    m=V.shape[1]; d=tempfile.mkdtemp(prefix='h1_',dir='/dev/shm' if os.path.isdir('/dev/shm') else None); a,b=d+'/i',d+'/o'
    with open(a,'wb') as f:
        f.write(struct.pack('<6q',n,nq,m,len(W[0]),len(X[0]),mode)); f.write(struct.pack('<6d',dlo(c),dhi(c),dlo(lam),dhi(lam),dlo(lam*lam),dhi(lam*lam)))
        for x in (eP,dl,dh): f.write(np.asarray(x,'<f8').tobytes())
        for Z in (W,X): f.write(Z[0].astype('<i8').tobytes());f.write(Z[1].astype('<i8').tobytes());f.write(Z[2].astype('<f8').tobytes());f.write(Z[3].astype('<f8').tobytes())
        f.write(np.asarray(w,'<f8').tobytes()); f.write(np.ascontiguousarray(V,'<f8').tobytes())
    r=subprocess.run([HERE+'ver',a,b]); assert r.returncode==0,r.returncode; o=np.fromfile(b,'<f8'); os.remove(a);os.remove(b);os.rmdir(d); return o
def ents(Z,lo,hi,ix,tw):
    """signed interval entries (row,col,lo,hi) with the sign of plaquette 0 reversed if tw"""
    s=np.where((Z[2]==0)&(tw==1),-Z[3],Z[3]); a,b=lo[ix],hi[ix]; return Z[0],Z[1],np.where(s>0,a,-b),np.where(s>0,b,-a)
def merge(Z,shape): return sp.csr_matrix(((Z[2]+Z[3])/2,(Z[0],Z[1])),shape=shape)
CUT={('t22','00'):56,('t22','01'):int(os.environ.get('H1_CUT','52')),('t22','11'):int(os.environ.get('H1_CUT','52')),('r2','0'):160,('r2','1'):160,('ff10','0'):320}
ELIST={'t22':144,'r2':320,'ff10':640}; LINKS=dict(t22=8,r2=6,ff10=7)
def eps_list(box,sec):
    """exact electric energies (8 eps, multiplicity) up to ELIST, from the independent count, compared with the enumerated basis"""
    fn=HERE+f'data/eps_{box}.json'
    if not os.path.exists(fn):
        E=ELIST[box]; c=count_t22(E) if box=='t22' else count_small(box,E); out={}
        for s in c:
            d={i:int(v) for i,v in (enumerate(c[s]) if box=='t22' else sorted(c[s].items())) if v}
            _,e=basis(BOX[box](),E,s); b=np.bincount(e,minlength=E+1); assert {i:int(v) for i,v in enumerate(b) if v}==d,('count',box,s)
            out[''.join(map(str,s)) or '0']=sorted(d.items())
        json.dump(out,open(fn,'w'))
    return [tuple(x) for x in json.load(open(fn))[sec]]
def trial(box,sec,tw,lam,E8,x=None,it=300):
    """certified Rayleigh quotient (upper bound) and variance of a trial vector on {8 eps <= E8}"""
    key=(box,sec,E8)
    if key not in trial.c:
        b=Block(box,E8,tuple(int(z) for z in sec) if box!='ff10' else None); trial.c[key]=(b,)+value_table(b.W,b.X)
    b,lo,hi,(iw,ix)=trial.c[key]; W=ents(b.W,lo,hi,iw,tw); X=ents(b.X,lo,hi,ix,tw); l=float(lam); A=merge(W,(b.n,b.n)); dg=b.e8/8+2*l*b.N
    H=lambda v: dg*v-l*(A@v); x=np.exp(-2*b.e8/8) if x is None or len(x)!=b.n else x.copy(); x/=np.linalg.norm(x); p=None
    for _ in range(it):
        hx=H(x); r=x@hx; g=hx-r*x
        if np.linalg.norm(g)<1e-13: break
        w=g/np.maximum(dg-r,.5); B=np.linalg.qr(np.array([x,w]+([p] if p is not None else [])).T)[0]; y=np.linalg.eigh(B.T@np.array([H(z) for z in B.T]).T)[1][:,0]; z=B@y; p=z-(z@x)*x; x=z/np.linalg.norm(z)
        if np.linalg.norm(p)<1e-15: break
    r=float(x@H(x)/(x@x)); o=core(1,b.n,b.nq,2*lam*b.N,lam,b.e8/8,np.ones(b.nq),np.ones(b.nq),W,X,[r],x[:,None])
    ri,xs,n1,n2=[Fr(z) for z in o]                     # residual^2 about r inside P, outside P, norm^2 in [n1,n2]
    # mean m = <x,Kx>/<x,x>:  |m-r| <= |<x,(K-r)x>|/|x|^2 <= sqrt(ri)/sqrt(n1)  (shell part is orthogonal to x);  Var about m <= (ri+xs)/n1
    e=math.sqrt(float(ri/n1))*(1+1e-9)+1e-300; assert Fr(e)**2>=ri/n1; rho=up12(Fr(r)+Fr(e)); var=(ri+xs)/n1; vs=f'{math.ceil(var*10**20)}'; vs=dec(Fr(math.ceil(var*10**20),10**20),20)
    return dec(rho),vs,x,b.n
trial.c={}
_blk={}; _xs={}; DM=dict(t22=tuple(Fr(x) for x in os.environ.get('H1_SHIFTS','1').split(',')),r2=(Fr(1),),ff10=(Fr(1),Fr(4),Fr(10),Fr(20)))
def block_levels(box,sec,tws,ks,log=print,trialE=None):
    E8=CUT[box,sec]; t0=time.time(); new=(box,sec) not in _blk
    if new: b=Block(box,E8,tuple(int(z) for z in sec) if box!='ff10' else None); _blk[box,sec]=(b,)+value_table(b.W,b.X)
    b,lo,hi,(iw,ix)=_blk[box,sec]
    eps=eps_list(box,sec); nP=sum(m for e,m in eps if e<=E8); assert nP==b.n; q0=min(e for e,m in eps if e>E8); qs=int(b.q8.min()); assert q0<=qs
    if new: log(box,sec,'dim P',b.n,'shell',b.nq,'min_Q eps',q0/8,'min shell eps',qs/8,'levels listed',sum(m for e,m in eps),round(time.time()-t0,1),flush=True)
    xs=_xs.setdefault((box,sec),{})
    for k in ks:
        lam=Fr(k,20)
        for tw in tws:
            t0=time.time(); T=T_lines(lam,b.N,LINKS[box],Fr(ELIST[box]+1,8))
            if k==0: write(box,sec,tw,k,[(Fr(e,8),m) for e,m in eps],T,note=['lambda = 0: exact levels of the electric energy']); continue
            es=estar(lam,b.N); val,i=max(((1-th)*Fr(qs,8)+th*e,-j) for j,(th,e) in enumerate(zip(TH,es))); i=-i; th,e=TH[i],es[i]; mu=val-DM[box][0]
            assert (1-th)*Fr(q0,8)+th*e>mu                                                  # K_QQ > mu on all of Q, not only on the shell
            uq,inv=np.unique(b.q8,return_inverse=True); W=ents(b.W,lo,hi,iw,tw); X=ents(b.X,lo,hi,ix,tw); l=float(lam); Xs=merge(X,(b.n,b.nq)); Wm=merge(W,(b.n,b.n)); B=None; info=[]
            for dm in DM[box]:                                       # every shift mu_j gives valid bounds min(nu_n,mu_j); keep the best for each n
                mj=val-dm; dv=[1/((1-th)*Fr(int(q),8)+th*e-mj) for q in uq]; assert min(dv)>0
                dl=np.array([dlo(v) for v in dv])[inv]; dh=np.array([dhi(v) for v in dv])[inv]
                M=(sp.diags(b.e8/8+2*l*b.N)-l*Wm-l*l*(Xs@sp.diags((dl+dh)/2)@Xs.T)).toarray(); M=(M+M.T)/2
                w,V=eigh(M,driver='evd'); t1=time.time(); o=core(0,b.n,b.nq,2*lam*b.N,lam,b.e8/8,dl,dh,W,X,w,V); rF,dF,eta=o[:3]; info.append((float(mj),rF,dF,eta))
                c_=[min(Fr(v),mj) for v in o[3:]]; B=c_ if B is None else [max(p,q) for p,q in zip(B,c_)]
            nu=B
            # assemble: E_n >= max( min(nu_n,mu) [n<dim P] or mu [n>=dim P], max_theta (1-theta) eps_n + theta e* )
            lev=[]; n=0
            for e8,m in eps:
                ge=max((1-t_)*Fr(e8,8)+t_*x for t_,x in zip(TH,es)); j=0
                while j<m:
                    if n<b.n and nu[n]<mu: v=max(nu[n],ge); c=1
                    else: v=max(mu,ge); c=m-j            # all later nu are >= mu or n>=dim P  (nu is non-decreasing)
                    v=dn12(v); 
                    if lev and lev[-1][0]==v: lev[-1][1]+=c
                    else: lev.append([v,c])
                    n+=c; j+=c
            assert n==sum(m for _,m in eps)
            R=[]
            if trialE:
                rho,var,xs[tw],nt=trial(box,sec,tw,lam,trialE,xs.get(tw)); R=[(rho,var)]
            write(box,sec,tw,k,lev,T,R,note=[f'cutoff 8 eps <= {E8}, dim P = {b.n}, theta = {th}, e* = {dec(e)}, mu = {dec(dn12(mu))}','shifts mu_j, ||MV-VL||_F, ||V^T V-1||_F, eigenvalue error: '+'; '.join('%.6f %.2e %.2e %.2e'%x for x in info)]+([f'trial vector on 8 eps <= {trialE}, {nt} states'] if trialE else []))
            below=sum(1 for v in nu if v<mu); log(box,sec,'tw',tw,'lam',lam,'E0>=',dec(lev[0][0]),'E1>=',dec(lev[1][0] if lev[0][1]==1 else lev[0][0]),'mu',round(float(mu),3),'levels<mu',below,'eta %.1e'%eta,'R',R,'t',round(t1-t0,1),round(time.time()-t1,1),flush=True)
def one_levels(ks,N=60,log=print):
    for k in ks:
        lam=Fr(k,20); E=Fr(N*(N+2),2); T=[]
        for s in (Fr(1,2),Fr(1),Fr(2),Fr(3)):
            S=sum((( -(arb(s.numerator)/s.denominator)*n*(n+2)/2).exp() for n in range(0,60)),arb(0))+arb(10)**-30; T.append((Fr(0),Fr(0),s,up12(arb_to_fr(S.log().upper())),E))
        if k==0: write('p1','0',0,k,[(Fr(n*(n+2),2),1) for n in range(N)],T,note=['lambda = 0: exact levels']); continue
        d=one_diag(lam,N); f=np.array([float(y) for y in d]); w=eigh_tridiagonal(f,-float(lam)*np.ones(N-1),eigvals_only=True); lev=[]
        for n,x in enumerate(w):
            r=dn12(Fr(float(x))-Fr(1,10**11)); c=neg_count(d,lam*lam,r); assert c is not None and c<=n; lev.append((r,1))     # at most n levels of J_N below r
        assert lev[-1][0]<E
        # trial: exact arithmetic with the rounded eigenvector
        w0,v=eigh_tridiagonal(f+np.r_[np.zeros(N-1),float(lam)],-float(lam)*np.ones(N-1),select='i',select_range=(0,0)); v=[Fr(round(float(z)*2**60),2**60) for z in v[:,0]]; d2=list(d); d2[-1]+=lam
        Kv=[d2[i]*v[i]-lam*((v[i-1] if i else 0)+(v[i+1] if i<N-1 else 0)) for i in range(N)]+[-lam*v[-1]]; nn=sum(z*z for z in v); m=sum(a*b_ for a,b_ in zip(Kv,v))/nn; var=sum(z*z for z in Kv)/nn-m*m
        R=[(dec(up12(m)),dec(Fr(math.ceil(var*10**20),10**20),20))]
        write('p1','0',0,k,lev,T,R,note=[f'{N} characters, last one decoupled; levels by exact Sturm counts']); log('p1','lam',lam,'E0>=',dec(lev[0][0]),'E1>=',dec(lev[1][0]),R,flush=True)
if __name__=='__main__':
    box=sys.argv[1]; a,z=(sys.argv[2].split('-')+[None])[:2]; ks=range(int(a),int(z if z else a)+1) if ',' not in a else None
    if box=='p1': one_levels(ks)
    elif box=='t22':
        for k in ([int(z) for z in a.split(',')] if ',' in a else ks):
            for s in (sys.argv[3:] or ['00','01','11']): block_levels('t22',s,(0,1),[k],trialE=88 if s=='00' and 'H1_CUT' not in os.environ else None)
    elif box=='r2':
        for s in ('0','1'): block_levels('r2',s,(0,),ks,trialE=320 if s=='0' else None)
    elif box=='ff10': block_levels('ff10','0',(0,),ks,trialE=640)
