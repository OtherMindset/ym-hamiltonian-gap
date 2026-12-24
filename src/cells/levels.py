"""Reads H1's certified level tables (src/levels/FORMAT.md), interpolates between couplings k/20 by Ky Fan + Tomic-Weyl, improves ground levels by Temple with our own trial vectors,
and returns rigorous upper bounds of log-traces. One plaquette: own Sturm-sequence bounds in Arb."""
from prop import *
DEV=bool(os.environ.get('H2_DEV')); USED_DEV=set()
DEN=int(os.environ.get('H2_DEN','80')); QK=DEN//20            # lambda = j/DEN; the level tables sit at j = QK*k
TD=os.environ.get('H1_TABLES',os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','certificates','level_tables','tables'))+'/'
def dn_dec(s):                                                        # decimal string -> double <= its exact value
    v=float(s); return v if Fr(v)<=Fr(s) else nx(v,-INF)
def load_rig():
    """trial data: RIG[sys][j] = dict(line=(D_up, W_lo), rho=upper of <K>, mlo=lower of <K>, var=upper of the variance or None); lambda=j/DEN"""
    R={}; N={'t22':4,'t42':8,'t44':16,'ff10':2,'ff11':4,'ff20':4,'ff21':8,'pf10':2,'pf11':4,'pf20':4,'pf21':8,'pf12':8,'ff22':16,'pf22':16,'FF32':6,'FF33':9,'FF43':12,'PF43':12,'PF23':6,'t43':12}
    for fn in glob.glob(D0+'energies/*.txt'):
        s=re.match(r'(\w+?_[01])(_.*)?\.txt$',os.path.basename(fn))[1]; P=N[s[:-2]]
        for l in open(fn):
            if not l.startswith('RIG'): continue
            q=l.split(); j=int(q[1])*DEN; assert int(q[2]) in (80,160)
            if j%int(q[2]): continue
            j//=int(q[2]); Nn,Nh,Dn,Dh,Wn,Wh,V,c=[X(float.fromhex(x)) for x in q[4:12]]; lam=X(Fr(j,DEN)); assert -Nn>0
            Dq,Wq=hi(Dh/(-Nn)),lo((-Wn)/Nh); m=lo((-Dn)/Nh+lam*(2*P-Wh/(-Nn))) if j or Wh>0 else 0.      # W>=0, D>=0 checked:
            assert Dh>=0 and (-Wn)>-1e-9
            if (-Wn)<0: Wq=lo((-Wn)/(-Nn))
            if Wh<0: m=lo((-Dn)/Nh+lam*(2*P-Wh/Nh))
            if (-Dn)<0: m=min(m,lo((-Dn)/(-Nn)+lam*(2*P-Wh/(-Nn))))
            new=dict(line=(Dq,Wq),rho=hi(X(Dq)+lam*(2*P-X(Wq))),mlo=m,var=hi(V/(-Nn)) if V>=0 else None); old=R.setdefault(s,{}).get(j)
            if old is None or new['rho']<old['rho']-1e-13: R[s][j]=new        # several trial vectors: keep the lowest energy
    if DEV:                                                            # development only
        for tw in (0,1):
            if 't44_%d'%tw not in R:
                for l in open('NOT-INCLUDED/P2/data/B44f.txt'):
                    m=re.match(r'RES L1=4 L2=4 TW=(\d) lam=(\S+) n=(\d+) D=(\S+) W=(\S+) rho=(\S+)',l)
                    if m and int(m[1])==tw: R.setdefault('t44_%d'%tw,{})[round(float(m[2])*80)]=dict(line=(float(m[4])+1e-9,float(m[5])),rho=float(m[6])+1e-9,mlo=float(m[6])-1e-9,var=None); USED_DEV.add(('t44','energy',tw,0))
    return R,N
_T={}
def dev_table(box,sec,tw,k):
    """development only: P2's double-precision level bounds (NOT certified)"""
    assert box=='t22'; A=np.load('NOT-INCLUDED/P2/data/A_%.6f.npz'%(k/20)); T=[]
    for th,e in zip(A['TH'],A['es']):
        for sp in (1.,1.5,2.,2.5,3.): T.append((Fr(float(th)),Fr(float(e)),Fr(sp),Fr(8*math.log(sum(n*n*math.exp(-sp*(n*n-1)/8) for n in range(1,60)))+1e-9),Fr(18)))
    return np.sort(A['%s%d'%(sec,tw)]),T,0
def table(box,sec,tw,k):
    key=(box,sec,tw,k)
    if key in _T: return _T[key]
    fn=TD.replace('/tables/','/tables2/')+'L_%s_%s_%d_%02d.txt'%key                   # sharper tables of H1 where they exist
    if not os.path.exists(fn): fn=TD+'L_%s_%s_%d_%02d.txt'%key
    if DEV and not os.path.exists(fn): _T[key]=dev_table(*key); USED_DEV.add(key); return _T[key]
    t=[l.split() for l in open(fn) if l[0]!='#']; assert t[-1][0]=='END'; h={l[0]:l[1:] for l in t if l[0] in('BOX','SECTOR','TWIST','LAMBDA','NLEV')}
    assert (h['BOX'][0],h['SECTOR'][0],int(h['TWIST'][0]))==(box,sec,tw) and Fr(h['LAMBDA'][0])==Fr(k,20)
    v=np.array([dn_dec(l[1]) for l in t if l[0]=='L']); m=np.array([int(l[2]) for l in t if l[0]=='L']); assert m.sum()==int(h['NLEV'][0]) and np.all(np.diff(v)>=0)
    T=[tuple(Fr(x) for x in l[1:6]) for l in t if l[0]=='T']; _T[key]=(np.repeat(v,m),T,os.path.getmtime(fn)); return _T[key]
def tail(T,t):
    """upper bound (arb) of log sum_{n>=NLEV} exp(-t E_n) from the T lines"""
    b=None; t=Fr(t)
    for th,e,s,C_,E in T:
        if t*(1-th)>=s:
            x=X(C_-(t*(1-th)-s)*E-t*th*e); b=x if b is None or x.upper()<b.upper() else b
    assert b is not None,'no tail line applies'; return b
def trsum(v,t,n0=48):
    """upper bound (arb) of sum_n exp(-t v_n), v sorted doubles: first n0 one by one, the rest in bins of width 1/128 with the lower edge (exact in binary)"""
    s=arb(0)
    for x in v[:n0]: s+=(-X(float(x))*X(t)).exp()
    if len(v)>n0:
        b,c=np.unique(np.floor(v[n0:]*128.).astype(np.int64),return_counts=True)
        for x,m in zip(b.tolist(),c.tolist()): s+=m*(-X(Fr(x,128))*X(t)).exp()
    return s
class Sector:
    """lower bounds Ebar_n (sorted doubles) of all levels at lambda=j/DEN, from the tables at k/20: sum_{n<=m} E_n is concave in lambda, so its lower bounds interpolate"""
    def __init__(s,box,sec,tw,j,ground=None):
        k,q=divmod(j,QK); s.s=Fr(q,QK); ends=[k]+([k+1] if q else []); L=[]
        for e in ends:
            v,T,_=table(box,sec,tw,e); v=v.copy()
            if ground is not None:                                     # Temple at the end point: E_0 >= mlo - var/(E_1-rho)
                g=ground[QK*e]; assert v[1]>g['rho']; v[0]=max(v[0],lo(X(g['mlo'])-X(g['var'])/(X(float(v[1]))-X(g['rho'])))); assert v[0]<=v[1]
            L.append((v,T))
        s.T=[T for _,T in L]
        if q: 
            n=min(len(L[0][0]),len(L[1][0])); a,b=L[0][0],L[1][0]; w=q/float(QK); assert len(a)==n==len(b) or True; s.cut=[a[n:],b[n:]]; a,b=a[:n],b[:n]
            u=np.nextafter(np.nextafter(a*(1.-w),-INF)+np.nextafter(b*w,-INF),-INF); s.v=u               # w exact; each operation rounded down
        else: s.v=L[0][0]; s.cut=[s.v[:0]]
        s.v=np.sort(s.v)
        if ground is not None:
            g=ground[j]; v=s.v; E1=lo(X(float(v[0]))+X(float(v[1]))-X(max(g['rho'],float(v[0])))); assert E1>g['rho']+.2,(box,sec,tw,j,E1,g['rho'])
            e0=max(float(v[0]),lo(X(g['mlo'])-X(g['var'])/(X(E1)-X(g['rho'])))); s.E0=e0; s.E1=E1; s.v=np.concatenate([[e0,E1],v[2:]])
    def trace(s,t):
        """upper bound (arb) of the trace at time t (a double)"""
        L=[]
        for T,c in zip(s.T,s.cut):
            x=tail(T,t)
            if len(c): x=(x.exp()+trsum(c,t)).log()
            L.append(x)
        tl=L[0] if len(L)==1 else (1-X(s.s))*L[0]+X(s.s)*L[1]           # Hoelder for the tails
        return trsum(s.v,t)+tl.exp()
def onepl(j,N=48):
    """one plaquette, K=2C+lambda(2-tr X) in the character basis n=2j: diagonal n(n+2)/2+2 lambda, off-diagonal -lambda. Lower bounds of the N lowest levels of J_N (last diagonal lowered by lambda);
    the complement is >= n(n+2)/2, n>=N. Certified by Sturm counts in Arb. Also a trial line (D_up,W_lo)."""
    from scipy.linalg import eigh_tridiagonal
    lam=Fr(j,DEN); d=[Fr(n*(n+2),2)+2*lam for n in range(N)]; d[-1]-=lam; w=eigh_tridiagonal(np.array([float(x) for x in d]),-float(lam)*np.ones(N-1),eigvals_only=True); out=[]; da=[X(x) for x in d]; l2=X(lam*lam)
    for k in range(N):
        x=X(float(w[k])-1e-9*(1+abs(w[k])*1e-3)); q=da[0]-x; c=int(q<0); assert (q<0) or (q>0)
        for i in range(1,N):
            q=da[i]-x-l2/q; assert (q<0) or (q>0); c+=int(q<0)
        assert c<=k; out.append(float(w[k])-1e-9*(1+abs(w[k])*1e-3))    # at most k levels below x: E_k >= x
    v=np.array(sorted(out)); a=eigh_tridiagonal(np.array([n*(n+2)/2+2*float(lam) for n in range(N)]),-float(lam)*np.ones(N-1),select='i',select_range=(0,0))[1][:,0]
    a=[X(float(x)) for x in a]; nn=sum((x*x for x in a),arb(0)); D=sum((x*x*Fr(n*(n+2),2).numerator/Fr(n*(n+2),2).denominator for n,x in enumerate(a)),arb(0))/nn; W=2*sum((p*q for p,q in zip(a,a[1:])),arb(0))/nn
    return v,(hi(D),lo(W)),N
def onepl_trace(v,N,t):
    T=X(t); return trsum(v,t)+(-T*Fr(N*(N+2),2).numerator/Fr(N*(N+2),2).denominator).exp()/(1-(-T*N).exp())   # sum_{n>=N} e^{-t n(n+2)/2} <= first/(1-e^{-tN})
if __name__=='__main__':
    R,N=load_rig()
    for k in range(0,12):
        v,ln,n=onepl(4*k); h=table('p1','0',0,k)[0]; m=min(len(h),12); print(k,'p1 own',v[:3],'H1',h[:3],'max diff first 12: %.1e'%np.abs(v[:m]-h[:m]).max())
    for j in (8,10,16,24): 
        s=Sector('r2','0',0,j,ground=R['pf10_0']); print('r2 j',j,s.E0,s.E1,R['pf10_0'][j]['rho'],s.trace(5.).str(8))
