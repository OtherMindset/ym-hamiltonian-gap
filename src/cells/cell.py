"""Certified lower bounds of the gap of K_lambda on all free rectangles, for every lambda in a cell [j/80,(j+1)/80].
usage: cell.py j0 j1 T1,T2,.. [nsub list]   -> cells/free_<j>.json . Set H2_DEV=1 to fall back on P2's uncertified 2x2 levels (marked in the output)."""
from levels import *; import time
TORI=bool(os.environ.get('H2_TORI'))                                  # tori only: no free boxes needed
CC,AT,AF=5,4,5                                                        # time scales 0..CC, torus engine up to side 2^(AT+1), free engine up to side 2^AF
RIG,NP=load_rig(); SMALL=['ff10','ff11','ff20','ff21','pf10','pf11','pf20','pf21','pf12','ff22','pf22']
def SM(*js): return [s for s in SMALL if all(j in RIG.get(s+'_0',{}) for j in js)]   # boxes with trial vectors at all these couplings
def E_of(line,P,lam): return X(line[0])+X(lam)*(2*P-X(line[1]))        # energy line, valid for EVERY lambda >= 0
@lru_cache(None)
def OP(j): return onepl(j)
@lru_cache(None)
def sec(box,s,tw,j):
    g={('t22','00',0):'t22_0',('t22','00',1):'t22_1',('r2','0',0):'pf10_0',('ff10','0',0):'ff10_0'}.get((box,s,tw)); return Sector(box,s,tw,j,ground=RIG[g] if g else None)
def ref(j): return (RIG['t44_0'][j]['rho']+RIG['t44_1'][j]['rho'])/32   # reference energy per plaquette, any double
def Zlow(Es,t,shift):
    """lower bound of log( (1/n) sum exp(-t E) ) + t*shift, n=len(Es)"""
    return lo((sum(((-X(t)*(e-shift)).exp() for e in Es),arb(0))/len(Es)).log())
def setbase(e,c,tr,yl):
    """tr[(sector,m)]: upper bounds (doubles) of normalised log traces of the 2x2 torus; yl[m]: lower bounds of the neutral ones"""
    n=(0,0,c); x={k:X(v).exp() for k,v in tr.items()}; l=(X(yl[0]).exp()+X(yl[1]).exp())/2; e.U[n]=hi(((x['00',0]+x['00',1])/2).log()); e.L[n]=lo(l.log())
    e.R[n,(0,0,1)]=min(1.,max(0.,max(hi((x['00',0]-X(yl[1]).exp())/2/l),hi((x['00',1]-X(yl[0]).exp())/2/l))))
    for (h,v) in ((0,1),(1,0),(1,1)):
        k='01' if h+v==1 else '11'; e.R[n,(v,h,0)]=min(1.,hi((x[k,0]+x[k,1])/2/l)); e.R[n,(v,h,1)]=min(1.,max(hi(x[k,0]/2/l),hi(x[k,1]/2/l)))
def temple42(e,T,j,r):
    """w(t)=2 Zhat-e^{-t E0(0)}-e^{-t E0(1)} bounds every excited level of both twist blocks of the 4x2 torus; Temple; then a better upper bound of Zhat"""
    g=[RIG['t42_0'][j],RIG['t42_1'][j]]; Nr=8*X(r); w={}; best=[-INF,-INF]
    for c in range(CC+1):
        t=T*2**c; U=e.U[1,0,c]
        if U==INF: w[c]=INF; continue
        x=hi(2*X(U).exp()-sum(((-X(t)*(X(q['rho'])-Nr)).exp() for q in g),arb(0))); w[c]=max(x,1e-300); E1=lo(Nr-X(w[c]).log()/t)
        for m in (0,1):
            if E1>g[m]['rho']+.05: best[m]=max(best[m],lo(X(g[m]['mlo'])-X(g[m]['var'])/(X(E1)-X(g[m]['rho']))))
    if min(best)==-INF: return
    for c in range(CC+1):
        t=T*2**c
        for c0 in range(c+1):
            if w[c0]<1e3:
                u=hi(((sum(((-X(t)*(X(b)-Nr)).exp() for b in best),arb(0))+X(w[c0])**(2**(c-c0)))/2).log())
                for n in ((1,0,c),(0,1,c)): e.U[n]=min(e.U[n],u)
def temple43(e,T,j,r,u43):
    """(E9) 4x3 torus. G=Zhat+Zhat[e_2]=(1/2)sum_m Tr(P_{v=0} e^{-tK(m)}), v = flux wound along the side to be changed. G(s)=Tr(P A_0^s), P commuting with A_0>=0:
    G(4x3)<=sqrt(G(4x2)G(4x4)), G(4x4)<=G(4x3)^(4/3); Zhat<=G<=Zhat(1+rho_{e_2}). 2G-sum_m e^{-t rho_m} bounds every excited level in G; Temple for both twists"""
    if not all(j in RIG.get('t43_%d'%m,{}) for m in (0,1)): return None
    g=[RIG['t43_%d'%m][j] for m in (0,1)]; Nr=12*X(r); U=[]; w=[]; b=[-INF,-INF]
    for c in range(CC+1):
        l=lambda n: hi((1+X(e.R[n,(0,1,0)])).log()); u=INF if INF in (e.U[1,0,c],e.U[1,1,c]) else su(.5*e.U[1,0,c],.5*l((1,0,c)),.5*e.U[1,1,c],.5*l((1,1,c))); u=min(u,u43[c]) if u43 else u; U.append(u); t=T*2**c
        if u==INF: w.append(INF); continue
        w.append(max(hi(2*X(u).exp()-sum(((-X(t)*(X(q['rho'])-Nr)).exp() for q in g),arb(0))),1e-300)); E1=lo(Nr-X(w[c]).log()/t)
        for m in (0,1):
            if E1>g[m]['rho']+.03: b[m]=max(b[m],lo(X(g[m]['mlo'])-X(g[m]['var'])/(X(E1)-X(g[m]['rho']))))
    for c in range(CC+1):
        if min(b)>-INF:
            for c0 in range(c+1):
                if w[c0]<1e3: U[c]=min(U[c],hi(((sum(((-X(T*2**c)*(X(z)-Nr)).exp() for z in b),arb(0))+X(w[c0])**(2**(c-c0)))/2).log()))
        if U[c]<INF: e.U[1,1,c]=min(e.U[1,1,c],hi(X(U[c])*4/3))
    return U
_pt={}
def torus_point(j,T):
    if (j,T) in _pt: return _pt[j,T]
    r=ref(j); lam=Fr(j,DEN); e=Eng(AT,CC); tr={}
    for c in range(CC+1):
        t=T*2**c; tr[c]={(k,m):hi(sec('t22',k,m,j).trace(t).log()+X(t)*4*X(r)) for k in ('00','01','11') for m in (0,1)}
        setbase(e,c,tr[c],[lo(-X(t)*(X(RIG['t22_%d'%m][j]['rho'])-4*X(r))) for m in (0,1)])
        e.L[1,0,c]=e.L[0,1,c]=Zlow([X(RIG['t42_%d'%m][j]['rho']) for m in (0,1)],t,8*X(r)); e.L[1,1,c]=Zlow([X(RIG['t44_%d'%m][j]['rho']) for m in (0,1)],t,16*X(r))
    u43=None
    for it in range(4): e.run(); temple42(e,T,j,r); u43=temple43(e,T,j,r,u43)
    e.run(); e.u43=u43; _pt[j,T]=(r,{n:e.U[n] for n in e.box if n[0]<=1 and n[1]<=1},tr,e); return _pt[j,T]
def pp_in(F,e):
    """ordinary traces on tori from the centre-averaged ones: 0 <= log Z - log Zhat <= log(1+sum rho_f)"""
    for (a,b,c) in e.box:
        k=('pp',a+1,b+1,c)
        if k in F.K:
            lr=e.LR((a,b,c)); F.U[k]=su(e.U[a,b,c],lr); F.L[k]=e.L[a,b,c]
            for i in range(3): F.D[k,i]=max(su(e.D[(a,b,c),i],2*lr),0.) if e.D[(a,b,c),i]<INF else INF
def keysof(s): Y,a,b=s[:2],int(s[2]),int(s[3]); return [(Y,a,b)]+([(Y,b,a)] if Y=='ff' and a!=b else [])
def templeF(F,T,j,r,s):
    """same for one free or cylindrical box: w(t)=sum_{n>=1} e^{-t E_n} <= e^U - e^{-t rho}"""
    g=RIG[s+'_0'][j]; Nr=NP[s]*X(r); K=keysof(s); w={}; b=-INF
    for c in range(CC+1):
        t=T*2**c; U=min(F.U[k+(c,)] for k in K)
        if U==INF: w[c]=INF; continue
        w[c]=max(hi(X(U).exp()-(-X(t)*(X(g['rho'])-Nr)).exp()),1e-300); E1=lo(Nr-X(w[c]).log()/t)
        if E1>g['rho']+.03: b=max(b,lo(X(g['mlo'])-X(g['var'])/(X(E1)-X(g['rho']))))
    if b==-INF: return
    for c in range(CC+1):
        t=T*2**c
        for c0 in range(c+1):
            if w[c0]<1e3:
                u=hi(((-X(t)*(X(b)-Nr)).exp()+X(w[c0])**(2**(c-c0))).log())
                for k in K: F.U[k+(c,)]=min(F.U[k+(c,)],u)
ODD=['FF32','FF33','PF43','PF23']
def has(*js): return all(j in RIG.get(s+'_0',{}) for s in ODD for j in js)
def convexL(F,low,U32,U23):
    """(F5) log Z is convex in a free length at integer lengths: F(4)>=2F(3)-F(2). low[s][c]: lower bounds of the odd boxes from trial vectors; U32,U23: upper bounds of free 3x2 and ring 2 x width 3 (unused: 0)"""
    for c in range(CC+1):
        l34=sd(2*low['FF33'][c],-U32[c])                                          # 3x4 from 3x3 and 3x2
        k=('ff',2,2,c); F.L[k]=max(F.L[k],sd(2*l34,-min(F.U['ff',2,1,c],F.U['ff',1,2,c])))            # 4x4 from 3x4 and 2x4
        k=('pf',2,2,c); F.L[k]=max(F.L[k],sd(2*low['PF43'][c],-F.U['pf',2,1,c]))                      # ring 4 x width 4 from widths 3 and 2
        k=('pf',1,2,c); F.L[k]=max(F.L[k],sd(2*low['PF23'][c],-F.U['pf',1,1,c]))                      # ring 2 x width 4
def oddU(F,T,j,r):
    """upper bounds of the free 3x2 box at a grid coupling: chord F(3)<=(F(2)+F(4))/2, then Temple as for the other boxes"""
    g=RIG['FF32_0'][j]; Nr=6*X(r); U=[su(.5*F.U['ff',1,1,c],.5*min(F.U['ff',2,1,c],F.U['ff',1,2,c])) for c in range(CC+1)]; w=[]; b=-INF
    for c in range(CC+1):
        t=T*2**c; w.append(max(hi(X(U[c]).exp()-(-X(t)*(X(g['rho'])-Nr)).exp()),1e-300)); E1=lo(Nr-X(w[c]).log()/t)
        if E1>g['rho']+.03: b=max(b,lo(X(g['mlo'])-X(g['var'])/(X(E1)-X(g['rho']))))
    if b>-INF:
        for c in range(CC+1):
            for c0 in range(c+1):
                if w[c0]<1e3: U[c]=min(U[c],hi(((-X(T*2**c)*(X(b)-Nr)).exp()+X(w[c0])**(2**(c-c0))).log()))
    return U
_fp={}
def free_point(j,T):
    if (j,T) in _fp: return _fp[j,T]
    r,_,_,e=torus_point(j,T); lam=Fr(j,DEN); F=Free(4,CC); pp_in(F,e); v,ln,n=OP(j); s0,s1,s2=sec('r2','0',0,j),sec('r2','1',0,j),sec('ff10','0',0,j); e1=E_of(ln,1,lam)
    for c in range(CC+1):
        t=T*2**c; F.U['ff',0,0,c]=hi(onepl_trace(v,n,t).log()+X(t)*X(r)); F.L['ff',0,0,c]=lo(-X(t)*(e1-X(r))); F.U['pf',1,0,c]=hi((s0.trace(t)+s1.trace(t)).log()+2*X(t)*X(r)); F.U['ff',1,0,c]=F.U['ff',0,1,c]=hi(s2.trace(t).log()+2*X(t)*X(r))
        for s in SM(j):
            for k in keysof(s): F.L[k+(c,)]=lo(-X(t)*(X(RIG[s+'_0'][j]['rho'])-NP[s]*X(r)))
    for it in range(4):
        F.run()
        for s in SM(j):
            if s not in ('pf10','ff10') and RIG[s+'_0'][j]['var'] is not None: templeF(F,T,j,r,s)
    F.run(); U32=None
    if has(j):
        U32=oddU(F,T,j,r); lw={s:[lo(-X(T*2**c)*(X(RIG[s+'_0'][j]['rho'])-NP[s]*X(r))) for c in range(CC+1)] for s in ODD}
        for it in range(2): convexL(F,lw,U32,None); F.run(); U32=[min(a,b) for a,b in zip(U32,oddU(F,T,j,r))]
        for s in SM(j):
            if s not in ('pf10','ff10') and RIG[s+'_0'][j]['var'] is not None: templeF(F,T,j,r,s)
        F.run()
    _fp[j,T]=({k:F.U[k] for k in F.keys if k[0]!='pp' and k[1]+k[2]<=3},U32); return _fp[j,T]
def pieces(j,T,nsub,ends=None):
    """certified bounds of the six families on each of nsub subcells of [j/80,(j+1)/80]"""
    ra,Ua,ta,ea=torus_point(j,T); rb,Ub,tb,eb=torus_point(j+1,T); (fa,oa),(fb,ob)=((None,None),)*2 if TORI else (free_point(j,T),free_point(j+1,T)); la,lb=Fr(j,DEN),Fr(j+1,DEN); out=[]
    for i in range(nsub):
        xs=[la+(lb-la)*Fr(i,nsub),la+(lb-la)*Fr(i+1,nsub)]; mid=(xs[0]+xs[1])/2; th=[(x-la)/(lb-la) for x in xs]; r=[(1-X(q))*X(ra)+X(q)*X(rb) for q in th]     # r(lambda) affine on the cell
        ch=lambda a,b: INF if INF in (a,b) else max(hi((1-X(q))*X(a)+X(q)*X(b)) for q in th)          # chord of a convex function, maximal at an end of the subcell
        def low(s,t):                                                                                 # tangent line of a fixed trial vector: affine in lambda, minimal at an end
            P=1 if s=='p1' else NP[s[:-2]]; L=[OP(q)[1] for q in (j,j+1)] if s=='p1' else [RIG[s][q]['line'] for q in (j,j+1)]; ln=min(L,key=lambda z:z[0]+float(mid)*(2*P-z[1]))
            return min(lo(-X(t)*(E_of(ln,P,x)-P*q)) for x,q in zip(xs,r))
        e=Eng(AT,CC)
        for c in range(CC+1):
            t=T*2**c; setbase(e,c,{k:ch(ta[c][k],tb[c][k]) for k in ta[c]},[low('t22_%d'%m,t) for m in (0,1)])
            for s,ns in (('t42',((1,0),(0,1))),('t44',((1,1),))):
                l=lo(((X(low(s+'_0',t)).exp()+X(low(s+'_1',t)).exp())/2).log())
                for n in ns: e.L[n+(c,)]=l
        for n in Ua: e.U[n]=min(e.U[n],ch(Ua[n],Ub[n]))
        e.run()
        if TORI: out.append(({(a,c):e.Delta((a,a,c)) for a in range(1,AT) for c in range(CC-1)},{})); continue
        F=Free(AF,CC); pp_in(F,e)
        for c in range(CC+1):
            t=T*2**c; F.L['ff',0,0,c]=max(F.L['ff',0,0,c],low('p1',t))
            for s in SM(j,j+1):
                l=low(s+'_0',t)
                for k in keysof(s): F.L[k+(c,)]=max(F.L[k+(c,)],l)
        for k in fa: F.U[k]=min(F.U[k],ch(fa[k],fb[k]))
        if has(j,j+1): convexL(F,{s:[low(s+'_0',T*2**c) for c in range(CC+1)] for s in ODD},[ch(a,b) for a,b in zip(oa,ob)],None)
        F.run(); out.append(({(a,c):e.Delta((a,a,c)) for a in range(1,AT) for c in range(CC-1)},allrect(F,T)))
    return out
def cell(j,Ts,nsubs=(2,),stop=.05):
    tb={}; bp={}; t0=time.time()
    for ns in nsubs:
        for T in Ts:
            try: P=pieces(j,T,ns)
            except (ValueError,AssertionError) as ex: print('  cell',j,'T',T,'skipped:',repr(ex)[:200],flush=True); continue
            for k in P[0][1]:
                v=min(p[1][k] for p in P)
                if v>bp.get(k,(0.,))[0] or k not in bp: bp[k]=(v,T,ns)
            S={q:max(p[0][q] for p in P) for q in P[0][0]}
            for am,nm in ((1,'tori>=4'),(2,'tori>=8')):
                v,a=tori(S,T,am)
                if v>tb.get(nm,(0.,))[0]: tb[nm]=(v,T,ns,a)
        if bp and min(v[0] for v in bp.values())>stop: break
        if TORI and len(tb)==2 and min(v[0] for v in tb.values())>stop: break
    g=min(v[0] for v in bp.values()) if bp else 0.
    dev=sorted('%s_%s_%d_%02d'%k for k in USED_DEV if k[0]=='t44' or k[3] in (j//QK,-(-(j+1)//QK))); return dict(la='%d/%d'%(j,DEN),lb='%d/%d'%(j+1,DEN),gap=math.floor(g*1e5)/1e5,pieces={k:(math.floor(v[0]*1e5)/1e5,v[1],v[2]) for k,v in bp.items()},tori={k:(math.floor(v[0]*1e5)/1e5,)+v[1:] for k,v in tb.items()},uncertified_inputs=dev,seconds=round(time.time()-t0,1))
if __name__=='__main__':
    j0,j1=int(sys.argv[1]),int(sys.argv[2]); Ts=[float(x) for x in sys.argv[3].split(',')]; ns=[int(x) for x in sys.argv[4].split(',')] if len(sys.argv)>4 else [2]
    for j in range(j0,j1):
        r=cell(j,Ts,ns); print(json.dumps(r),flush=True); fn=D0+('cells/%sfree_%02d.json' if DEN==80 else 'cells/%s'+'d%d'%DEN+'_%03d.json')%('dev_' if r['uncertified_inputs'] else '',j); open(fn+'.tmp','w').write(json.dumps(r)+'\n'); os.replace(fn+'.tmp',fn)
