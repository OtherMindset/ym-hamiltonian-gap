# YM3 H2: reduced verifier, one coupling cell [j/80,(j+1)/80]: gap of K = 1/2 sum C_e + lam sum_p (2-tr U_p) on EVERY free rectangle N1xN2 (except 1x1).
# Input (data post): certified level lists (session H1), certified trial energies and variances (rig.cpp). All bounds are doubles read as exact dyadics;
# sums: fsum + 1 ulp outwards; the rest: Arb. Rules: see the post this builds on.
import math,itertools
from fractions import Fraction as Q
from flint import arb,fmpq,ctx
ctx.prec=80; I=math.inf; nx=math.nextafter; J={'E':{},'L':{}}
X=lambda x:x if isinstance(x,arb) else arb(fmpq(x.numerator,x.denominator)) if isinstance(x,Q) else arb(x)
hi=lambda x:nx(float(x.upper()),I); lo=lambda x:nx(float(x.lower()),-I)
su=lambda *a:I if I in a else nx(math.fsum(a),I); sd=lambda *a:-I if -I in a else nx(math.fsum(a),-I); xp=lambda a:X(a).exp()
def y(d):
 if d>=.693: return I
 x=X(max(d,0.)).expm1(); return hi(x/(1+(1-x*x).sqrt()))
def f(d): v=y(d); return hi(2*(X(v)**2).log1p()) if v<I else I
def C(D,R):
 q=y(R)
 if q==I or D>5: return I
 s=X(q).sqrt(); e=1-xp(D)*s
 return hi((X(D).expm1()/e*s).log1p()+(X(q)**2).log1p()/2) if e>arb(1e-9) else I
lf=lambda r:hi((X(r)**2).log1p())
def G(d,r):
 if d>1: return I
 v=max(hi((1+X(r)**2)*xp(d)-1),0.); return hi(-(-X(v)**2).log1p()) if v<.999 else I
FS=[g for g in itertools.product((0,1),repeat=3) if any(g)]; EE=[(1,0,0),(0,1,0),(0,0,1)]; ep=1e-11
def mv(n,i,e): m=list(n); m[i]+=e; return tuple(m)
class Tor: # centre-averaged tori 2^(a+1) x 2^(b+1), time T 2^c
 def __init__(s):
  s.B=[(a,b,c) for a in range(5) for b in range(5) for c in range(6)]; s.U={n:I for n in s.B}; s.L={n:-I for n in s.B}; s.D={(n,i):I for n in s.B for i in (0,1,2)}; s.R={(n,g):1. for n in s.B for g in FS}
 def run(s):
  U,L,D,R=s.U,s.L,s.D,s.R
  for _ in range(12):
   for n in s.B:
    for i in (0,1,2):
     p=mv(n,i,1)
     if p not in U: continue
     d=min(D[n,i],su(2*U[n],-L[p])); q=mv(n,i,-1); l=lf(R[n,EE[i]])
     if q in U and D[q,i]<I: d=min(d,G(D[q,i],R[q,EE[i]]))
     for j in (0,1,2):
      q=mv(n,j,-1)
      if j!=i and q in U: d=min(d,su(2*D[q,i],D[mv(q,i,1),j],2*lf(R[q,EE[j]])))
     D[n,i]=d; U[p]=min(U[p],su(2*U[n],l)); L[p]=max(L[p],sd(2*L[n],-d)); U[n]=min(U[n],su(.5*U[p],.5*d)); L[n]=max(L[n],sd(.5*L[p],-.5*l))
     if d<3:
      e=xp(d)
      for g in FS:
       h=list(g); h[i]=0; h=tuple(h); r=X(R[n,g]); x=2*r*r*e if g[i]==0 else (r+X(R[n,h]))**2*e/2 if any(h) else (1+r)**2*e-1
       R[p,g]=min(R[p,g],max(hi(x),0.))
class Box: # ordinary traces, sides 2^a, 2^b
 def __init__(s):
  s.K=[(Y,a,b,c) for Y in ('ff','pf','pp') for a in range(6) for b in range(6) for c in range(6) if (Y=='ff' or a) and (Y!='pp' or b)]
  s.U={k:I for k in s.K}; s.L={k:-I for k in s.K}; s.D={(k,i):I for k in s.K for i in (0,1,2)}; s.P=[]; can=lambda k:('pf',k[2],k[1],k[3]) if k[0]=='fp' else k
  per=lambda k,i:(('p' if i==0 else k[0][0])+('p' if i==1 else k[0][1]),)+k[1:]; dk=lambda k,i:(can(k),(1,0,2)[i] if k[0]=='fp' else i); m=lambda k,i,e:mv(k,i+1,e)
  for k in s.K:
   for i in (0,1,2):
    n=m(k,i,1); fr=i<2 and k[0][i]=='f'; q=m(k,i,-1)
    if n in s.U: s.P.append((k,i,n,fr,can(per(n,i)) if fr else 0,((q,i),dk(per(k,i),i) if fr else 0) if q in s.U else 0,[((z,i),dk(per(k,j),i) if j<2 and k[0][j]=='f' else 0,(m(z,i,1),j)) for j in (0,1,2) if j!=i for z in [m(k,j,-1)] if z in s.U and m(z,i,1) in s.U]))
 def run(s):
  U,L,D=s.U,s.L,s.D
  for _ in range(14):
   for k,i,n,fr,pk,sq,ot in s.P:
    d=min(D[k,i],su(U[k],.5*U[pk],-L[n]) if fr else su(2*U[k],-L[n]))
    if sq and D[sq[0]]<I: d=min(d,C(D[sq[0]],D[sq[1]]) if fr else f(D[sq[0]]))
    for a,b,e in ot: d=min(d,su(D[a],.5*D[b],D[e]) if b else su(2*D[a],D[e]))
    assert d>-1e-7; d=D[k,i]=max(d,0.); u,l=(U[pk],L[pk]) if fr else (0.,0.); U[n]=min(U[n],su(U[k],.5*u) if fr else su(2*U[k])); L[n]=max(L[n],sd(L[k],.5*l,-d) if fr else sd(2*L[k],-d))
    if d<I and U[n]<I and l>-I: U[k]=min(U[k],su(U[n],d,-.5*l) if fr else su(.5*U[n],.5*d))
# ---- certified inputs
for l in DATA[list(DATA)[0]].split('\n'):
 z=l.split()
 if l[:1]=='C': J['j'],J['T'],J['r']=int(z[1]),float(z[2]),[float(q) for q in z[3:]]
 if l[:1]=='E': J['E'].setdefault(z[1],{})[z[2]]=[float(q) for q in z[3:]]
 if l[:1]=='L': J['L'].setdefault(z[1],{})[z[2]]=[[[float(a),int(b)] for a,b in zip(z[3::2],z[4::2])],[]]
 if l[:1]=='X': J['L'][z[1]][z[2]][1].append(z[3:])
N={'p1':1,'t22':4,'t42':8,'t44':16,'ff10':2,'ff11':4,'ff20':4,'ff21':8,'pf10':2,'pf11':4,'pf20':4,'pf21':8,'pf12':8}; SM=[s for s in N if s[0] in 'fp' and s!='p1']; j0,T=J['j'],J['T']; ts=[T*2**c for c in range(6)]
def en(s,j,l=None): a=J['E'][s][str(j)]; return X(a[0])+X(Q(j,80) if l is None else l)*(2*N[s.split('_')[0]]-X(a[1]))   # energy line D+lam(2N-W): valid for every lam
def tem(s,j,e1): a=J['E'][s][str(j)]; return lo(X(a[2])-X(a[3])/(X(e1)-X(hi(en(s,j))))) # Temple: E0>=m-v/(E1-m)
def tr(v,t,T_): # sum of exp(-t E_n): list [value,mult] plus tail lines [theta,e,s,C,E]
 x=sum((m*xp(-X(a)*X(t)) for a,m in v),arb(0)); b=[X(Q(c)-(Q(t)*(1-Q(h))-Q(s))*Q(E)-Q(t)*Q(h)*Q(e)) for h,e,s,c,E in T_ if Q(t)*(1-Q(h))>=Q(s)]; return x,min(b,key=lambda z:float(z.upper())) if b else 0
def levels(box,j,g): # Ky Fan interpolation between k/20 and (k+1)/20, Temple at the ends and at j; returns t -> trace bound
 k,q=divmod(j,4); w=q/4; L=[]
 for e in [k]+[k+1]*(q>0):
  v=[list(z) for z in J['L'][box][str(e)][0]]
  if g: assert v[0][1]==1; v[0][0]=max(v[0][0],tem(g,4*e,v[1][0]))
  L.append((v,J['L'][box][str(e)][1]))
 if q:
  a,b=[[list(z) for z in l[0]] for l in L]; v=[]; assert sum(z[1] for z in a)==sum(z[1] for z in b)
  while a and b:
   m=min(a[0][1],b[0][1]); v.append([sd((1-w)*a[0][0],w*b[0][0],-1e-12),m])
   for z in (a,b):
    z[0][1]-=m
    if not z[0][1]: z.pop(0)
 else: v=L[0][0]
 if g:
  r=max(hi(en(g,j)),v[0][0]); v=[[v[0][0],1],[v[1][0],1],[v[1][0],v[1][1]-1]]+v[2:]; e1=sd(v[0][0],v[1][0],-r); assert e1>r+.2; v[0][0]=max(v[0][0],tem(g,j,e1)); v[1][0]=e1
 def F(t):
  z=[tr(v if i==0 else [],t,l[1]) for i,l in enumerate(L)]; return z[0][0]+(z[0][1] if not q else (1-X(w))*z[0][1]+X(w)*z[1][1]).exp()
 return F
def p1(j): return lambda t:tr(J['L']['p1'][str(j)][0],t,[])[0]+(-X(t)*1200).exp()/(1-(-X(t)*48).exp())
# ---- one coupling j/80: upper bounds of all small-box log-traces, normalised by exp(t*sides*r), r a reference energy per plaquette
def base(e,c,x,z): # x[sector,twist]: upper traces of the 2x2 torus; z[twist]: lower neutral traces
 n=(0,0,c); l=(z[0]+z[1])/2; e.U[n]=hi(((x['00',0]+x['00',1])/2).log()); e.L[n]=lo(l.log()); e.R[n,(0,0,1)]=min(1.,max(0.,hi((x['00',0]-z[1])/2/l),hi((x['00',1]-z[0])/2/l)))
 for g,k in (((1,0),'01'),((0,1),'01'),((1,1),'11')): e.R[n,g+(0,)]=min(1.,hi((x[k,0]+x[k,1])/2/l)); e.R[n,g+(1,)]=min(1.,max(hi(x[k,0]/2/l),hi(x[k,1]/2/l)))
def pp(B,e):
 for a,b,c in e.B:
  k=('pp',a+1,b+1,c)
  if k in B.U:
   r=hi(X(su(*[e.R[(a,b,c),g] for g in FS])).log1p()); B.U[k]=su(e.U[a,b,c],r); B.L[k]=e.L[a,b,c]
   for i in (0,1,2): B.D[k,i]=max(su(e.D[(a,b,c),i],2*r),0.)
ky=lambda s:[(s[:2],int(s[2]),int(s[3]))]+([('ff',int(s[3]),int(s[2]))] if s in ('ff10','ff20','ff21') else [])
def boot(U,ks,ss,j,r): # excited weight w(t)<=n e^U-sum e^{-t rho}, E1>=-log w/t, Temple, then U again (n=1 box, n=2 twist blocks of the 4x2 torus)
 n=len(ss); P=N[ss[0].split('_')[0]]*r; w=[]; b=[-I]*n
 for c,t in enumerate(ts):
  x=max(hi(n*xp(min(U[k+(c,)] for k in ks))-sum((xp(-X(t)*(en(s,j)-P)) for s in ss),arb(0))),1e-300); w.append(x); e1=lo(P-X(x).log()/t)
  b=[max(q,tem(s,j,e1)) if e1>hi(en(s,j))+.03 else q for q,s in zip(b,ss)]
 if -I in b: return
 for c,t in enumerate(ts):
  for d in range(c+1):
   u=hi(((sum((xp(-X(t)*(X(q)-P)) for q in b),arb(0))+X(w[d])**(2**(c-d)))/n).log())
   for k in ks: U[k+(c,)]=min(U[k+(c,)],u)
def point(j,r):
 e=Tor(); S={(k,m):levels('t22_%s_%d'%(k,m),j,'t22_%d'%m if k=='00' else 0) for k in ('00','01','11') for m in (0,1)}; F={'ff10':levels('ff10',j,'ff10_0'),'p1':p1(j)}; a,b=levels('r2_0',j,'pf10_0'),levels('r2_1',j,0); W={}
 for c,t in enumerate(ts):
  W[c]={k:v(t)*xp(4*X(t)*r) for k,v in S.items()}; Z=lambda s:[xp(-X(t)*(en('%s_%d'%(s,m),j)-N[s]*r)) for m in (0,1)]; base(e,c,W[c],Z('t22')); q=Z('t42'); e.L[1,0,c]=e.L[0,1,c]=lo(((q[0]+q[1])/2).log()); q=Z('t44'); e.L[1,1,c]=lo(((q[0]+q[1])/2).log())
 for _ in (0,1): e.run(); boot(e.U,[(1,0),(0,1)],['t42_0','t42_1'],j,r)
 e.run(); B=Box(); pp(B,e)
 for c,t in enumerate(ts):
  g=lambda v,n:hi(v.log()+n*X(t)*r); B.U['ff',0,0,c]=g(F['p1'](t),1); B.U['ff',1,0,c]=B.U['ff',0,1,c]=g(F['ff10'](t),2); B.U['pf',1,0,c]=g(a(t)+b(t),2); B.L['ff',0,0,c]=lo(-X(t)*(en('p1',j)-r))
  for s in SM:
   for k in ky(s): B.L[k+(c,)]=lo(-X(t)*(en(s+'_0',j)-N[s]*r))
 for _ in (0,1):
  B.run()
  for s in SM[1:]:
   if s!='pf10': boot(B.U,ky(s),[s+'_0'],j,r)
 B.run(); return W,{n:e.U[n] for n in e.B if max(n[:2])<2},{k:B.U[k] for k in B.K if k[0]!='pp' and k[1]+k[2]<4}
# ---- the cell: chords above (convexity in lam), tangents below (affine in lam), extremal at the ends
ra,rb=[X(z) for z in J['r']]; A,Bp=point(j0,ra),point(j0+1,rb); e=Tor(); B=Box()
low=lambda s,t:max(min(lo(-X(t)*(en(s,q,Q(j0+z,80))-N[s.split('_')[0]]*r)) for z,r in ((0,ra),(1,rb))) for q in (j0,j0+1))
for c,t in enumerate(ts):
 base(e,c,{k:X(max(hi(A[0][c][k]),hi(Bp[0][c][k]))) for k in A[0][c]},[xp(low('t22_%d'%m,t)) for m in (0,1)])
 for s,z in (('t42',[(1,0,c),(0,1,c)]),('t44',[(1,1,c)])):
  for n in z: e.L[n]=lo(((xp(low(s+'_0',t))+xp(low(s+'_1',t)))/2).log())
for n in A[1]: e.U[n]=min(e.U[n],max(A[1][n],Bp[1][n]))
e.run(); pp(B,e)
for c,t in enumerate(ts):
 B.L['ff',0,0,c]=low('p1',t)
 for s in SM:
  for k in ky(s): B.L[k+(c,)]=low(s+'_0',t)
for k in A[2]: B.U[k]=max(A[2][k],Bp[2][k])
B.run()
# ---- from defects to every rectangle; tails over all scales: constants 2 (strips), 6 (boxes), derived in the post
lg=lambda v,t:lo(-X(v).log()/X(t)) if v<1 else 0.
def strip(D,R,t):
 g=I; D=max(D,1e-99); R=max(R,1e-99)
 while 1:
  if I in (D,R): return 0.
  c=C(D,R); x=su(3*D,.5*R,c)
  if not x<.69: return 0.
  g=min(g,lg(y(x),t)); m=max(D,hi(X(R).sqrt()))
  if m<=.02: return min(g,lg(2*m,t))
  a=f(R); D,R=su(f(su(D,.5*R,c)),2*c),su(2*a,f(su(2*R,a))); t*=2
def boxes(D,h,R,t):
 g=I
 while 1:
  if I in (D,h,R) or R>.6: return 0.
  c=C(h,R); k=C(D,h); g=min(g,strip(su(3*D,.5*h,k),su(3*h,.5*R,c),t)); v=max(D,hi(X(h).sqrt()),hi(X(R).sqrt().sqrt()))
  if g==0 or v<=.005: return min(g,lg(6*v,t)) if g else 0.
  a=f(R); q=f(su(2*R,a)); z=f(su(h,.5*R,c)); b=su(C(su(D,.5*h,k),su(h,.5*R,c)),k,.5*c); D,h,R=su(f(su(D,h,.25*R,b)),2*b),su(f(su(2*h,R,2*c,z)),2*z,4*c),su(f(su(4*R,2*a,q)),2*q,4*a); t*=2
d=lambda Y,a,b,c,i:B.D.get(((Y,a,b,c),i),I); best=lambda fn:max(fn(c) for c in range(4)); gp=lambda v,c:lg(max(y(v),1e-99),T*2**c) if v<.69 else 0.
Ds=lambda a,b,c:su(2*d('ff',a,b,c,0),d('ff',a+1,b,c,2)); Rs=lambda a,b,c:su(2*d('pf',a+1,b,c,0),d('pf',a+2,b,c,2))
def fam(q,b,m):
 w=lambda F_,e_:q(F_,b,e_); aW=lambda a,c:w(lambda z:d('ff',a,z,c,2),d('ff',a,b,c+1,1)); cW=lambda a,c:w(lambda z:d('ff',a,z,c,0),d('ff',a+1,b,c,1)); out=0.; lw=1.5
 for M in range(m,5):
  out=max(out,min(lw,best(lambda c:strip(w(lambda z:Ds(M-1,z,c),d('ff',M,b,c+1,1)),w(lambda z:Rs(M-1,z,c),d('pf',M+1,b,c+1,1)),T*2**c)))); lw=min(lw,best(lambda c:gp(max(aW(M,c),su(aW(M+1,c),2*cW(M-1,c+1))),c)))
 return out
one=lambda F_,b,x:F_(b); mid=lambda F_,b,x:su(.5*F_(b+1),.5*F_(b+2),x); win=lambda F_,b,x:max(F_(b+1),su(F_(b+2),2*x))
S=lambda c:(su(2*d('ff',3,3,c,0),d('pf',4,3,c,1),2*d('ff',4,3,c,1),d('ff',4,4,c,2)),su(4*d('pf',4,3,c,1),2*d('pf',4,4,c,0),d('pf',5,4,c,2)),su(4*d('pp',4,4,c,0),2*d('pp',5,4,c,1),d('pp',5,5,c,2)))
res={'N2=1':fam(one,0,1),'N2=2':fam(one,1,1),'N2=3':fam(mid,0,1),'4<=N2<=8':fam(win,1,2),'8<=N2<=16':fam(win,2,3),'N2>=16':best(lambda c:boxes(*S(c),T*2**c))}
print('lambda in [%d/80, %d/80], N1>=N2, T0=%g'%(j0,j0+1,T))
for k,v in res.items(): print('%-10s gap >= %.4f'%(k,math.floor(v*1e4)/1e4))
g=min(res.values()); print('every free rectangle except 1x1: gap >= %.4f'%(math.floor(g*1e4)/1e4)); assert g>0
