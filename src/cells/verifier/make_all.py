"""Reduced certified inputs for verify_all.py, cells j=0..37: several plain-text parts below 62 kB."""
import sys,hashlib; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from cell import *
JM=int(sys.argv[1]); H=['# YM3 H2, certified inputs (reduced) for the all-cells verifier. lambda=j/80. R j: reference energy per plaquette (any number).',
 '# E box_twist j : D up, W down, mean of K down, variance up (0: not used); E0(lambda) <= D+lambda(2P-W) for every lambda, P plaquettes. L box k : pairs level lower bound, multiplicity, at lambda=k/20 (p1: j/80).',
 '# X box k : tail lines theta e s C E. Levels are those of the level tables of session H1, lowered to bin edges.']
o=['R %d %r'%(j,ref(j)) for j in range(JM+1)]; up=lambda x,n=11: math.ceil(x*10**n+1)/10**n; dn=lambda x,n=11: math.floor(x*10**n-1)/10**n; G=('t22_0','t22_1','pf10_0','ff10_0')
F_=lambda x:('%.11f'%x).rstrip('0').rstrip('.')
def q4(x): return '0' if not x else '%.3g'%(x*1.01)
for s in RIG:
    if s[:4] in ('ff22','pf22') or s[0] in 'FP' or s[:3]=='t43': continue
    for j in range(JM+1 if s not in G else 4*(-(-JM//4))+1):
        a=RIG[s][j]; assert Fr(F_(up(a['line'][0])))>=Fr(a['line'][0]) and Fr(F_(dn(a['line'][1])))<=Fr(a['line'][1]) and Fr(F_(dn(a['mlo'])))<=Fr(a['mlo']) and (a['var'] is None or Fr(q4(a['var']))>=Fr(a['var']))
        o.append('E %s %d %s %s %s %s'%(s,j,F_(up(a['line'][0])),F_(dn(a['line'][1])),F_(dn(a['mlo'])),q4(a['var'] or 0)))
for j in range(JM+1): D_,W_=OP(j)[1]; o.append('E p1 %d %s %s'%(j,F_(up(D_)),F_(dn(W_))))
def red(v,n0,w1,cut):
    v=np.asarray(v); out=[(F_(math.floor(float(x)*1e9)/1e9),1) for x in v[:n0]]; w=v[n0:]; key=np.where(w<cut,np.floor(w*w1),1e6+np.floor(w))
    for k in np.unique(key): q=w[key==k]; out.append((F_(math.floor(float(q.min())*1e5)/1e5),len(q)))
    return ' '.join('%s %d'%z for z in out)
for j in range(JM+1): o.append('L p1 %d %s'%(j,red(OP(j)[0],8,.01,20)))
for box,s_,tw,nm in [('r2','0',0,'r2_0'),('r2','1',0,'r2_1'),('ff10','0',0,'ff10')]+[('t22',s,m,'t22_%s_%d'%(s,m)) for s in ('00','01','11') for m in (0,1)]:
    for k in range(0,-(-JM//4)+1):
        v,Tl,_=table(box,s_,tw,k); best=set(); o.append('L %s %d %s'%(nm,k,red(v,6,8,10)))
        for c in range(6):
            t=Fr(5)*2**c; ok=[(float(X(C_-(t*(1-th)-s)*E_-t*th*e)),i) for i,(th,e,s,C_,E_) in enumerate(Tl) if t*(1-th)>=s]; best.add(min(ok)[1])
        for i in sorted(best): o.append('X %s %d '%(nm,k)+' '.join(str(x) if x.denominator==1 else (F_(float(x)) if Fr(F_(float(x)))==x else '%d/%d'%(x.numerator,x.denominator)) for x in Tl[i]))
P=[[]]
for l in o:
    if sum(len(x)+1 for x in P[-1])+len(l)>61000: P.append([])
    P[-1].append(l)
for i,p in enumerate(P): t='\n'.join(H+p)+'\n'; open('all_%d.txt'%(i+1),'w').write(t); print(i+1,len(t),hashlib.sha256(t.encode()).hexdigest())
