"""Writes the reduced input data (JSON text) of verify_cell.py for the cell [j/80,(j+1)/80]. Reductions only lower the certified level bounds: first 14 values as given, then bins 1/8 up to 12, then 1 (value = lowest member)."""
import sys,json; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from cell import *
j,T=int(sys.argv[1]),float(sys.argv[2]); E={}; need=sorted({j,j+1,4*(j//4),4*((j+1)//4),4*(-(-j//4)),4*(-(-(j+1)//4))})
fl=lambda x,n,up: (math.ceil if up else math.floor)(x*10**n)/10**n
for s in RIG:
    for q in (need if s in ('t22_0','t22_1','pf10_0','ff10_0') else (j,j+1)):
        if q in RIG[s] and s[:4] not in ('ff22','pf22'): a=RIG[s][q]; E.setdefault(s,{})[q]=[hi(X(a['line'][0])+1e-13),lo(X(a['line'][1])-1e-13),lo(X(a['mlo'])-1e-13),float('%.3g'%(a['var']*1.01)) if a['var'] is not None else 0]
E['p1']={q:[hi(X(OP(q)[1][0])+1e-13),lo(X(OP(q)[1][1])-1e-13)] for q in (j,j+1)}
def red(v,m=None):
    v=np.asarray(v); out=[[float(x),1] for x in v[:14]]; w=v[14:]; key=np.where(w<12,np.floor(w*8),1000+np.floor(w))
    for k in np.unique(key): q=w[key==k]; out.append([math.floor(float(q.min())*1e6)/1e6,int(len(q))])
    return out
L={'p1':{q:[red(OP(q)[0]),[]] for q in (j,j+1)}}
ks=sorted({q//4 for q in need})
for box,sec_,tw,nm in [('r2','0',0,'r2_0'),('r2','1',0,'r2_1'),('ff10','0',0,'ff10')]+[('t22',s,m,'t22_%s_%d'%(s,m)) for s in ('00','01','11') for m in (0,1)]:
    L[nm]={}
    for k in ks:
        v,Tl,_=table(box,sec_,tw,k); best=set()
        for c in range(6):
            t=Fr(T)*2**c; ok=[(float(X(C_-(t*(1-th)-s)*E_-t*th*e)),i) for i,(th,e,s,C_,E_) in enumerate(Tl) if t*(1-th)>=s]; best.add(min(ok)[1])
        L[nm][k]=[red(v),[[str(x) if x.denominator==1 else ('%.12f'%float(x) if Fr('%.12f'%float(x))==x else '%d/%d'%(x.numerator,x.denominator)) for x in Tl[i]] for i in sorted(best)]]
o=['# YM3 H2, reduced certified input for the one-cell verifier: cell [j/80,(j+1)/80], base time T, reference energies per plaquette r_j r_(j+1)',
 '# E box_twist j : D up, W down, mean of K down, variance up (0: not used); E0(lambda) <= D+lambda(2P-W) for every lambda, P plaquettes',
 '# L box k : pairs level lower bound, multiplicity, at lambda=k/20 (p1: at j/80); X box k : tail lines theta e s C E (see the level tables this reduces)',
 'C %d %r %r %r'%(j,T,ref(j),ref(j+1))]
for s_ in E:
    for q in E[s_]: o.append('E %s %d '%(s_,q)+' '.join(repr(z) for z in E[s_][q]))
for b in L:
    for k in L[b]:
        o.append('L %s %d '%(b,k)+' '.join('%r %d'%tuple(z) for z in L[b][k][0]))
        for t in L[b][k][1]: o.append('X %s %d '%(b,k)+' '.join(t))
t='\n'.join(o)+'\n'; open('data_%d.txt'%j,'w').write(t); print(len(t))
