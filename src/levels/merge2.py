"""tables2/: level by level the larger of the certified bounds in tables/ and tables2raw/ (both valid)"""
import sys,os; from fractions import Fraction as F; from run import dec
H=os.environ.get('H1_WORK',os.path.dirname(os.path.abspath(__file__)))+'/'
def rd(fn):
    h=[];L=[];rest=[]
    for l in open(fn).read().split('\n')[:-1]:
        p=l.split()
        if p[0]=='L': L.append((F(p[1]),int(p[2])))
        elif p[0] in('T','R','END'): rest.append(l)
        else: h.append(l)
    assert rest[-1]=='END'; return h,L,rest
def mx(A,B):
    out=[];i=j=0;a=A[0][1];b=B[0][1]
    while True:
        m=min(a,b); v=max(A[i][0],B[j][0])
        if out and out[-1][0]==v: out[-1][1]+=m
        else: out.append([v,m])
        a-=m;b-=m
        if a==0: i+=1; a=A[i][1] if i<len(A) else 0
        if b==0: j+=1; b=B[j][1] if j<len(B) else 0
        if i==len(A) or j==len(B): assert i==len(A) and j==len(B); return out
k=int(sys.argv[1])
for s in ('00','01','11'):
    for t in (0,1):
        n=f'L_t22_{s}_{t}_{k:02d}.txt'; h,A,r=rd(H+'tables/'+n); h2,B,r2=rd(H+'tables2raw/'+n); L=mx(A,B); assert sum(m for _,m in A)==sum(m for _,m in L)
        with open(H+'tables2/.'+n,'w') as f: f.write('\n'.join(h+['# merged with the second run: '+x[2:] for x in h2 if x.startswith('# cutoff') or x.startswith('# shifts')]+['L '+dec(v)+' '+str(m) for v,m in L]+r)+'\n')
        os.rename(H+'tables2/.'+n,H+'tables2/'+n); print(n,'E0',dec(A[0][0]),'->',dec(L[0][0]),'E1',float(A[1][0]) if A[0][1]==1 else '=E0','->',float(L[1][0]))
