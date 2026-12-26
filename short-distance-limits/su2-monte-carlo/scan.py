"""python3 scan.py FIRST_PASS SECONDS : runs passes over all couplings, appends to res.jsonl."""
import sys,json,time
from lib import *
from concurrent.futures import ThreadPoolExecutor
P=int(sys.argv[1]); T0=time.time(); LIM=float(sys.argv[2]); OUT=D+os.environ.get('OUT','res.jsonl')
g=np.polynomial.legendre.leggauss
def nodes(n):
    e=[0,2*n/5,2*n/4,2*n/3]; r=[]
    for (a,b),k in zip(zip(e[:-1],e[1:]),(7,3,3)):
        x,w=g(k); r+=[(a+(b-a)*(t+1)/2,(b-a)*u/2) for t,u in zip(x,w)]
    return r
share={('W',2,1):.03,('H',2,2):.06,('H',2,4):.08,('W',3,1):.13,('H',3,2):.28,('W',4,1):.2,('H',4,2):.22}
tl={'W':1.55e-7,'H':2.6e-7}
def job(a):
    kind,n,rho,big,i,B,w,cpu,seed=a
    if time.time()-T0>LIM: return
    L=n*(1+big); links=3*L*L*L*(rho if kind=='H' else 1); sw=max(200,int(cpu/(tl[kind]*links))); th=max(60,min(sw//10,400))
    m,e,ac=run(n,kind,B,rho,th,sw,seed,big,nb=20)
    open(OUT,'a').write(json.dumps(dict(kind=kind,n=n,rho=rho,big=big,i=i,B=B,w=w,m=m,e=e,sw=sw,acc=ac))+'\n')
for p in range(P,P+100):
    J=[]
    for (k,n,r),f in share.items():
        nd=nodes(n); W=sum(w for _,w in nd)
        for i,(B,w) in enumerate(nd):
            for big in (0,1): J.append((k,n,r,big,i,B,w,300*f/2*w/W,hash((p,k=='H',n,r,big,i))%2**40))
    with ThreadPoolExecutor(2) as ex: list(ex.map(job,J))
    if time.time()-T0>LIM: break
    print('pass',p,round(time.time()-T0),flush=True)
