"""Heat-kernel tables and the call of the C program su2defect."""
import numpy as np, subprocess, os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),''); NT=16384
def logp(t):
    c=np.linspace(-1,1,NT+1); th=2*np.arccos(np.clip(c,-1,1)); th=np.clip(th,1e-4,2*np.pi-1e-4)
    if t>3:
        k=np.arange(1,80)[:,None]; return np.log((k*np.exp(-t*(k*k-1)/8)*np.sin(k*th/2)).sum(0)/np.sin(th/2))
    n=np.arange(-4,5)[:,None]; y=th+4*np.pi*n; m=(y*y).min(0)
    s=(y*np.exp(-(y*y-m)/(2*t))).sum(0)/t
    return t/8+.5*np.log(8*np.pi/t)+np.log(s/np.sin(th/2))-m/(2*t)
def table(B,rho,name):
    f=lambda B:logp(2/(B*rho)); h=1e-4*B; a=f(B); d=(f(B+h)-f(B-h))/(2*h)
    np.concatenate([a,d]).tofile(name)
    c=np.linspace(-1,1,NT+1); w=min(1.0,1.5/(B*rho)); i=int((1-w/1)*0+NT-NT*min(1,w)/2)
    return (a[-1]-a[i])/(2*(c[-1]-c[i]))        # slope of log p in tr U
def run(n,kind,B,rho,th,me,seed,big,nb=50):
    L=n*(2 if big else 1); tag=f'{D}t_{n}_{kind}_{big}_{seed}.bin'
    if kind=='W': a=[L,L,L,0,B,1,B,th,me,seed,nb]
    else:
        bt=table(B,rho,tag); a=[L,L,L*rho,1,B/rho,1/rho,bt,th,me,seed,nb,tag]
    o=subprocess.run([D+'su2defect',*map(str,a)],capture_output=True,text=True).stdout.split()
    if kind!='W': os.remove(tag)
    return float(o[0]),float(o[1]),float(o[2])
