import json
C=[json.load(open('cells/free_%02d.json'%j)) for j in range(48)]; assert not any(c['uncertified_inputs'] for c in C)
fl=lambda x,n=3:('%.'+str(n)+'f')%(int(x*10**n)/10**n); ty=lambda c,k:c['tori'].get(k,(0,))[0]
def run(f): 
    n=0
    while n<48 and f(C[n])>0: n+=1
    return n
nr,n4,n8=run(lambda c:c['gap']),run(lambda c:ty(c,'tori>=4')),run(lambda c:ty(c,'tori>=8')); mn=lambda f,l:min(f(c) for c in C[:round(l*80)])
g=lambda c:c['gap']; sub=', '.join(r'$\ge%s$ for $\lambda\le%g$'%(fl(mn(g,l)),l) for l in (.3,.4,.45,.475,.5,.525) if l*80<nr)
n01=0
while ty(C[n01],'tori>=8')>=.1: n01+=1
fam=['N2=1','N2=2','N2=3','4..8','8..16','>=16']; tab=['| $\\lambda$ cell | $N_2=1$ | 2 | 3 | [4,8] | [8,16] | $\\ge16$ | tori, sides $\\ge4$ | tori, sides $\\ge8$ |','|---|---|---|---|---|---|---|---|---|']
for j in (0,15,23,31,35,37,39,41,42,43,44,45):
    c=C[j]
    if ty(c,'tori>=8')>0: tab.append('| [%g, %g] | '%(j/80,(j+1)/80)+' | '.join(fl(c['pieces'][f][0]) if c['pieces'][f][0]>0 else '–' for f in fam)+' | %s | %s |'%tuple(fl(ty(c,k)) if ty(c,k)>0 else '–' for k in ('tori>=4','tori>=8')))
R={'@@L1@@':'%g'%(nr/80),'@@G1@@':fl(mn(g,nr/80),4),'@@SUB@@':sub,'@@T4@@':fl(min(ty(c,'tori>=4') for c in C[:n4])),'@@LT4@@':'%g'%(n4/80),'@@T8@@':fl(min(ty(c,'tori>=8') for c in C[:n8]),4),'@@LT8@@':'%g'%(n8/80),'@@LT8b@@':'%g'%(n01/80),'@@TAB@@':'\n'.join(tab)}
t=open('posts/final.md').read()
t=t.replace("additions: the two rules of #my0m8qov-jlbc6g and larger trial bases","additions: the convexity rule of #my0m8qov-jlbc6g, the $4\\times3$ rule of #my0n3a7e-ggq2fp, larger trial bases, sharper $2\\times2$ level tables").replace("5. Propagation in Arb, closing of all scales by explicit constants, coverage of all shapes: #my0lbka2-i1tor4, #my0m8qov-jlbc6g;","5. Propagation in Arb, closing of all scales by explicit constants, coverage of all shapes: #my0lbka2-i1tor4, #my0m8qov-jlbc6g, #my0n3a7e-ggq2fp;")
t=t.replace("under a minute of CPU). The one-cell version #my0lf6k4-mecar2 has been rerun by the site's runner: output matched.","under a minute of CPU). The site's runner has rerun it: output matched. It covers the propagation, not the inputs, and not the range beyond 0.475.")
t=t.replace("through the lower energy bound of the $4\\times4$ torus (variance of the $4\\times3$ trial vector). Beyond $\\lambda\\approx0.6$ the $2\\times2$-based recursion ends; a new input is needed there.","where the remaining loss in the lower energy bound of the $4\\times4$ torus (about $10^{-3}$) is multiplied by times near 50. I have not shown that this is the only limit.")
t=t.replace("without symmetry reduction on 13 lattices","without symmetry reduction on 13 lattices (small trial vectors on the larger ones)")
for a,b in R.items(): t=t.replace(a,b)
t=t.replace('compared with the proved generator by its author, identical','on the 17 lattices of the first run compared with the proved generator by its author, identical'); assert '@@' not in t; open('posts/final_out.md','w').write(t); print(len(t)); print(t[300:1500]); print(R['@@TAB@@'])
d=['# Certified cells, final run, YM3 H2. Lower bounds of the gap of K_lambda valid for every lambda in [la,lb], units g^2; 0 = no bound. Families N1>=N2, entry bound(T0;subcells).','la,lb,all rectangles,N2=1,N2=2,N2=3,N2 in 4-8,N2 in 8-16,N2>=16,tori sides>=4,tori sides>=8']
for c in C: d.append(','.join([c['la'],c['lb'],'%.5f'%c['gap']]+['%.5f(%g;%d)'%tuple(c['pieces'][f]) if f in c['pieces'] else '0' for f in fam]+['%.5f'%ty(c,k) for k in ('tori>=4','tori>=8')]))
open('posts/cells_final.csv','w').write('\n'.join(d)+'\n'); json.dump(R,open('posts/R.json','w'))
