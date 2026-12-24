// ---- R2 test driver (not from rig.cpp) ----
__attribute__((noinline)) void rig_test(int cases){
  mt19937_64 R(20261224); auto U=[&](u64 m){return R()%m;};
  for(int t=0;t<cases;t++){ // matrix elements: products of up to 6 factors as in nb()
    u64 num=1,den=1; int k=4+U(3); for(int i=0;i<k;i++){num*=1+U(384);den*=(u64)(1+U(15))*(2+U(15));} int sn=U(2)?1:-1; I w=rig_w(sn,num,den);
    printf("W %d %llu %llu %a %a\n",sn,(unsigned long long)num,(unsigned long long)den,w.n,w.h);}
  auto rd=[&](){ // a double with a full 53-bit mantissa, magnitude 2^-8..2^8, either sign
    double m=(double)((R()>>11)|(1ull<<52))/(double)(1ull<<52); int e=(int)U(17)-8; double x=ldexp(m,e); return U(2)?x:-x;};
  for(int t=0;t<cases;t++){ double a1=rd(),a2=rd(),b1=rd(),b2=rd(); if(a1>a2)swap(a1,a2); if(b1>b2)swap(b1,b2); I a{-a1,a2},b{-b1,b2};
    I p=imul(a,b), s=iadd(a,b); double q=sqhi(a);
    printf("M %a %a %a %a %a %a\n",a.n,a.h,b.n,b.h,p.n,p.h); printf("A %a %a %a %a %a %a\n",a.n,a.h,b.n,b.h,s.n,s.h); printf("S %a %a %a\n",a.n,a.h,q);}
  // accumulation as in rig_acc: 4096 terms
  double n=0,h=0; for(int t=0;t<4096;t++){ double x=rd(); I w=x>0?I{-x*0.999,x}:I{-x,x*0.999}; rig_acc(&n,&h,w); printf("C %a %a %a %a\n",w.n,w.h,n,h);} }
int main(int ac,char**av){ int mode=atoi(av[1]); if(mode) fesetround(FE_UPWARD); // mode 0: the rounding mode is NOT set (what an ignored fesetround would do)
  printf("G upward()=%d fegetround==FE_UPWARD:%d\n",(int)upward(),(int)(fegetround()==FE_UPWARD)); rig_test(atoi(av[2])); return 0; }
