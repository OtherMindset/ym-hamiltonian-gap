// rig.cpp -- rigorous Rayleigh quotients and variances of K = 1/2 sum C_e + lambda sum_p (2 - tr U_p) for explicit trial vectors.
// Part A (ordinary double arithmetic, no claim): choose configurations, build the matrix, minimise. Its only output is a list of labels and FLOAT coefficients (exact binary rationals).
// Part B (rounding mode FE_UPWARD throughout, intervals stored as (-lower, upper)): encloses  N=<psi,psi>, D=<psi,1/2 sum C psi>, W=<psi, sum tr U_p psi>, V=||(K-c)psi||^2.
// Matrix element of tr U_f, labels s (doubled spins), face edges e_0..e_{k-1} cyclic, legs l_i at the corner e_i->e_{i+1}, s'_e = s_e +- 1:
//   (-1)^{#corners (e_i down, e_{i+1} up)} sqrt( prod q_i / prod n_e(n_e+1) ), n_e = max(s_e,s'_e);
//   equal moves: q=((L+A+B)/2+1)((A+B-L)/2), A,B the larger labels;  a up,b down: q=((L+b-a)/2)((L+a-b)/2+1);  a down,b up: q=((L+a-b)/2)((L+b-a)/2+1).
// usage: rig graph out den "j1,j2,..." [-init file.vec|p2:file.bin] [-grow lamnum nmax rounds] [-var] [-save file.vec]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <cfenv>
#include <vector>
#include <string>
#include <algorithm>
#include <random>
#include <chrono>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
const int JM=16, ME=48, MG=64;
int NE,NF,NG; int wt[ME]; struct Face{int k,eta;int e[8],l[8];}; vector<Face> F; vector<array<int,3>> nodes; vector<vector<int>> cuts; vector<vector<int>> G,A;
int Q[JM][JM][JM][2][2];              // integer q (0 if the move is not allowed); sign -1 only for (down,up)
void die(const string&s){fprintf(stderr,"FATAL %s\n",s.c_str());exit(3);}
void load(const char*fn){FILE*f=fopen(fn,"r"); if(!f)die("graph"); auto I=[&](){int x; if(fscanf(f,"%d",&x)!=1)die("graph format"); return x;};
  NE=I();NF=I();NG=I(); if(NE>ME||NG>MG)die("size"); for(int e=0;e<NE;e++)wt[e]=I(); for(int i=0;i<NF;i++){Face q;q.k=I();q.eta=I();for(int j=0;j<q.k;j++)q.e[j]=I();for(int j=0;j<q.k;j++)q.l[j]=I();F.push_back(q);}
  int n=I(); for(int i=0;i<n;i++){array<int,3>t;for(int&x:t)x=I();nodes.push_back(t);} n=I(); for(int i=0;i<n;i++){vector<int>c(I());for(int&x:c)x=I();cuts.push_back(c);}
  for(int g=0;g<NG;g++){vector<int>p(NE);for(int&x:p)x=I();G.push_back(p);vector<int>a(I());for(int&x:a)x=I();A.push_back(a);} fclose(f);
  for(int L=0;L<JM;L++)for(int a=0;a<JM;a++)for(int b=0;b<JM;b++)for(int s=0;s<2;s++)for(int t=0;t<2;t++){ int&q=Q[L][a][b][s][t]; q=0; if((L+a+b)%2||L>a+b||L<abs(a-b))continue; if((!s&&!a)||(!t&&!b))continue;
     if(s==t){int A_=a+s,B_=b+t; q=((L+A_+B_)/2+1)*((A_+B_-L)/2);} else if(s)q=((L+b-a)/2)*((L+a-b)/2+1); else q=((L+a-b)/2)*((L+b-a)/2+1); if(q<0)die("q<0"); } }
struct S{u8 j[ME];}; struct Pk{u64 w[3]; bool operator==(const Pk&o)const{return w[0]==o.w[0]&&w[1]==o.w[1]&&w[2]==o.w[2];}};
S unpack(const Pk&p){S s;memset(&s,0,sizeof s);for(int e=0;e<NE;e++)s.j[e]=(p.w[e/16]>>(4*(e%16)))&15;return s;} Pk pack(const S&s){Pk p={{0,0,0}};for(int e=0;e<NE;e++)p.w[e/16]|=(u64)s.j[e]<<(4*(e%16));return p;}
Pk image(int g,const S&s){Pk p={{0,0,0}};const int*q=G[g].data();for(int e=0;e<NE;e++)p.w[q[e]/16]|=(u64)s.j[e]<<(4*(q[e]%16));return p;}
int par(int g,const S&s){int x=0;for(int e:A[g])x^=s.j[e]&1;return x;}
void admissible(const S&s){for(auto&t:nodes){int a=s.j[t[0]],b=s.j[t[1]],c=s.j[t[2]];if((a+b+c)%2||c>a+b||c<abs(a-b))die("label not admissible");}for(auto&c:cuts){int x=0;for(int e:c)x^=s.j[e]&1;if(x)die("not neutral");}}
int elec8(const S&s){int E=0;for(int e=0;e<NE;e++)E+=wt[e]*s.j[e]*(s.j[e]+2);return E;}   // 8 * (1/2 sum j(j+1)) , exact
vector<u64> Z,DZ; void zob(){mt19937_64 R(20261223);vector<u64>z(NE*JM);for(auto&v:z)v=R();for(int e=0;e<NE;e++)z[e*JM]=0;Z.resize((size_t)NE*JM*NG);DZ.assign((size_t)NE*JM*2*NG,0);
  for(int e=0;e<NE;e++)for(int a=0;a<JM;a++)for(int g=0;g<NG;g++)Z[((size_t)e*JM+a)*NG+g]=z[G[g][e]*JM+a];
  for(int e=0;e<NE;e++)for(int a=0;a<JM;a++)for(int s=0;s<2;s++){int b=a+2*s-1;if(b<0||b>=JM)continue;for(int g=0;g<NG;g++)DZ[((size_t)(e*JM+a)*2+s)*NG+g]=Z[((size_t)e*JM+b)*NG+g]-Z[((size_t)e*JM+a)*NG+g];}}
void hashes(const S&s,u64*h){for(int g=0;g<NG;g++)h[g]=0;for(int e=0;e<NE;e++)if(s.j[e]){const u64*z=&Z[((size_t)e*JM+s.j[e])*NG];for(int g=0;g<NG;g++)h[g]+=z[g];}}
// Orbit of s. key = min_g hash(g s): equal for all members of an orbit, whatever the hash does. Returns the canonical LABELS c = g s for the minimising g, the exact stabiliser size st
// (all minimising g are compared as labels; different labels with the same hash abort) and chi = (-1)^{A_g.s} (0 if two stabilising g disagree: then no invariant function lives on the orbit).
struct Can{u64 key;Pk c;int st,chi;};
Can canon(const S&s,const u64*h){Can r;r.key=~0ull;for(int g=0;g<NG;g++)if(h[g]<r.key)r.key=h[g];r.st=0;r.chi=2;for(int g=0;g<NG;g++)if(h[g]==r.key){Pk p=image(g,s);int x=par(g,s)?-1:1;if(!r.st){r.c=p;r.chi=x;}else{if(!(p==r.c))die("hash collision in orbit");if(r.chi!=x)r.chi=0;}r.st++;}if(NG%r.st)die("stabiliser");return r;}
// all neighbours: callback(sign, num, den, s2, hashes); |W|^2=num/den exactly
template<class CB> void nb(const S&s,const u64*h,CB cb){ u64 hh[8][MG]; for(int f=0;f<NF;f++){const Face&q=F[f];int a[8],sg[8];for(int i=0;i<q.k;i++)a[i]=s.j[q.e[i]];
   auto rec=[&](auto&&self,int i,u64 num,u64 den,int sn)->void{ if(i==q.k){int c=Q[s.j[q.l[q.k-1]]][a[q.k-1]][a[0]][sg[q.k-1]][sg[0]];if(!c)return;if(!sg[q.k-1]&&sg[0])sn=-sn;S t=s;for(int j=0;j<q.k;j++)t.j[q.e[j]]+=2*sg[j]-1;cb(sn*q.eta,num*c,den,t,hh[q.k-1]);return;}
     for(int t=0;t<2;t++){ if(!t&&!a[i])continue; if(a[i]+t>=JM-1)die("label too large"); int c=1; if(i){c=Q[s.j[q.l[i-1]]][a[i-1]][a[i]][sg[i-1]][t];if(!c)continue;} sg[i]=t; int n=a[i]+t; const u64*d=&DZ[((size_t)(q.e[i]*JM+a[i])*2+t)*NG]; const u64*p=i?hh[i-1]:h; for(int g=0;g<NG;g++)hh[i][g]=p[g]+d[g]; self(self,i+1,num*c,den*(u64)(n*(n+1)),(i&&!sg[i-1]&&t)?-sn:sn);} };
   rec(rec,0,1,1,1);} }
struct Tab{vector<u64>k;vector<u32>v;size_t m;void init(size_t n){m=16;while(m<2*n+16)m*=2;k.assign(m,0);v.assign(m,~0u);}u32*slot(u64 key,bool&f){size_t i=(key*0x9E3779B97F4A7C15ull)>>20&(m-1);while(v[i]!=~0u){if(k[i]==key){f=true;return&v[i];}i=(i+1)&(m-1);}f=false;k[i]=key;return&v[i];}
  u32 get(u64 key)const{size_t i=(key*0x9E3779B97F4A7C15ull)>>20&(m-1);while(v[i]!=~0u){if(k[i]==key)return v[i];i=(i+1)&(m-1);}return~0u;}};
double TF=.03; vector<Pk> P;vector<int> St,El;vector<Pk> Cn;vector<signed char> Ch;vector<u64> Ky;Tab tab;           // P: stored labels; Cn: canonical labels; Ch: chi of the stored label; m_i = NG/St
vector<size_t> rp;vector<u32> ci;vector<double> vn,vh,va;                                          // rows: -lower, upper of sum_{s' in orbit k} chi W(r_i,s'); va: midpoint, normalised basis
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();} double t0;
void add(const Pk&p){S s=unpack(p);admissible(s);u64 h[MG];hashes(s,h);Can c=canon(s,h);if(!c.chi)die("state without invariant vector");bool f;u32*x=tab.slot(c.key,f);if(f)die("duplicate orbit");*x=P.size();P.push_back(p);St.push_back(c.st);El.push_back(elec8(s));Cn.push_back(c.c);Ch.push_back(c.chi);Ky.push_back(c.key);}
void retab(size_t n){tab.init(n);for(size_t i=0;i<P.size();i++){bool f;*tab.slot(Ky[i],f)=i;}}
// ---- everything below named rig_* runs with FE_UPWARD ----
struct I{double n,h;};                                                                          // the interval [-n,h]
static inline I iadd(I a,I b){return{a.n+b.n,a.h+b.h};}
static inline I imul(I a,I b){return{max(max((-a.h)*b.h,(-a.n)*b.n),max(a.n*b.h,a.h*b.n)),max(max(a.h*b.h,a.n*b.n),max((-a.n)*b.h,a.h*(-b.n)))};}
static inline I iex(double x){return{-x,x};} static inline double sqhi(I a){double m=max(a.n,a.h);return m*m;}
__attribute__((noinline)) I rig_w(int sn,u64 num,u64 den){                                       // sn*sqrt(num/den)
  if(num>=(1ull<<53)||den>=(1ull<<53))die("integer too large"); double a=(double)num,b=(double)den; double qh=a/b, ql=-((-a)/b); double sh=sqrt(qh), sl=nextafter(sqrt(ql),0.0); return sn>0?I{-sl,sh}:I{sh,-sl};}
__attribute__((noinline)) void rig_acc(double*n,double*h,I w){*n+=w.n;*h+=w.h;}
bool upward(){volatile double a=1,b=3;return a/b>-((-a)/b)&&fegetround()==FE_UPWARD;}
void matrix(){ size_t n=P.size();rp.assign(n+1,0);ci.clear();vn.clear();vh.clear();va.clear();vector<double>an(n,0.),ah(n,0.);vector<char>on(n,0);vector<u32>loc;u64 h[MG];fesetround(FE_UPWARD);if(!upward())die("rounding mode");
  for(size_t i=0;i<n;i++){S s=unpack(P[i]);hashes(s,h);loc.clear();nb(s,h,[&](int sn,u64 num,u64 den,const S&t,const u64*hh){u64 key=~0ull;int g0=0;for(int g=0;g<NG;g++)if(hh[g]<key){key=hh[g];g0=g;}u32 j=tab.get(key);if(j==~0u)return;
       if(!(image(g0,t)==Cn[j]))die("hash collision");I w=rig_w(sn*(par(g0,t)?-1:1)*Ch[j],num,den);if(!on[j]){on[j]=1;loc.push_back(j);an[j]=w.n;ah[j]=w.h;}else rig_acc(&an[j],&ah[j],w);});
     sort(loc.begin(),loc.end());for(u32 j:loc){ci.push_back(j);vn.push_back(an[j]);vh.push_back(ah[j]);on[j]=0;}rp[i+1]=ci.size();}
  fesetround(FE_TONEAREST);va.resize(ci.size());for(size_t i=0;i<n;i++)for(size_t k=rp[i];k<rp[i+1];k++)va[k]=.5*(vh[k]-vn[k])*sqrt((double)St[ci[k]]/St[i]);}
// energies for all couplings at once: a[i*nl+q] exact floats (value of psi at the stored label)
__attribute__((noinline)) void rig_energy(const vector<float>&a,int nl,vector<I>&N,vector<I>&D,vector<I>&W){ size_t n=P.size(); vector<I> n1(nl,I{0,0}),d1=n1,w1=n1;N=n1;D=n1;W=n1; vector<double> sn(nl),sh(nl);
  for(size_t i=0;i<n;i++){ const float*ai=&a[i*nl]; for(int q=0;q<nl;q++)sn[q]=sh[q]=0; for(size_t k=rp[i];k<rp[i+1];k++){const float*b=&a[(size_t)ci[k]*nl];double wn=vn[k],wh=vh[k];double*pn=sn.data(),*ph=sh.data();
      for(int q=0;q<nl;q++){double x=b[q];double u1=wh*x,u2=(-wn)*x,l1=(-wh)*x,l2=wn*x;ph[q]+=(u1>u2?u1:u2);pn[q]+=(l1>l2?l1:l2);}}
    double m=NG/St[i],e8=El[i]; for(int q=0;q<nl;q++){double x=ai[q],y=x*x; /* x*x exact: 24-bit factors */ double z=m*y,zn=(-m)*y; n1[q]=iadd(n1[q],I{zn,z}); d1[q]=iadd(d1[q],imul(I{zn,z},iex(e8*.125))); w1[q]=iadd(w1[q],imul(iex(m*x),I{sn[q],sh[q]}));}   // m*x exact: 7+24 bits
    if(i%1024==1023||i+1==n)for(int q=0;q<nl;q++){N[q]=iadd(N[q],n1[q]);D[q]=iadd(D[q],d1[q]);W[q]=iadd(W[q],w1[q]);n1[q]=d1[q]=w1[q]=I{0,0};} } }
// V >= ||(K-c)psi||^2, K = D + lam*(2NF - W): inside the set and on every orbit reached from it
__attribute__((noinline)) double rig_varin(const vector<float>&a,int nl,int q,I lam,double c){ double V=0,V1=0; size_t n=P.size(); for(size_t i=0;i<n;i++){I s={0,0};for(size_t k=rp[i];k<rp[i+1];k++)s=iadd(s,imul(I{vn[k],vh[k]},iex(a[(size_t)ci[k]*nl+q])));
    I d=iadd(iadd(iex(El[i]*.125),imul(lam,iex(2.*NF))),iex(-c)); I t=iadd(imul(d,iex(a[i*nl+q])),imul(I{lam.h,-(-lam.n)},s)); V1+=(double)(NG/St[i])*sqhi(t); if(i%1024==1023||i+1==n){V+=V1;V1=0;}} return V; }
struct Ext{Tab t;vector<Pk>c;vector<u8>m;vector<double>n,h;};
void rig_varext(const vector<float>&a,int nl,const vector<int>&qs,vector<double>&out,const vector<I>&lam,size_t&next){ // out[z] += lam^2 sum_t A_t^2/m_t, A_t = sum_i m_i a_i sum_{t' in orbit t} chi W(t',r_i)
  int L=qs.size(); Ext x; size_t cap=1<<16; x.t.init(cap); u64 h[MG]; size_t n=P.size(); vector<double>c(L);
  for(size_t i=0;i<n;i++){ S s=unpack(P[i]);hashes(s,h);double m=NG/St[i];for(int z=0;z<L;z++)c[z]=m*a[i*nl+qs[z]];
    nb(s,h,[&](int sn,u64 num,u64 den,const S&t,const u64*hh){u64 key=~0ull;for(int g=0;g<NG;g++)if(hh[g]<key)key=hh[g];if(tab.get(key)!=~0u)return; /* inside: exact because keys are orbit invariants; collisions there are caught in matrix() */
      Can k=canon(t,hh);if(!k.chi)return; bool f;u32*p=x.t.slot(key,f);size_t j; if(f){j=*p;if(!(x.c[j]==k.c))die("hash collision outside");} else {j=x.c.size();*p=j;x.c.push_back(k.c);x.m.push_back(NG/k.st);x.n.resize(x.n.size()+L,0.);x.h.resize(x.h.size()+L,0.);
        if(x.c.size()>cap){cap*=2;x.t.init(cap*1);for(size_t y=0;y<x.c.size();y++){S r=unpack(x.c[y]);u64 h2[MG];hashes(r,h2);u64 kk=~0ull;for(int g=0;g<NG;g++)if(h2[g]<kk)kk=h2[g];bool f2;*x.t.slot(kk,f2)=y;if(f2)die("dup ext");}}}
      I w=rig_w(sn*k.chi,num,den);for(int z=0;z<L;z++){I u=imul(w,iex(c[z]));x.n[j*L+z]+=u.n;x.h[j*L+z]+=u.h;}}); }
  next=x.c.size(); for(int z=0;z<L;z++){double V=0,V1=0;for(size_t j=0;j<x.c.size();j++){V1+=sqhi(I{x.n[j*L+z],x.h[j*L+z]})/(double)x.m[j];if(j%1024==1023||j+1==x.c.size()){V+=V1;V1=0;}}out[z]+=V*(lam[z].h*lam[z].h);} }
// ---- Part A: ordinary arithmetic ----
double dot(const vector<double>&a,const vector<double>&b){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s;}
void solve(vector<double>&x,double lam,int it,double tol){size_t n=P.size();vector<double>w(n),p(n,0.),Hx(n),Hw(n),Hp(n,0.);bool hp=false;auto H=[&](const vector<double>&v,vector<double>&y){for(size_t i=0;i<n;i++){double s=0;for(size_t k=rp[i];k<rp[i+1];k++)s+=va[k]*v[ci[k]];y[i]=(El[i]*.125+2*lam*NF)*v[i]-lam*s;}};
  double a=sqrt(dot(x,x));for(auto&v:x)v/=a;H(x,Hx);for(int k=0;k<it;k++){double e=dot(x,Hx),rn=0;for(size_t i=0;i<n;i++){double r=Hx[i]-e*x[i];rn+=r*r;double d=El[i]*.125+2*lam*NF-e;w[i]=r/max(d,.5);}if(sqrt(rn)<tol)break;
    for(int z=0;z<2;z++){a=dot(w,x);for(size_t i=0;i<n;i++)w[i]-=a*x[i];if(hp){a=dot(w,p);for(size_t i=0;i<n;i++)w[i]-=a*p[i];}a=sqrt(dot(w,w));for(auto&v:w)v/=a;}H(w,Hw);int m=hp?3:2;const vector<double>*B[3]={&x,&w,&p},*HB[3]={&Hx,&Hw,&Hp};double M[3][3];for(int u=0;u<m;u++)for(int v=0;v<m;v++)M[u][v]=dot(*B[u],*HB[v]);
    double Qm[3][3]={{1,0,0},{0,1,0},{0,0,1}};for(int sw=0;sw<30;sw++)for(int u=0;u<m;u++)for(int v=u+1;v<m;v++){if(fabs(M[u][v])<1e-300)continue;double th=.5*atan2(2*M[u][v],M[v][v]-M[u][u]),c=cos(th),s=sin(th);for(int q=0;q<m;q++){double y=M[u][q],z=M[v][q];M[u][q]=c*y-s*z;M[v][q]=s*y+c*z;}for(int q=0;q<m;q++){double y=M[q][u],z=M[q][v];M[q][u]=c*y-s*z;M[q][v]=s*y+c*z;y=Qm[q][u];z=Qm[q][v];Qm[q][u]=c*y-s*z;Qm[q][v]=s*y+c*z;}}
    int b=0;for(int q=1;q<m;q++)if(M[q][q]<M[b][b])b=q;double y0=Qm[0][b],y1=Qm[1][b],y2=hp?Qm[2][b]:0;for(size_t i=0;i<n;i++){double np=y1*w[i]+y2*p[i],nH=y1*Hw[i]+y2*Hp[i];x[i]=y0*x[i]+np;Hx[i]=y0*Hx[i]+nH;p[i]=np;Hp[i]=nH;}
    a=sqrt(dot(x,x));for(size_t i=0;i<n;i++){x[i]/=a;Hx[i]/=a;}a=dot(p,x);for(size_t i=0;i<n;i++){p[i]-=a*x[i];Hp[i]-=a*Hx[i];}a=sqrt(dot(p,p));hp=a>1e-14;if(hp)for(size_t i=0;i<n;i++){p[i]/=a;Hp[i]/=a;}}}
void grow(vector<double>&c,double lam,size_t nmax,int rounds){for(int r=0;r<rounds;r++){size_t n=P.size();if(r||n>1){matrix();solve(c,lam,40,1e-6);}else c.assign(1,1.);double E=0;{for(size_t i=0;i<n;i++){double s=0;if(rp.size()==n+1)for(size_t k=rp[i];k<rp[i+1];k++)s+=va[k]*c[ci[k]];E+=c[i]*((El[i]*.125+2*lam*NF)*c[i]-lam*s);}}
    size_t target=min(nmax,n<1000?20*n+50:4*n);double thr=n<200?0:TF*sqrt(1e-3/target);unsigned long long bytes=0;(void)bytes;Tab ct;size_t cap=1<<16;ct.init(cap);vector<Pk>cp;vector<double>ca;vector<int>ce,cs;vector<u64>ck;u64 h[MG];
    vector<u32>o(n);for(size_t i=0;i<n;i++)o[i]=i;sort(o.begin(),o.end(),[&](u32 a,u32 b){return fabs(c[a])>fabs(c[b]);});
    for(u32 i:o){double x=c[i]*lam;if(fabs(x)<thr||cp.size()>12000000)break;S s=unpack(P[i]);hashes(s,h);double sq=sqrt((double)NG/St[i])*Ch[i];nb(s,h,[&](int sn,u64 num,u64 den,const S&t,const u64*hh){double w=sn*sqrt((double)num/den);if(fabs(x*w)<thr*.3)return;u64 key=~0ull;for(int g=0;g<NG;g++)if(hh[g]<key)key=hh[g];if(tab.get(key)!=~0u)return;Can k=canon(t,hh);if(!k.chi)return;for(int e=0;e<NE;e++)if(t.j[e]>=JM-3)return;
        bool f;u32*p=ct.slot(key,f);size_t j;if(f)j=*p;else{j=cp.size();*p=j;cp.push_back(k.c);ca.push_back(0);ce.push_back(elec8(t));cs.push_back(k.st);ck.push_back(key);if(cp.size()>cap){cap*=2;ct.init(cap);for(size_t y=0;y<cp.size();y++){bool f2;*ct.slot(ck[y],f2)=y;}}}ca[j]+=x*w*k.chi*sq/sqrt((double)NG/k.st);});}
    vector<pair<double,u32>>sc(cp.size());for(size_t i=0;i<cp.size();i++)sc[i]={-ca[i]*ca[i]/max(ce[i]*.125+2*lam*NF-E,.3),(u32)i};size_t ad=min(cp.size(),target>n?target-n:0);if(ad<sc.size())nth_element(sc.begin(),sc.begin()+ad,sc.end());sc.resize(ad);sort(sc.begin(),sc.end());retab(n+ad+16);
    for(auto&q:sc){int k0=P.size();add(cp[q.second]);c.push_back(ca[q.second]/max(ce[q.second]*.125+2*lam*NF-E,.3)*1.);(void)k0;}
    fprintf(stderr,"grow %d n=%zu cand=%zu E=%.9f t=%.0f\n",r,P.size(),cp.size(),E,now()-t0);}}
int main(int ac,char**av){t0=now();if(ac<5)die("usage");load(av[1]);zob();const char*out=av[2];int den=atoi(av[3]);vector<int>js;{char*b=strdup(av[4]);for(char*t=strtok(b,",");t;t=strtok(0,","))js.push_back(atoi(t));}
  string init,save;bool var=false;double gl=0;size_t nmax=0;int rounds=0,LG=6;for(int i=5;i<ac;i++){string s=av[i];if(s=="-init")init=av[++i];else if(s=="-save")save=av[++i];else if(s=="-var")var=true;else if(s=="-tf")TF=atof(av[++i]);else if(s=="-lg")LG=atoi(av[++i]);else if(s=="-grow"){gl=(double)atoi(av[++i])/den;nmax=atof(av[++i]);rounds=atoi(av[++i]);}else die("option "+s);}
  vector<double>c; if(init.substr(0,3)=="p2:"){FILE*f=fopen(init.c_str()+3,"rb");size_t n;if(!f||fread(&n,8,1,f)!=1)die("init");vector<Pk>q(n);vector<double>cc(n);if(fread(q.data(),24,n,f)!=n||fread(cc.data(),8,n,f)!=n)die("init");fclose(f);retab(n+16);for(size_t i=0;i<n;i++)add(q[i]);c.assign(n,0.);for(size_t i=0;i<n;i++)c[i]=cc[i];}
  else if(init.size()){FILE*f=fopen(init.c_str(),"rb");size_t n;if(!f||fread(&n,8,1,f)!=1)die("init");vector<Pk>q(n);if(fread(q.data(),24,n,f)!=n)die("init");fclose(f);retab(n+16);for(size_t i=0;i<n;i++)add(q[i]);c.assign(n,0.);for(size_t i=0;i<n;i++)c[i]=exp(-.25*El[i]);}
  else{retab(16);S s;memset(&s,0,sizeof s);add(pack(s));c.assign(1,1.);}
  if(rounds)grow(c,gl,nmax,rounds);matrix();size_t n=P.size();fprintf(stderr,"n=%zu nnz=%zu t=%.0f\n",n,ci.size(),now()-t0);int nl=js.size();vector<float>a(n*nl);vector<double>rho(nl);
  for(int q=0;q<nl;q++){double lam=(double)js[q]/den;solve(c,lam,300,2e-9);double e=0;for(size_t i=0;i<n;i++){double s=0;for(size_t k=rp[i];k<rp[i+1];k++)s+=va[k]*c[ci[k]];e+=c[i]*((El[i]*.125+2*lam*NF)*c[i]-lam*s);a[i*nl+q]=(float)(c[i]*sqrt((double)St[i]/NG));}rho[q]=e;}
  fprintf(stderr,"solved t=%.0f\n",now()-t0);
  fesetround(FE_UPWARD);if(!upward())die("rounding mode");vector<I>N,D,W;rig_energy(a,nl,N,D,W);vector<double>V(nl,-1.);size_t next=0;
  if(var){vector<I>lam(nl);for(int q=0;q<nl;q++){volatile double x=js[q],y=den;lam[q]=I{(-x)/y,x/y};V[q]=rig_varin(a,nl,q,lam[q],rho[q]);}for(int q=0;q<nl;q+=LG){vector<int>qs;vector<I>ls;vector<double>o;for(int z=q;z<min(nl,q+LG);z++){qs.push_back(z);ls.push_back(lam[z]);o.push_back(0.);}rig_varext(a,nl,qs,o,ls,next);for(size_t z=0;z<qs.size();z++)V[qs[z]]+=o[z];}}
  if(!upward())die("rounding mode");fesetround(FE_TONEAREST);FILE*f=fopen(out,"w");fprintf(f,"# j den n | N in [-a,b] D W: (-lower upper) hex doubles | V upper bound of ||(K-c)psi||^2, -1 if not computed | c | next\n");
  for(int q=0;q<nl;q++)fprintf(f,"RIG %d %d %zu %a %a %a %a %a %a %a %a %zu\n",js[q],den,n,N[q].n,N[q].h,D[q].n,D[q].h,W[q].n,W[q].h,V[q],rho[q],next);fclose(f);
  for(int q=0;q<nl;q+=max(1,nl/4))fprintf(stderr,"lam=%.6f rho=%.12f D=%.12f W=%.12f V=%.4e next=%zu\n",(double)js[q]/den,rho[q],D[q].h/N[q].h,W[q].h/N[q].h,V[q],next);
  if(save.size()){f=fopen(save.c_str(),"wb");fwrite(&n,8,1,f);fwrite(P.data(),24,n,f);long long L=nl;fwrite(&L,8,1,f);for(int j:js)fwrite(&j,4,1,f);fwrite(a.data(),4,a.size(),f);fclose(f);}
  fprintf(stderr,"done t=%.0f\n",now()-t0);}
