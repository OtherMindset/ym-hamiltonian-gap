/* H1 verifier core.  Every floating-point operation that enters a bound is an AVX-512 instruction with the rounding direction
   (toward +infinity) encoded in the instruction itself, so neither the compiler nor the rounding-mode register can change it.
   An interval [l,h] is stored as (nl,h) with nl = -l, both rounded up.
   Input (stdin path argv[1], binary): int64 n,nq,m,nw,nx,mode ; double c[2], lam[2], lam2[2] (lo,hi);
     eP[n] (exact), dlo[nq], dhi[nq]; W: int64 r[nw],c[nw]; double lo[nw],hi[nw]; X: int64 p[nx],q[nx]; double lo[nx],hi[nx];
     w[m]; V[n*m] row major.  All doubles are taken as exact numbers.
   M = diag(eP + c) - lam*W - lam2 * X diag(d) X^T      (mode 0; m = n)
   mode 0: R = M V - V diag(w), G = V^T V - 1.  Output: rF >= ||R||_F, dF >= ||G||_F, eta, and nu_k lower bounds.
   mode 1: K-trial vectors: for each column separately ||(diag(eP+c) - lam W - w_k) v||^2, lam^2 ||X^T v||^2, ||v||^2 (lower and upper).
   Output file argv[2]: binary doubles. */
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#define RU (_MM_FROUND_TO_POS_INF|_MM_FROUND_NO_EXC)
typedef __m512d D;
#define ADD(a,b) _mm512_add_round_pd(a,b,RU)
#define MUL(a,b) _mm512_mul_round_pd(a,b,RU)
#define FMA(a,b,c) _mm512_fmadd_round_pd(a,b,c,RU)
#define MAX(a,b) _mm512_max_pd(a,b)
#define SET(x) _mm512_set1_pd(x)
static inline D NEG(D a){return _mm512_xor_pd(a,_mm512_set1_pd(-0.0));}
static inline double up2(double a,double b,int op){ __m128d x=_mm_set_sd(a),y=_mm_set_sd(b); __m128d r= op==0?_mm_add_round_sd(x,y,RU): op==1?_mm_mul_round_sd(x,y,RU): op==2?_mm_div_round_sd(x,y,RU): _mm_sqrt_round_sd(x,x,RU); return _mm_cvtsd_f64(r);}
#define uadd(a,b) up2(a,b,0)
#define umul(a,b) up2(a,b,1)
#define udiv(a,b) up2(a,b,2)
#define usqrt(a) up2(a,a,3)
static double hsum(D a){double t[8];_mm512_storeu_pd(t,a);double s=t[0];for(int i=1;i<8;i++)s=uadd(s,t[i]);return s;}
static void rd(FILE*f,void*p,size_t s){ if(fread(p,1,s,f)!=s){fprintf(stderr,"short read\n");exit(2);} }
#define AL(T,k) ((T*)aligned_alloc(64,((size_t)(k)*sizeof(T)+127)/64*64))
int main(int ac,char**av){
  { double a=udiv(1.,3.), b=-udiv(-1.,3.); if(!(a>b)) {fprintf(stderr,"rounding self-test failed\n");return 3;} D x=MUL(SET(0.1),SET(0.1)), y=NEG(MUL(SET(-0.1),SET(0.1))); double p[8],q[8]; _mm512_storeu_pd(p,x); _mm512_storeu_pd(q,y); if(!(p[3]>q[3])) return 3; }
  FILE*f=fopen(av[1],"rb"); int64_t h[6]; rd(f,h,48); int64_t n=h[0],nq=h[1],m=h[2],nw=h[3],nx=h[4],mode=h[5]; double sc[6]; rd(f,sc,48);
  double clo=sc[0],chi=sc[1],llo=sc[2],lhi=sc[3],Llo=sc[4],Lhi=sc[5]; if(!(llo>=0&&Llo>=0)) return 4;
  double*eP=AL(double,n),*dlo=AL(double,nq+1),*dhi=AL(double,nq+1); rd(f,eP,8*n); rd(f,dlo,8*nq); rd(f,dhi,8*nq);
  int64_t*wr=AL(int64_t,nw+1),*wc=AL(int64_t,nw+1),*xp=AL(int64_t,nx+1),*xq=AL(int64_t,nx+1); double*wl=AL(double,nw+1),*wh=AL(double,nw+1),*xl=AL(double,nx+1),*xh=AL(double,nx+1);
  rd(f,wr,8*nw);rd(f,wc,8*nw);rd(f,wl,8*nw);rd(f,wh,8*nw);rd(f,xp,8*nx);rd(f,xq,8*nx);rd(f,xl,8*nx);rd(f,xh,8*nx);
  for(int64_t i=0;i<nw;i++) if(!(wl[i]<=wh[i])||wr[i]<0||wr[i]>=n||wc[i]<0||wc[i]>=n) return 5;
  for(int64_t i=0;i<nx;i++) if(!(xl[i]<=xh[i])||xp[i]<0||xp[i]>=n||xq[i]<0||xq[i]>=nq) return 5;
  for(int64_t i=0;i<nq;i++) if(!(0<dlo[i]&&dlo[i]<=dhi[i])) return 5;
  int64_t mb=(m+7)/8*8; double*w=AL(double,mb); memset(w,0,8*mb); rd(f,w,8*m); double*V=AL(double,n*mb); memset(V,0,8*n*mb);
  for(int64_t i=0;i<n;i++) rd(f,V+i*mb,8*m);
  fclose(f);
  for(int64_t i=0;i<n*mb;i++) if(!(fabs(V[i])<1e3)) return 6;
  D*Yl=AL(D,nq+1),*Yh=AL(D,nq+1),*Ul=AL(D,n),*Uh=AL(D,n),*Zl=AL(D,n),*Zh=AL(D,n); D z0=_mm512_setzero_pd();
  double tot=0; double*o1=calloc(mb,8),*o2=calloc(mb,8),*n1=calloc(mb,8),*n2=calloc(mb,8);
  for(int64_t b=0;b<mb;b+=8){
    D wb=_mm512_loadu_pd(w+b);
#define VV(i) _mm512_load_pd(V+(i)*mb+b)
    for(int64_t q=0;q<nq;q++) Yl[q]=Yh[q]=z0;
    for(int64_t i=0;i<n;i++) Ul[i]=Uh[i]=Zl[i]=Zh[i]=z0;
    for(int64_t k=0;k<nx;k++){ D v=VV(xp[k]),nv=NEG(v),a=SET(xl[k]),c=SET(xh[k]); int64_t q=xq[k]; Yh[q]=ADD(Yh[q],MAX(MUL(a,v),MUL(c,v))); Yl[q]=ADD(Yl[q],MAX(MUL(a,nv),MUL(c,nv))); }
    if(mode==0){
      for(int64_t q=0;q<nq;q++){ D a=SET(dlo[q]),c=SET(dhi[q]); Yh[q]=MAX(MUL(Yh[q],a),MUL(Yh[q],c)); Yl[q]=MAX(MUL(Yl[q],a),MUL(Yl[q],c)); }
      for(int64_t k=0;k<nx;k++){ int64_t i=xp[k],q=xq[k]; D a=SET(xl[k]),c=SET(xh[k]),na=SET(-xl[k]),nc=SET(-xh[k]),yh=Yh[q],yl=Yl[q];   /* y in [-yl,yh] */
        /* upper end of [a,c]*[-yl,yh]: max(a*yh, c*yh, (-a)*yl, (-c)*yl); upper end of the negative: max(a*yl,c*yl,(-a)*yh,(-c)*yh) */
        Zh[i]=ADD(Zh[i],MAX(MAX(MUL(a,yh),MUL(c,yh)),MAX(MUL(na,yl),MUL(nc,yl)))); Zl[i]=ADD(Zl[i],MAX(MAX(MUL(a,yl),MUL(c,yl)),MAX(MUL(na,yh),MUL(nc,yh)))); }
    }
    for(int64_t k=0;k<nw;k++){ int64_t i=wr[k]; D v=VV(wc[k]),nv=NEG(v),a=SET(wl[k]),c=SET(wh[k]); Uh[i]=ADD(Uh[i],MAX(MUL(a,v),MUL(c,v))); Ul[i]=ADD(Ul[i],MAX(MUL(a,nv),MUL(c,nv))); }
    D s=z0,xs=z0,vh=z0,vl=z0;
    for(int64_t i=0;i<n;i++){
      D v=VV(i),nv=NEG(v), kh=ADD(ADD(SET(eP[i]),SET(chi)),NEG(wb)), kl=ADD(ADD(SET(-eP[i]),SET(-clo)),wb);          /* k=eP+c-w in [-kl,kh] */
      D rh=MAX(MUL(kh,v),MUL(kl,nv)), rl=MAX(MUL(kh,nv),MUL(kl,v));                                                    /* k*v */
      /* minus lam*U: upper end of -lam*[-Ul,Uh] is lam*Ul (max over both ends of lam); lower similarly */
      D a=SET(llo),c=SET(lhi); rh=ADD(rh,MAX(MUL(a,Ul[i]),MUL(c,Ul[i]))); rl=ADD(rl,MAX(MUL(a,Uh[i]),MUL(c,Uh[i])));
      if(mode==0){ a=SET(Llo);c=SET(Lhi); rh=ADD(rh,MAX(MUL(a,Zl[i]),MUL(c,Zl[i]))); rl=ADD(rl,MAX(MUL(a,Zh[i]),MUL(c,Zh[i]))); }
      D g=MAX(rh,rl); s=FMA(g,g,s); vh=FMA(v,v,vh); vl=FMA(nv,v,vl);
    }
    if(mode==1){ for(int64_t q=0;q<nq;q++){ D g=MAX(Yh[q],Yl[q]); xs=FMA(g,g,xs);} xs=MUL(xs,SET(Lhi)); _mm512_storeu_pd(o1+b,s); _mm512_storeu_pd(o2+b,xs); _mm512_storeu_pd(n1+b,NEG(vl)); _mm512_storeu_pd(n2+b,vh); }
    else tot=uadd(tot,hsum(s));
  }
  FILE*g=fopen(av[2],"wb");
  if(mode==1){ for(int64_t k=0;k<m;k++){ double t[4]={o1[k],o2[k],n1[k],n2[k]}; fwrite(t,8,4,g);} fclose(g); return 0; }
  if(m!=n) return 7;
  /* Gram matrix: columns stored contiguously, padded; upper bounds of +-(V^T V)_{ij} */
  int64_t np=(n+7)/8*8; double*C=AL(double,m*np); memset(C,0,8*m*np); for(int64_t i=0;i<n;i++) for(int64_t j=0;j<m;j++) C[j*np+i]=V[i*mb+j];
  const int64_t CH=512; double*Gh=calloc(m*m,8),*Gl=calloc(m*m,8);
  for(int64_t r=0;r<np;r+=CH){ int64_t e=r+CH<np?r+CH:np;
    for(int64_t jb=0;jb<m;jb+=64) for(int64_t i=0;i<m&&i<jb+64;i++) for(int64_t j=jb;j<jb+64&&j<m;j+=4){ if(j+3<i) continue;
      int64_t j1=j+1<m?j+1:j,j2=j+2<m?j+2:j,j3=j+3<m?j+3:j; const double*a=C+i*np,*b0=C+j*np,*b1=C+j1*np,*b2=C+j2*np,*b3=C+j3*np;
      D h0=z0,h1=z0,h2=z0,h3=z0,l0=z0,l1=z0,l2=z0,l3=z0;
      for(int64_t k=r;k<e;k+=8){ D x=_mm512_load_pd(a+k),nx_=NEG(x),y0=_mm512_load_pd(b0+k),y1=_mm512_load_pd(b1+k),y2=_mm512_load_pd(b2+k),y3=_mm512_load_pd(b3+k);
        h0=FMA(x,y0,h0);h1=FMA(x,y1,h1);h2=FMA(x,y2,h2);h3=FMA(x,y3,h3);l0=FMA(nx_,y0,l0);l1=FMA(nx_,y1,l1);l2=FMA(nx_,y2,l2);l3=FMA(nx_,y3,l3); }
      D hh[4]={h0,h1,h2,h3},ll[4]={l0,l1,l2,l3}; for(int t=0;t<4&&j+t<m;t++){ Gh[i*m+j+t]=uadd(Gh[i*m+j+t],hsum(hh[t])); Gl[i*m+j+t]=uadd(Gl[i*m+j+t],hsum(ll[t])); } } }
  double d2=0; for(int64_t i=0;i<m;i++) for(int64_t j=i;j<m;j++){ double a=Gh[i*m+j],b=Gl[i*m+j]; if(i==j){a=uadd(a,-1.);b=uadd(b,1.);} double x=a>b?a:b; if(!(x>=0)) return 8; x=umul(x,x); d2=uadd(d2,x); if(i!=j) d2=uadd(d2,x); }
  double rF=usqrt(tot),dF=usqrt(d2); if(!(dF<0.5)) return 9; double wm=0; for(int64_t i=0;i<m;i++) wm=fabs(w[i])>wm?fabs(w[i]):wm;
  double eta=uadd(umul(dF,wm),umul(usqrt(uadd(1.,dF)),rF)); double t[3]={rF,dF,eta}; fwrite(t,8,3,g);
  /* nu_k >= min((w_k-eta)/(1+d),(w_k-eta)/(1-d)), lower end = -(upper end of (eta-w_k)/(1 +- d)) */
  double p1=uadd(1.,dF), m1=-uadd(-1.,dF); /* p1>=1+d, m1<=1-d */
  double prev=-1e300; for(int64_t k=0;k<m;k++){ if(w[k]<prev) return 10; prev=w[k]; double x=uadd(eta,-w[k]); double y= x>=0? udiv(x,m1): udiv(x,p1); double lo=-y; fwrite(&lo,8,1,g); }
  fclose(g); return 0; }
