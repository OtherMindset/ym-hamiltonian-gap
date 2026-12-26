/* SU(2) lattice gauge theory on an n1 x n2 x n3 torus. Weight: spatial plaquettes exp(-bs*v), v=2-tr U;
   temporal plaquettes either exp(-bt*v) or a tabulated class function (heat kernel), function of c=tr U/2.
   Estimates < d(log weight)/dB >, the derivative of log Z along a path in B.
   One update: heat bath for a linear effective action, corrected by an accept step (exact for Wilson), then an
   over-relaxation step with an accept step. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
typedef struct{double a,b,c,d;} Q;
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double U01(void){return ((nx()>>11)+0.5)*(1.0/9007199254740992.0);}
static uint64_t sm(uint64_t*x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline Q mul(Q x,Q y){Q r={x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a};return r;}
static inline Q cj(Q x){Q r={x.a,-x.b,-x.c,-x.d};return r;}
static inline double dot(Q x,Q y){return x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d;}
#define NT 16384
static double tab[NT+2],dtab[NT+2];
static inline double look(const double*T,double c){double x=(c+1)*0.5*NT;if(x<0)x=0;if(x>=NT)x=NT-1e-9;int i=(int)x;double f=x-i;return T[i]*(1-f)+T[i+1]*f;}
static int N[3],V; static Q*u; static int*up,*dn;
#define L(x,m) u[3*(x)+(m)]
int main(int argc,char**argv){
  /* n1 n2 n3 kind bs dbs bt therm meas seed blocks [table] ; kind 0: Wilson, 1: table. Prints mean and error of derivative */
  N[0]=atoi(argv[1]);N[1]=atoi(argv[2]);N[2]=atoi(argv[3]);int kind=atoi(argv[4]);double bs=atof(argv[5]),dbs=atof(argv[6]),bt=atof(argv[7]);
  long th=atol(argv[8]),me=atol(argv[9]);uint64_t sd=strtoull(argv[10],0,10);int nb=atoi(argv[11]);for(int i=0;i<4;i++)s[i]=sm(&sd);
  if(kind){FILE*f=fopen(argv[12],"rb");if(fread(tab,8,NT+1,f)!=NT+1||fread(dtab,8,NT+1,f)!=NT+1)return 2;fclose(f);tab[NT+1]=tab[NT];dtab[NT+1]=dtab[NT];}
  V=N[0]*N[1]*N[2];u=malloc(3*V*sizeof(Q));up=malloc(3*V*sizeof(int));dn=malloc(3*V*sizeof(int));
  for(int z=0;z<N[2];z++)for(int y=0;y<N[1];y++)for(int x=0;x<N[0];x++){int i=x+N[0]*(y+N[1]*z);
    up[3*i]=(x+1)%N[0]+N[0]*(y+N[1]*z);dn[3*i]=(x+N[0]-1)%N[0]+N[0]*(y+N[1]*z);
    up[3*i+1]=x+N[0]*((y+1)%N[1]+N[1]*z);dn[3*i+1]=x+N[0]*((y+N[1]-1)%N[1]+N[1]*z);
    up[3*i+2]=x+N[0]*(y+N[1]*((z+1)%N[2]));dn[3*i+2]=x+N[0]*(y+N[1]*((z+N[2]-1)%N[2]));}
  Q one={1,0,0,0};for(int i=0;i<3*V;i++)u[i]=one;
  double*bl=calloc(nb,8);long acc=0,tot=0,per=me/nb;me=per*nb;
  for(long it=-th;it<me;it++){
    for(int x=0;x<V;x++)for(int m=0;m<3;m++){
      Q st[4];int tp[4];int k=0;Q A={0,0,0,0};
      for(int nu=0;nu<3;nu++)if(nu!=m){int xm=up[3*x+m],xn=up[3*x+nu],xd=dn[3*x+nu],xmd=dn[3*xm+nu];
        /* tr U_m(x) S = 2 dot(U, conj S); store conj S */
        Q a=mul(mul(L(x,nu),L(xn,m)),cj(L(xm,nu)));Q b=mul(mul(cj(L(xd,nu)),L(xd,m)),L(xmd,nu));
        int t=(m==2||nu==2);st[k]=a;tp[k++]=t;st[k]=b;tp[k++]=t;}
      for(int i=0;i<4;i++){double w=2*(tp[i]?bt:bs);A.a+=w*st[i].a;A.b+=w*st[i].b;A.c+=w*st[i].c;A.d+=w*st[i].d;}
      double nn=sqrt(dot(A,A));Q old=L(x,m);
      double R0=0; if(kind)for(int i=0;i<4;i++)if(tp[i]){double c=dot(old,st[i]);R0+=look(tab,c)-2*bt*c;}
      /* heat bath for exp(nn * x0) sqrt(1-x0^2) */
      double x0;
      if(nn<1e-12){double g;do{x0=2*U01()-1;g=U01();}while(g*g>1-x0*x0);}
      else if(nn>1.7){double d;do{double r1=1-U01()*0.999999999999,r2=U01(),r3=cos(2*M_PI*U01());d=-(log(r1)+r3*r3*log(r2))/nn;double g=U01();if(g*g<=1-0.5*d&&d<=2)break;}while(1);x0=1-d;}
      else{double e=exp(-2*nn);double g;do{x0=1+log(e+(1-e)*U01())/nn;g=U01();}while(g*g>1-x0*x0);}
      double r=sqrt(fabs(1-x0*x0)),cz=2*U01()-1,sz=sqrt(1-cz*cz),ph=2*M_PI*U01();Q h={x0,r*sz*cos(ph),r*sz*sin(ph),r*cz};
      Q Ah; if(nn<1e-12)Ah=one;else{Ah.a=A.a/nn;Ah.b=A.b/nn;Ah.c=A.c/nn;Ah.d=A.d/nn;}
      Q nw=mul(h,Ah);int ok=1;double R1=0;
      if(kind){for(int i=0;i<4;i++)if(tp[i]){double c=dot(nw,st[i]);R1+=look(tab,c)-2*bt*c;} if(R1<R0&&U01()>=exp(R1-R0))ok=0;}
      tot++;if(ok){acc++;old=nw;R0=R1;}
      /* over-relaxation: reflect in the direction of A */
      if(nn>1e-12){double p=2*dot(old,Ah);Q o={p*Ah.a-old.a,p*Ah.b-old.b,p*Ah.c-old.c,p*Ah.d-old.d};ok=1;
        if(kind){R1=0;for(int i=0;i<4;i++)if(tp[i]){double c=dot(o,st[i]);R1+=look(tab,c)-2*bt*c;} if(R1<R0&&U01()>=exp(R1-R0))ok=0;}
        if(ok)old=o;}
      double z=1/sqrt(dot(old,old));old.a*=z;old.b*=z;old.c*=z;old.d*=z;L(x,m)=old;
    }
    if(it>=0){double E=0;
      for(int x=0;x<V;x++)for(int m=0;m<3;m++)for(int nu=m+1;nu<3;nu++){
        Q a=mul(L(x,m),L(up[3*x+m],nu)),b=mul(L(x,nu),L(up[3*x+nu],m));double c=dot(a,b);
        if(nu==2&&kind)E+=look(dtab,c);else E+=-dbs*(2-2*c);}
      bl[it/per]+=E/per;}
  }
  double m1=0,m2=0;for(int i=0;i<nb;i++)m1+=bl[i]/nb;for(int i=0;i<nb;i++)m2+=(bl[i]-m1)*(bl[i]-m1);
  printf("%.10g %.6g %.4f\n",m1,sqrt(m2/(nb-1.0)/nb),(double)acc/tot);return 0;}
