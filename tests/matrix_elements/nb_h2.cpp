#include <array>
#include <map>
#include <functional>
#include <set>
#define main rig_main
#include "../../src/cells/rig.cpp"
#undef main
int main(int argc,char**argv){ load(argv[1]); zob(); static u64 h[4096]; int n; if(scanf("%d",&n)!=1)return 1;
  for(int i=0;i<n;i++){ S s; memset(&s,0,sizeof s); for(int e=0;e<NE;e++){int v; if(scanf("%d",&v)!=1)return 1; s.j[e]=v;} admissible(s); hashes(s,h);
    nb(s,h,[&](int sn,u64 num,u64 den,const S&t,const u64*){printf("%d %d %llu %llu",i,sn,(unsigned long long)num,(unsigned long long)den); for(int e=0;e<NE;e++)printf(" %d",t.j[e]); printf(" %d\n",elec8(t));}); } }
