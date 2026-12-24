// Utilidades exactas (enteros de 64 bits, sin coma flotante) para Erdos 319.
//   enum_rel : todas las relaciones con signo de tamano <= 2*h que son primitivas.
//   separate : TODOS los subconjuntos propios no vacios de suma 0 (meet-in-the-middle exhaustivo).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
typedef int64_t i64;
typedef uint64_t u64;
struct E { i64 s; u64 m; };
static bool byS(const E&a, const E&b){ return a.s<b.s; }

static void half(const i64*v,int from,int to,vector<E>&o){
  o.clear(); o.reserve((size_t)1<<(to-from)); o.push_back({0,0});
  for(int i=from;i<to;i++){ size_t z=o.size(); for(size_t j=0;j<z;j++) o.push_back({o[j].s+v[i],o[j].m|(1ULL<<i)}); }
  sort(o.begin(),o.end(),byS);
}

extern "C" {
// Devuelve el numero total de subconjuntos no vacios de suma 0 (incluye el total si suma 0).
// En out deja hasta maxout subconjuntos PROPIOS, minimales por inclusion entre los recogidos, de menor a mayor.
i64 separate(int k,const i64*v,int maxout,u64*out,int*nout){
  vector<E>A,B; half(v,0,k/2,A); half(v,k/2,k,B);
  u64 full = k==64? ~0ULL : (1ULL<<k)-1;
  i64 cnt=0; vector<u64> f[65];
  size_t i=0; i64 j=(i64)B.size()-1;
  while(i<A.size()&&j>=0){
    i64 t=A[i].s+B[j].s;
    if(t<0) i++; else if(t>0) j--; else {
      size_t i2=i; while(i2<A.size()&&A[i2].s==A[i].s) i2++;
      i64 j2=j; while(j2>=0&&B[j2].s==B[j].s) j2--;
      for(size_t a=i;a<i2;a++) for(i64 b=j;b>j2;b--){
        u64 m=A[a].m|B[b].m; if(!m) continue; cnt++;
        if(m==full) continue;
        int pc=__builtin_popcountll(m); if(f[pc].size()<200000) f[pc].push_back(m);
      }
      i=i2; j=j2;
    }
  }
  int n=0;
  for(int s=1;s<=k&&n<maxout;s++) for(u64 m:f[s]){
    bool ok=true; for(int q=0;q<n;q++) if((out[q]&m)==out[q]){ok=false;break;}
    if(ok){ out[n++]=m; if(n>=maxout) break; }
  }
  *nout=n; return cnt;
}

// v[i]=L/n_i >0, k<=64. Escribe pares (soporte, positivos) con el elemento de menor indice positivo.
i64 enum_rel(int k,const i64*v,int maxsize,i64 cap,u64*sup,u64*pos){
  int h=(maxsize+1)/2;
  struct R{i64 s;u64 u,p;};
  vector<vector<R>> L(h+1); L[0].push_back({0,0,0});
  for(int z=1;z<=h;z++) for(auto&r:L[z-1]){
    int st= r.u? 64-__builtin_clzll(r.u):0;
    for(int i=st;i<k;i++){ L[z].push_back({r.s+v[i],r.u|1ULL<<i,r.p|1ULL<<i}); L[z].push_back({r.s-v[i],r.u|1ULL<<i,r.p}); }
  }
  for(auto&x:L) sort(x.begin(),x.end(),[](const R&a,const R&b){return a.s<b.s;});
  i64 n=0;
  vector<vector<i64>> idx(k); // relaciones aceptadas indexadas por su menor elemento
  for(int s=2;s<=maxsize;s++){
    int a=s/2,b=s-a; vector<pair<u64,u64>> cand;
    auto&A=L[a];auto&B=L[b]; size_t i=0; i64 j=(i64)B.size()-1;
    while(i<A.size()&&j>=0){
      i64 t=A[i].s+B[j].s;
      if(t<0)i++; else if(t>0)j--; else{
        size_t i2=i; while(i2<A.size()&&A[i2].s==A[i].s)i2++;
        i64 j2=j; while(j2>=0&&B[j2].s==B[j].s)j2--;
        for(size_t x=i;x<i2;x++)for(i64 y=j;y>j2;y--) if(!(A[x].u&B[y].u)){
          // cada relacion sale C(s,a) veces: solo la division con A = los a elementos menores
          if((63-__builtin_clzll(A[x].u))>__builtin_ctzll(B[y].u)) continue;
          u64 u=A[x].u|B[y].u,p=A[x].p|B[y].p;
          if(!(p&(u&-u))) continue;
          cand.push_back({u,p});
        }
        i=i2;j=j2;
      }
    }
    i64 n0=n;
    for(auto&c:cand){
      bool ok=true;
      for(int e=0;e<k&&ok;e++) if(c.first>>e&1) for(i64 q:idx[e]) if((sup[q]&c.first)==sup[q]){
        u64 w=c.second&sup[q]; if(w==pos[q]||w==(sup[q]&~pos[q])){ok=false;break;} }
      if(!ok) continue;
      if(n>=cap) return -1;
      sup[n]=c.first;pos[n]=c.second;n++;
    }
    for(i64 q=n0;q<n;q++) idx[__builtin_ctzll(sup[q])].push_back(q);
    fprintf(stderr,"  relaciones primitivas de tamano %d: %ld\n",s,(long)(n-n0));
  }
  return n;
}
}
