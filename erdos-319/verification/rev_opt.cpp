// REVISOR: comprobador de optimalidad escrito desde cero (no deriva de bloques.cpp ni probador3.cpp).
// uso: rev_opt K hilos segundos N [N ...]   -> para cada N: hay relacion primitiva en {1..N} con >= K terminos?
//      si K = 0: para cada N se pasan pares N:K
// Usa TODOS los denominadores 1..N (sin poda previa de "activos", sin dominancia).
// Agrupacion: L=2520. Para cada primo p, G_p = {n<=N : v_p(n) > v_p(L)}. Se comprueba que cada n esta en a lo sumo
// un G_p; entonces en toda suma nula la parte de G_p es p-entera respecto de L (valoracion p-adica: todos los demas
// terminos tienen v_p(1/n) >= -v_p(L)) y por tanto esta en (1/L)Z. Lo mismo para cada subsuma nula.
// Poda propia: "presupuesto de perdida": holgura = cota de peso - K; opciones que pierden mas que la holgura fuera.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <set>
#include <thread>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef long long ll;
const int L = 2520, MW = 512;
struct Op { int v, w; vector<int> sub, t; };
struct Grp { vector<Op> o; };
struct Frame { u64 s[MW]; vector<vector<int>> ids; vector<int> br; };
struct Job { vector<u64> s; int tot, w; vector<int> terms; vector<vector<int>> ids; };

static vector<Grp> g; static int G, S, W, K; static double TL;
static atomic<bool> stop_(false), late(false); static mutex mu; static vector<int> sol;
static chrono::steady_clock::time_point T0;
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }

static inline bool in(const u64* s, int x) { int b = x + S; if (b < 0 || b >= W * 64) { fprintf(stderr, "FUERA DE RANGO\n"); abort(); } return s[b >> 6] >> (b & 63) & 1; }
static void add(u64* d, const u64* s, int k) { // d |= s<<k (k con signo)
  int W0 = W;
  if (k >= 0) { int q = k / 64, r = k % 64; for (int i = W0 - 1; i >= q; i--) { u64 x = s[i - q] << r; if (r && i > q) x |= s[i - q - 1] >> (64 - r); d[i] |= x; } }
  else { k = -k; int q = k / 64, r = k % 64; for (int i = 0; i + q < W0; i++) { u64 x = s[i + q] >> r; if (r && i + q + 1 < W0) x |= s[i + q + 1] << (64 - r); d[i] |= x; } }
}

struct Worker {
  vector<Frame> f; vector<int> terms; ll nodes = 0; vector<Job>* out = nullptr; int cut = -1;
  Worker() : f(G + 2) { for (auto& x : f) x.ids.resize(G); }
  void found(const Op& o) { lock_guard<mutex> l(mu); if (sol.empty()) { sol = terms; sol.insert(sol.end(), o.t.begin(), o.t.end()); } stop_ = true; }
  // f[d].s = subsumas (con la vacia); f[d].ids = candidatas heredadas
  void go(int d, int tot, int w) {
    if (stop_) return;
    if ((++nodes & 1023) == 0 && el() > TL) { late = true; stop_ = true; return; }
    Frame& F = f[d]; bool root = terms.empty();
    int mw[64], ub = w;
    for (int i = 0; i < G; i++) { mw[i] = 0; auto& A = F.ids[i]; if (A.empty()) continue; size_t z = 0;
      for (int q : A) { const Op& o = g[i].o[q];
        if (!root && o.v == -tot) { // toda extension con o cierra ya: comprobar y descartar
          if (w + o.w >= K) { bool ok = true; for (int x : o.sub) if (x != -tot && in(F.s, -x)) { ok = false; break; } if (ok) { found(o); return; } }
          continue; }
        bool ok = true; for (int x : o.sub) if (in(F.s, -x)) { ok = false; break; }
        if (!ok) continue;
        A[z++] = q; mw[i] = max(mw[i], o.w); }
      A.resize(z); ub += mw[i]; }
    int sl = ub - K; if (sl < 0) return;
    ll pos = 0, neg = 0; int b = -1; ll bk = 1LL << 60;
    for (int i = 0; i < G; i++) { auto& A = F.ids[i]; if (A.empty()) continue; size_t z = 0; int mp = 0, mn = 0;
      for (int q : A) { const Op& o = g[i].o[q]; if (mw[i] - o.w > sl) continue; A[z++] = q; mp = max(mp, o.v); mn = min(mn, o.v); }
      A.resize(z); if (mw[i] > sl) { // obligatorio: no vale 0
        int lo = 1 << 30, hi = -(1 << 30); for (int q : A) { lo = min(lo, g[i].o[q].v); hi = max(hi, g[i].o[q].v); } mp = hi; mn = lo; }
      pos += mp; neg += mn;
      ll key = ((ll)z + (mw[i] <= sl)) * 100000 - max(abs(mp), abs(mn)); if (key < bk) { bk = key; b = i; } }
    if (b < 0) return;
    if (tot + pos < 0 || tot + neg > 0) return;
    if (d == cut) { Job j; j.s.assign(F.s, F.s + W); j.tot = tot; j.w = w; j.terms = terms; j.ids = F.ids; out->push_back(j); return; }
    F.br = F.ids[b]; Frame& H = f[d + 1];
    for (int q : F.br) { const Op& o = g[b].o[q]; if (root && o.v < 0) continue;
      memcpy(H.s, F.s, W * 8); for (int x : o.sub) add(H.s, F.s, x);
      for (int i = 0; i < G; i++) if (i != b) H.ids[i] = F.ids[i]; else H.ids[i].clear();
      size_t z = terms.size(); terms.insert(terms.end(), o.t.begin(), o.t.end());
      go(d + 1, tot + o.v, w + o.w); terms.resize(z); if (stop_) return; }
    if (mw[b] <= sl) { memcpy(H.s, F.s, W * 8); for (int i = 0; i < G; i++) if (i != b) H.ids[i] = F.ids[i]; else H.ids[i].clear(); go(d + 1, tot, w); }
  }
};

static int vp(int n, int p) { int k = 0; while (n % p == 0) n /= p, k++; return k; }
static void run(int N, int k, int H) {
  K = k; g.clear(); sol.clear(); stop_ = false; late = false; T0 = chrono::steady_clock::now();
  vector<char> used(N + 1, 0); vector<vector<int>> P;
  for (int p = 2; p <= N; p++) { bool pr = true; for (int q = 2; q * q <= p; q++) if (p % q == 0) pr = false; if (!pr) continue;
    vector<int> B; for (int n = p; n <= N; n += p) if (vp(n, p) > vp(L, p)) { if (used[n]) { puts("ERROR solape"); exit(4); } used[n] = 1; B.push_back(n); }
    if (!B.empty()) P.push_back(B); }
  for (int n = 1; n <= N; n++) if (!used[n]) { if (L % n) { puts("ERROR divisor"); exit(4); } P.push_back({n}); }
  bool inner = false;
  for (auto& B : P) { ll M = L; for (int n : B) M = M / __gcd(M, (ll)n) * n; ll e = M / L; int m = B.size(); Grp X; ll tot = 1; for (int i = 0; i < m; i++) tot *= 3;
    for (ll c = 1; c < tot; c++) { vector<int> t; ll y = c, s = 0; for (int i = 0; i < m; i++, y /= 3) if (y % 3) { int n = y % 3 == 1 ? B[i] : -B[i]; t.push_back(n); s += M / n; }
      if (s % e) continue; int q = t.size(); vector<ll> a(1u << q, 0); set<int> U; int zeros = 0;
      for (unsigned z = 1; z < (1u << q); z++) { int l = 31 - __builtin_clz(z); a[z] = a[z ^ (1u << l)] + M / t[l]; if (a[z] == 0) zeros++; else if (a[z] % e == 0) U.insert(a[z] / e); }
      if (zeros == 1 && s == 0 && q >= K) { inner = true; sol = t; } // relacion primitiva dentro del grupo
      if (zeros) continue;
      X.o.push_back({(int)(s / e), q, vector<int>(U.begin(), U.end()), t}); }
    if (!X.o.empty()) g.push_back(X); }
  G = g.size(); S = 0; for (auto& X : g) { int m = 0; for (auto& o : X.o) for (int x : o.sub) m = max(m, abs(x)); S += m; }
  W = (2 * S) / 64 + 1; if (W > MW || G > 64) { puts("ERROR tamano"); exit(4); }
  size_t no = 0; for (auto& X : g) no += X.o.size();
  vector<Job> J; ll nod = 0;
  if (!inner && G) { Worker R; R.out = &J; R.cut = 9; memset(R.f[0].s, 0, W * 8); R.f[0].s[S >> 6] |= 1ULL << (S & 63);
    for (int i = 0; i < G; i++) { R.f[0].ids[i].clear(); for (int q = 0; q < (int)g[i].o.size(); q++) R.f[0].ids[i].push_back(q); }
    R.go(0, 0, 0); nod += R.nodes; }
  atomic<size_t> nx(0), done(0); atomic<ll> tn(nod); vector<thread> th;
  for (int h = 0; h < H; h++) th.emplace_back([&] { Worker w; size_t i; while (!stop_ && (i = nx++) < J.size()) { Job& j = J[(i * 7919) % J.size()]; if (J.size() % 7919 == 0) { puts("ERROR permutacion"); exit(4); }
      copy(j.s.begin(), j.s.end(), w.f[0].s); w.f[0].ids = j.ids; w.terms = j.terms; ll n0 = w.nodes; w.go(0, j.tot, j.w); tn += w.nodes - n0; if (!stop_) done++; } });
  for (auto& x : th) x.join();
  const char* r = !sol.empty() ? "FOUND" : late ? "TIMEOUT" : done == J.size() ? "INFEASIBLE" : "ERROR";
  printf("N=%d K=%d %s grupos=%d opciones=%zu tareas=%zu/%zu nodos=%lld t=%.1fs", N, K, r, G, no, done.load(), J.size(), tn.load(), el());
  if (!sol.empty()) { printf(" :"); for (int x : sol) printf(" %d", x); } puts(""); fflush(stdout);
}
int main(int c, char** a) { int k = atoi(a[1]), H = atoi(a[2]); TL = atof(a[3]);
  for (int i = 4; i < c; i++) { int N = atoi(a[i]), kk = k; if (char* p = strchr(a[i], ':')) kk = atoi(p + 1); run(N, kk, H); } }
