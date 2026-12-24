// Port a C++ de probador2.py (segundo algoritmo, independiente de bloques.cpp).
// uso: probador3 N k L0 hilos segundos
// Usa TODOS los denominadores 1..N, sin poda p-adica previa y SIN dominancia. Podas: lema de bloques, subsumas, peso, rango, signo.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <thread>
#include <vector>
using namespace std;
typedef long long ll;
struct Op { int v, w; vector<int> sub; vector<int> t; };
struct Lista { int item; vector<int> ids; };
struct Nodo { vector<uint64_t> sig; int tot, w; vector<int> terms; vector<Lista> rem; };
static int N, K, L0, S, W; static double TL;
static vector<vector<Op>> items;
static atomic<bool> fin(false), tarde(false);
static mutex mx; static vector<int> hallado;
static chrono::steady_clock::time_point T0;
static double seg() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }

static bool choca(const vector<uint64_t>& s, const Op& o, int salvo) { // hay sigma en s con sigma + y = 0 (y != salvo)
  for (int y : o.sub) { if (y == salvo) continue; int b = S - y; if (s[b >> 6] >> (b & 63) & 1) return true; }
  return false;
}
static void desplaza(vector<uint64_t>& d, const vector<uint64_t>& s, int k) {
  int a = abs(k), q = a / 64, r = a % 64;
  for (int i = 0; i < W; i++) {
    uint64_t x = 0;
    if (k > 0) { if (i - q >= 0) x = s[i - q] << r; if (r && i - q - 1 >= 0) x |= s[i - q - 1] >> (64 - r); }
    else { if (i + q < W) x = s[i + q] >> r; if (r && i + q + 1 < W) x |= s[i + q + 1] << (64 - r); }
    d[i] |= x;
  }
}
static void rec(Nodo& n, int prof, vector<Nodo>* corte, ll& cont) {
  if (fin) return;
  if ((++cont & 255) == 0 && seg() > TL) { tarde = true; fin = true; return; }
  vector<Lista> nr; int ub = n.w; ll rango = 0; int obj = -n.tot;
  for (auto& L : n.rem) {
    Lista M; M.item = L.item; int mw = 0, mr = 0;
    for (int q : L.ids) {
      const Op& o = items[L.item][q];
      if (o.v == obj) { // cierre: la relacion solo puede ser lo elegido + o
        if (n.w + o.w >= K && !choca(n.sig, o, o.v)) {
          lock_guard<mutex> g(mx); if (!fin) { hallado = n.terms; hallado.insert(hallado.end(), o.t.begin(), o.t.end()); fin = true; } return; }
        continue; // -obj esta en sig: cualquier otro uso contiene una subsuma nula propia
      }
      if (choca(n.sig, o, INT_MIN)) continue;
      M.ids.push_back(q); mw = max(mw, o.w); mr = max(mr, obj > 0 ? o.v : -o.v);
    }
    if (!M.ids.empty()) { ub += mw; rango += mr; nr.push_back(move(M)); }
  }
  if (ub < K || nr.empty() || rango < abs(n.tot)) return;
  if (prof == 0) { Nodo c = n; c.rem = nr; corte->push_back(c); return; }
  size_t b = 0; auto clave = [&](size_t j) { return make_pair((int)nr[j].ids.size(), -abs(items[nr[j].item][nr[j].ids[0]].v)); };
  for (size_t j = 1; j < nr.size(); j++) if (clave(j) < clave(b)) b = j;
  Lista E = nr[b]; nr.erase(nr.begin() + b);
  int mw = 0; for (int q : E.ids) mw = max(mw, items[E.item][q].w);
  Nodo h; h.rem = move(nr);
  for (int q : E.ids) { const Op& o = items[E.item][q];
    if (n.terms.empty() && o.v < 0) continue;
    if (ub - mw + o.w < K) continue;
    h.sig = n.sig; for (int y : o.sub) desplaza(h.sig, n.sig, y);
    h.tot = n.tot + o.v; h.w = n.w + o.w; h.terms = n.terms; h.terms.insert(h.terms.end(), o.t.begin(), o.t.end());
    rec(h, prof - 1, corte, cont); if (fin) return; }
  if (ub - mw >= K) { h.sig = n.sig; h.tot = n.tot; h.w = n.w; h.terms = n.terms; rec(h, prof - 1, corte, cont); }
}

int main(int c, char** a) {
  N = atoi(a[1]); K = atoi(a[2]); L0 = atoi(a[3]); int H = atoi(a[4]); TL = atof(a[5]); T0 = chrono::steady_clock::now();
  vector<pair<ll, vector<int>>> comp;
  for (int n = 1; n <= N; n++) { ll e = n / gcd(n, L0); vector<int> el{n};
    if (e > 1) for (size_t i = 0; i < comp.size();) { if (gcd(comp[i].first, e) > 1) { e = lcm(e, comp[i].first); el.insert(el.end(), comp[i].second.begin(), comp[i].second.end()); comp.erase(comp.begin() + i); } else i++; }
    comp.push_back({e, el}); }
  for (size_t i = 0; i < comp.size(); i++) { ll e = comp[i].first; auto& el = comp[i].second; ll M = e * L0;
    for (int n : el) if (M % n) abort();
    for (size_t j = 0; j < i; j++) if (gcd(e, comp[j].first) != 1) abort();
    if (e > 1 && (int)el.size() >= K) { puts("ERROR k<=bloque"); return 3; }
    vector<Op> ops; vector<int> t;
    function<void(size_t, ll)> gen = [&](size_t j, ll s) {
      if (j == el.size()) { if (t.empty() || s % e) return; vector<ll> ss{0}; set<int> sub;
        for (int x : t) { size_t z = ss.size(); for (size_t q = 0; q < z; q++) { ll y = ss[q] + M / x; ss.push_back(y); if (y % e == 0) sub.insert(y / e); } }
        if (!sub.count(0)) ops.push_back({(int)(s / e), (int)t.size(), vector<int>(sub.begin(), sub.end()), t});
        return; }
      gen(j + 1, s); for (int g : {1, -1}) { t.push_back(g * el[j]); gen(j + 1, s + g * (M / el[j])); t.pop_back(); } };
    gen(0, 0); if (!ops.empty()) items.push_back(ops); }
  S = 0; for (auto& I : items) { int m = 0; for (auto& o : I) for (int y : o.sub) m = max(m, abs(y)); S += m; }
  W = 2 * S / 64 + 1; Nodo r; r.sig.assign(W, 0); r.sig[S >> 6] |= 1ULL << (S & 63); r.tot = r.w = 0;
  printf("probador3 N=%d k=%d L0=%d hilos=%d items=%zu opciones=", N, K, L0, H, items.size());
  for (size_t i = 0; i < items.size(); i++) { printf("%zu ", items[i].size()); Lista l; l.item = i; l.ids.resize(items[i].size()); iota(l.ids.begin(), l.ids.end(), 0); r.rem.push_back(l); }
  printf("S=%d\n", S);
  vector<Nodo> tareas; ll nod = 0; rec(r, 9, &tareas, nod);
  shuffle(tareas.begin(), tareas.end(), mt19937(1));
  atomic<size_t> sig(0), hechas(0); atomic<ll> total(nod); vector<thread> th;
  for (int h = 0; h < H; h++) th.emplace_back([&] { size_t i; while (!fin && (i = sig++) < tareas.size()) { ll q = 0; rec(tareas[i], -1, nullptr, q); total += q; if (!fin) hechas++; } });
  for (auto& x : th) x.join();
  if (!hallado.empty()) { sort(hallado.begin(), hallado.end(), [](int x, int y) { return abs(x) < abs(y); }); printf("  FOUND %zu :", hallado.size()); for (int x : hallado) printf(" %d", x); puts(""); }
  else if (tarde) puts("  TIMEOUT"); else puts(hechas == tareas.size() ? "  INFEASIBLE" : "  ERROR incompleto");
  printf("  tareas=%zu/%zu nodos=%lld t=%.1fs\n", hechas.load(), tareas.size(), total.load(), seg());
}
