// Verificador independiente (sesion 2). ESTADO: escrito, NO compilado NI ejecutado por el revisor.
//
// Algoritmo: enumera por recursion sobre factorizaciones TODOS los n con phi(n) <= X, y guarda
// el menor n de cada valor. No criba phi, no usa bitset y NO usa la cota de captura N(x):
// la completitud viene de que phi(n)=prod p^(a-1)(p-1) crece al anadir factores (salvo p=2, factor 1).
//
//   g++ -O2 -std=c++17 -Wall -o verif_dfs verif_dfs.cpp
//   ./verif_dfs 10000000        (~100 MB)      ./verif_dfs 100000000   (~1 GB)
//
// Salida: x, V'(x), V(x), y #{n : phi(n) <= x} (OEIS A070243; a(10) = 20) como control.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned long long u64;

static u64 X;
static std::vector<u64> primes, least;  // least[v] = min n con phi(n) = v (0 = no alcanzado)
static std::vector<u64> xs, cnt;        // cnt[i] = numero de n con xs[i-1] < phi(n) <= xs[i]

static void record(u64 f, u64 n) {
  if (!least[f] || n < least[f]) least[f] = n;
  cnt[std::lower_bound(xs.begin(), xs.end(), f) - xs.begin()]++;
}

static void go(size_t i, u64 f, u64 n) {  // anade primos de indice >= i
  for (size_t j = i; j < primes.size(); j++) {
    const u64 p = primes[j];
    if (f * (p - 1) > X) break;
    for (u64 g = f * (p - 1), m = n * p; g <= X; g *= p, m *= p) {
      record(g, m);
      go(j + 1, g, m);
    }
  }
}

int main(int argc, char** argv) {
  X = argc > 1 ? strtoull(argv[1], nullptr, 10) : 10000000ULL;
  if (X < 1 || X > 2000000000ULL) { fprintf(stderr, "X fuera de rango\n"); return 2; }
  {
    std::vector<char> comp(X + 2, 0);  // primos hasta X+1
    for (u64 i = 2; i <= X + 1; i++) {
      if (comp[i]) continue;
      primes.push_back(i);
      for (u64 j = i * i; j <= X + 1; j += i) comp[j] = 1;
    }
  }
  for (u64 c : {1ULL, 2ULL, 3ULL}) if (c <= X) xs.push_back(c);
  for (u64 p = 10; p <= X; p *= 10)
    for (u64 k : {1ULL, 2ULL, 5ULL}) if (k * p <= X) xs.push_back(k * p);
  xs.push_back(X);
  std::sort(xs.begin(), xs.end());
  xs.erase(std::unique(xs.begin(), xs.end()), xs.end());
  least.assign(X + 1, 0);
  cnt.assign(xs.size(), 0);
  record(1, 1);
  go(0, 1, 1);
  u64 total = 0;
  printf("x,Vprime,V,A070243\n");
  for (size_t i = 0; i < xs.size(); i++) {
    u64 v = 0, vp = 0;
    for (u64 t = 1; t <= xs[i]; t++) if (least[t]) { v++; vp += least[t] <= xs[i]; }
    total += cnt[i];
    printf("%llu,%llu,%llu,%llu\n", xs[i], vp, v, total);
  }
  return 0;
}
