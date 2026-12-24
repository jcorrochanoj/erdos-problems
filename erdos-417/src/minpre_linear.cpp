// Implementation B: single-threaded linear (Euler) sieve of phi over n = 1..L, then the
// least-preimage array M(v) = min{ n <= L : phi(n) = v } for every value v <= X.
//
//   V'(c) = #{ v : M(v) <= c }                 (for c <= min(X, L))
//   V(c)  = #{ v <= c : M(v) exists }          (valid when L >= capture bound of c)
//
// This shares no code with implementation A (no segmentation, no bitset, no popcount,
// different phi recurrence, different counting).
//
// Usage: minpre_linear L X out.csv [small.csv]
//   small.csv (optional): V'(n), V(n) for n = 1..10000 (for the OEIS b-file comparison)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <chrono>
#include <sys/resource.h>

typedef unsigned long long u64;
typedef uint32_t u32;

static u64 cap_bound(u64 x) {  // floor(x * prod p/(p-1)) over the first K primes, prod(p-1) <= x
  const u64 P[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
  unsigned __int128 a = 1, b = 1;
  for (u64 p : P) {
    if (b * (p - 1) > x) break;
    b *= p - 1;
    a *= p;
  }
  return (u64)(a * x / b);
}

int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s L X out.csv [small.csv]\n", argv[0]); return 2; }
  u64 L = strtoull(argv[1], nullptr, 10), X = strtoull(argv[2], nullptr, 10);
  if (L >= 4294967295ULL || X > L) { fprintf(stderr, "need X <= L < 2^32-1\n"); return 2; }
  auto t0 = std::chrono::steady_clock::now();

  std::vector<u32> phi(L + 1, 0);
  std::vector<u32> pr;
  phi[1] = 1;
  for (u64 i = 2; i <= L; i++) {
    if (phi[i] == 0) { phi[i] = (u32)(i - 1); pr.push_back((u32)i); }
    for (u32 p : pr) {
      u64 ip = (u64)p * i;
      if (ip > L) break;
      if (i % p == 0) { phi[ip] = phi[i] * p; break; }
      phi[ip] = phi[i] * (p - 1);
    }
  }
  std::vector<u32>().swap(pr);
  u64 sumphi = 0;
  for (u64 n = 1; n <= L; n++) sumphi += phi[n];

  // least preimage, indexed by v (dense array over all v <= X, odd values included)
  std::vector<u32> M(X + 1, 0);
  for (u64 n = 1; n <= L; n++) {
    u32 v = phi[n];
    if (v <= X && M[v] == 0) M[v] = (u32)n;
  }
  std::vector<u32>().swap(phi);
  u64 odd = 0;
  for (u64 v = 3; v <= X; v += 2) odd += (M[v] != 0);

  std::vector<u64> cps;
  for (u64 c = 1; c <= 10000 && c <= X; c++) cps.push_back(c);
  for (u64 p = 10000; p <= X; p *= 10)
    for (u64 m : {1ULL, 2ULL, 5ULL})
      if (m * p <= X && m * p > 10000) cps.push_back(m * p);
  cps.push_back(5000000);
  cps.push_back(X);
  std::sort(cps.begin(), cps.end());
  cps.erase(std::unique(cps.begin(), cps.end()), cps.end());
  while (!cps.empty() && cps.back() > X) cps.pop_back();

  // histogram: each attained value v contributes to V'(c) for c >= M(v) and to V(c) for c >= v
  std::vector<u64> hVp(cps.size() + 1, 0), hV(cps.size() + 1, 0);
  for (u64 v = 1; v <= X; v++) {
    if (!M[v]) continue;
    hVp[std::lower_bound(cps.begin(), cps.end(), (u64)M[v]) - cps.begin()]++;
    hV[std::lower_bound(cps.begin(), cps.end(), v) - cps.begin()]++;
  }
  FILE* f = fopen(argv[3], "w");
  fprintf(f, "x,Vprime,V,E,capture_bound,V_valid\n");
  u64 a = 0, b = 0;
  for (size_t i = 0; i < cps.size(); i++) {
    a += hVp[i];
    b += hV[i];
    bool ok = L >= cap_bound(cps[i]);
    fprintf(f, "%llu,%llu,%llu,%lld,%llu,%d\n", cps[i], a, ok ? b : 0ULL, ok ? (long long)(b - a) : 0LL,
            cap_bound(cps[i]), ok ? 1 : 0);
  }
  fclose(f);
  if (argc > 4) {  // dense table for n = 1..10000 computed straight from M (no histogram)
    FILE* g = fopen(argv[4], "w");
    fprintf(g, "n,Vprime,V\n");
    u64 lim = std::min<u64>(10000, X);
    for (u64 n = 1; n <= lim; n++) {
      u64 vp = 0, vv = 0;
      for (u64 v = 1; v <= X && v <= n * 1ULL; v++) vv += (M[v] != 0);
      for (u64 v = 1; v <= n; v++) vp += (M[v] != 0 && M[v] <= n);  // phi(m) <= m <= n
      fprintf(g, "%llu,%llu,%llu\n", n, vp, (L >= cap_bound(n)) ? vv : 0ULL);
    }
    fclose(g);
  }
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  fprintf(stderr, "SUMMARY L=%llu X=%llu sumphi_le_L_mod2^64=%llu odd_values_gt1=%llu time=%.1fs maxrss_MiB=%.0f\n", L, X,
          sumphi, odd, t, ru.ru_maxrss / 1024.0);
  return odd ? 1 : 0;
}
