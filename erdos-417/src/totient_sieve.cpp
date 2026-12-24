// Implementation A: segmented, multithreaded totient sieve + atomic bitset of attained values.
//
//   V'(x) = #{ phi(m) : 1 <= m <= x }            (OEIS A061070)
//   V(x)  = #{ v <= x : v = phi(m) for some m }  (OEIS A264810; V(10^n) = A221283)
//
// Usage: totient_sieve X [--nmax N] [--threads T] [--seg S] [--spot-every K] [--out file.csv]
//
// Phase 1 sieves n = 1..X in blocks delimited by the checkpoints c; after all n <= c
// are processed, V'(c) = popcount of the value bitset restricted to values <= c
// (phi(n) <= n, so every value seen so far is <= c).
// Phase 2 sieves n = X+1..N, N = floor(X*R(X)) by default (capture bound, see README),
// marking only values <= X. Afterwards V(c) = popcount of bits for values <= c, valid
// whenever N >= cap(c).
// The bitset stores only the value 1 and even values (phi(n) is even for n >= 3):
// value v -> bit v>>1.
// Invariants reported: sum_{n<=X} phi(n) and sum_{n<=N} phi(n) (mod 2^64), to be compared
// with an independent summatory-totient computation; trial-division spot checks of phi(n).
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <omp.h>
#include <sys/resource.h>

typedef unsigned long long u64;
typedef unsigned __int128 u128;

static std::vector<u64> primes, invp;
static std::atomic<u64>* bits = nullptr;
static u64 X = 0, NWORDS = 0;

static double now() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

static u64 inv64(u64 a) {  // inverse of odd a modulo 2^64 (Newton)
  u64 x = a;                // correct to 3 bits
  for (int i = 0; i < 6; i++) x *= 2 - a * x;
  return x;
}

// floor(x * prod_{i<=K} p_i/(p_i-1)), K = max{k : prod_{i<=k}(p_i-1) <= x}
static u64 capture_bound(u64 x) {
  static const u64 P[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67};
  u128 num = 1, den = 1;
  for (u64 p : P) {
    if (den * (p - 1) > x) break;
    den *= (p - 1);
    num *= p;
  }
  return (u64)((u128)x * num / den);
}

static u64 phi_trial(u64 n) {  // independent check: plain trial division
  u64 r = n, m = n;
  for (u64 d = 2; d * d <= m; d += (d == 2 ? 1 : 2)) {
    if (m % d == 0) {
      while (m % d == 0) m /= d;
      r -= r / d;
    }
  }
  if (m > 1) r -= r / m;
  return r;
}

struct Acc {
  u64 sum = 0, oddbad = 0, spots = 0, spotbad = 0;
};

// Sieve phi over [lo, hi), mark values; mark_all: mark every value, else only v <= X.
static void segment(u64 lo, u64 hi, bool mark_all, u64* phi, u64* rem, Acc& acc, bool spot) {
  const u64 len = hi - lo;
  for (u64 i = 0; i < len; i++) phi[i] = rem[i] = lo + i;
  const u64 top = hi - 1;
  for (size_t k = 0; k < primes.size(); k++) {
    const u64 p = primes[k];
    if (p * p > top) break;
    u64 start = (lo + p - 1) / p * p;
    if (p == 2) {
      for (u64 j = start - lo; j < len; j += 2) { rem[j] >>= 1; phi[j] -= phi[j] >> 1; }
      for (u64 pk = 4; pk <= top; pk *= 2) {
        for (u64 j = (lo + pk - 1) / pk * pk - lo; j < len; j += pk) rem[j] >>= 1;
        if (pk > top / 2) break;
      }
    } else {
      const u64 ip = invp[k];
      for (u64 j = start - lo; j < len; j += p) { rem[j] *= ip; phi[j] -= phi[j] * ip; }
      for (u64 pk = p * p; pk <= top; pk *= p) {
        for (u64 j = (lo + pk - 1) / pk * pk - lo; j < len; j += pk) rem[j] *= ip;
        if (pk > top / p) break;
      }
    }
  }
  u64 sum = 0, oddbad = 0;
  for (u64 i = 0; i < len; i++) {
    u64 r = rem[i], v = phi[i];
    // r is a prime > sqrt(top) and r | v exactly (r = 2 only happens for n = 2 when top < 4)
    if (r > 1) v -= (r == 2) ? (v >> 1) : v * inv64(r);
    sum += v;
    if (mark_all || v <= X) {
      if ((v & 1) && v != 1) { oddbad++; continue; }
      u64 idx = v >> 1, w = idx >> 6, m = 1ULL << (idx & 63);
      if (!(bits[w].load(std::memory_order_relaxed) & m)) bits[w].fetch_or(m, std::memory_order_relaxed);
    }
    phi[i] = v;
  }
  acc.sum += sum;
  acc.oddbad += oddbad;
  if (spot) {
    u64 i = (lo * 0x9E3779B97F4A7C15ULL >> 17) % len;
    acc.spots++;
    if (phi_trial(lo + i) != phi[i]) acc.spotbad++;
  }
}

static u64 SEG = 1 << 20, SPOT_EVERY = 64;
static u64 seg_counter = 0;

// Process n in [a, b] (inclusive); returns accumulators.
static void process(u64 a, u64 b, bool mark_all, Acc& tot, double t0, const char* tag) {
  if (a > b) return;
  u64 nseg = (b - a) / SEG + 1;
  u64 base_counter = seg_counter;
  seg_counter += nseg;
  u64 done = 0;
  double last = now();
  if (nseg == 1) {  // small range: run in the calling thread, no team start-up
    static thread_local u64* p1 = nullptr;
    static thread_local u64* r1 = nullptr;
    if (!p1) { p1 = new u64[SEG]; r1 = new u64[SEG]; }
    segment(a, b + 1, mark_all, p1, r1, tot, base_counter % SPOT_EVERY == 0);
    return;
  }
#pragma omp parallel
  {
    static thread_local u64* phi = nullptr;  // allocated once per thread, never zeroed
    static thread_local u64* rem = nullptr;
    if (!phi) { phi = new u64[SEG]; rem = new u64[SEG]; }
    Acc acc;
#pragma omp for schedule(dynamic, 1) nowait
    for (u64 s = 0; s < nseg; s++) {
      u64 lo = a + s * SEG;
      u64 hi = std::min(b + 1, lo + SEG);
      segment(lo, hi, mark_all, phi, rem, acc, (base_counter + s) % SPOT_EVERY == 0);
      if (nseg > 1000) {
        u64 d;
#pragma omp atomic capture
        d = ++done;
        if (omp_get_thread_num() == 0 && now() - last > 60) {
          last = now();
          fprintf(stderr, "[%s] %.1f%% of [%llu,%llu]  elapsed %.0fs\n", tag, 100.0 * d / nseg, a, b, now() - t0);
        }
      }
    }
#pragma omp critical
    {
      tot.sum += acc.sum;
      tot.oddbad += acc.oddbad;
      tot.spots += acc.spots;
      tot.spotbad += acc.spotbad;
    }
  }
}

static u64 popcount_values_le(u64 c) {  // # set bits for values v <= c
  u64 lastidx = c >> 1;                 // bits 0..lastidx
  u64 fullw = (lastidx + 1) >> 6, rest = (lastidx + 1) & 63;
  u64 cnt = 0;
#pragma omp parallel for reduction(+ : cnt) schedule(static) if (fullw > (1u << 16))
  for (u64 w = 0; w < fullw; w++) cnt += __builtin_popcountll(bits[w].load(std::memory_order_relaxed));
  if (rest) cnt += __builtin_popcountll(bits[fullw].load(std::memory_order_relaxed) & ((1ULL << rest) - 1));
  return cnt;
}

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s X [--nmax N] [--threads T] [--seg S] [--spot-every K] [--out f.csv]\n", argv[0]); return 2; }
  X = strtoull(argv[1], nullptr, 10);
  u64 NMAX = capture_bound(X);
  int threads = 8;
  const char* out = nullptr;
  for (int i = 2; i + 1 < argc; i += 2) {
    std::string k = argv[i];
    u64 v = strtoull(argv[i + 1], nullptr, 10);
    if (k == "--nmax") NMAX = v;
    else if (k == "--threads") threads = (int)v;
    else if (k == "--seg") SEG = v;
    else if (k == "--spot-every") SPOT_EVERY = v;
    else if (k == "--out") out = argv[i + 1];
    else { fprintf(stderr, "bad option %s\n", k.c_str()); return 2; }
  }
  if (X < 1 || NMAX < X) { fprintf(stderr, "need X>=1 and nmax>=X\n"); return 2; }
  omp_set_num_threads(threads);
  double t0 = now();

  // sieving primes up to sqrt(NMAX)
  u64 L = (u64)std::sqrt((double)NMAX) + 2;
  while (L * L <= NMAX) L++;
  {
    std::vector<char> comp(L + 1, 0);
    for (u64 i = 2; i <= L; i++)
      if (!comp[i]) {
        primes.push_back(i);
        invp.push_back(i == 2 ? 0 : inv64(i));
        for (u64 j = i * i; j <= L; j += i) comp[j] = 1;
      }
  }
  NWORDS = ((X >> 1) >> 6) + 2;
  bits = new std::atomic<u64>[NWORDS];
  for (u64 i = 0; i < NWORDS; i++) bits[i].store(0, std::memory_order_relaxed);

  // checkpoints: 1..10000, {1,2,5}*10^k, X
  std::vector<u64> cps;
  for (u64 c = 1; c <= 10000 && c <= X; c++) cps.push_back(c);
  for (u64 p = 1; p <= X && p <= 1000000000000000000ULL; p *= 10)
    for (u64 m : {1ULL, 2ULL, 5ULL})
      if (m * p <= X && m * p > 10000) cps.push_back(m * p);
  cps.push_back(5000000);  // published row x = 5*10^6 (already in list if X >= 5e6)
  cps.push_back(X);
  std::sort(cps.begin(), cps.end());
  cps.erase(std::unique(cps.begin(), cps.end()), cps.end());
  while (!cps.empty() && cps.back() > X) cps.pop_back();

  std::vector<u64> Vp(cps.size()), V(cps.size());
  Acc acc;
  u64 prev = 0;
  for (size_t i = 0; i < cps.size(); i++) {
    process(prev + 1, cps[i], true, acc, t0, "V'");
    prev = cps[i];
    Vp[i] = popcount_values_le(cps[i]);
    if (cps[i] >= 100000000ULL)
      fprintf(stderr, "V'(%llu) = %llu   elapsed %.1fs\n", cps[i], Vp[i], now() - t0);
  }
  u64 sumX = acc.sum;
  double tX = now() - t0;
  process(X + 1, NMAX, false, acc, t0, "V");
  double tN = now() - t0;
  for (size_t i = 0; i < cps.size(); i++) V[i] = popcount_values_le(cps[i]);

  FILE* f = out ? fopen(out, "w") : stdout;
  fprintf(f, "x,Vprime,V,E,capture_bound,V_valid\n");
  for (size_t i = 0; i < cps.size(); i++) {
    u64 cb = capture_bound(cps[i]);
    bool ok = NMAX >= cb;
    fprintf(f, "%llu,%llu,%llu,%lld,%llu,%d\n", cps[i], Vp[i], ok ? V[i] : 0ULL,
            ok ? (long long)(V[i] - Vp[i]) : 0LL, cb, ok ? 1 : 0);
  }
  if (out) fclose(f);
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  fprintf(stderr,
          "SUMMARY X=%llu NMAX=%llu threads=%d seg=%llu sumphi_le_X_mod2^64=%llu sumphi_le_NMAX_mod2^64=%llu "
          "odd_values=%llu spot_checks=%llu spot_mismatch=%llu time_phaseVprime=%.1fs time_total=%.1fs maxrss_MiB=%.0f\n",
          X, NMAX, threads, SEG, sumX, acc.sum, acc.oddbad, acc.spots, acc.spotbad, tX, tN, ru.ru_maxrss / 1024.0);
  return (acc.oddbad || acc.spotbad) ? 1 : 0;
}
