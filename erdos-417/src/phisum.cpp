// Independent checksum: Phi(N) = sum_{n<=N} phi(n) mod 2^64, via the identity
//   sum_{d<=N} Phi(floor(N/d)) = N(N+1)/2
// (Dirichlet hyperbola recursion, O(N^{2/3})), small values from a linear sieve.
// Usage: phisum N [N2 ...]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <algorithm>

typedef unsigned long long u64;
static std::vector<u64> small;  // prefix sums of phi up to T
static u64 T;
static std::unordered_map<u64, u64> memo;

static u64 tri(u64 n) { return (u64)((unsigned __int128)n * (n + 1) / 2); }

static u64 Phi(u64 n) {
  if (n <= T) return small[n];
  auto it = memo.find(n);
  if (it != memo.end()) return it->second;
  u64 r = tri(n);
  for (u64 d = 2; d <= n;) {
    u64 q = n / d, d2 = n / q;
    r -= (d2 - d + 1) * Phi(q);
    d = d2 + 1;
  }
  memo[n] = r;
  return r;
}

int main(int argc, char** argv) {
  u64 maxN = 1;
  for (int i = 1; i < argc; i++) maxN = std::max(maxN, strtoull(argv[i], nullptr, 10));
  T = (u64)std::pow((double)maxN, 2.0 / 3.0) + 10;
  std::vector<uint32_t> phi(T + 1, 0);
  std::vector<uint32_t> pr;
  phi[1] = 1;
  for (u64 i = 2; i <= T; i++) {
    if (!phi[i]) { phi[i] = i - 1; pr.push_back(i); }
    for (uint32_t p : pr) {
      if ((u64)p * i > T) break;
      if (i % p == 0) { phi[p * i] = phi[i] * p; break; }
      phi[p * i] = phi[i] * (p - 1);
    }
  }
  small.assign(T + 1, 0);
  for (u64 i = 1; i <= T; i++) small[i] = small[i - 1] + phi[i];
  for (int i = 1; i < argc; i++) {
    u64 n = strtoull(argv[i], nullptr, 10);
    printf("%llu %llu\n", n, Phi(n));
  }
  return 0;
}
