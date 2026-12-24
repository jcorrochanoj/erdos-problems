// REVISOR: cuenta TODOS los subconjuntos de suma 0 (incluido el vacio), sin ninguna poda: dos mitades ordenadas por mezcla.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef long long ll; typedef __int128 LL;
static std::vector<ll> half(const std::vector<ll>& v) {
  std::vector<ll> a{0}, b;
  for (ll x : v) { size_t n = a.size(), i = 0, j = 0; b.resize(2 * n); // mezcla de a y a+x
    for (size_t k = 0; k < 2 * n; k++) { if (j >= n || (i < n && a[i] <= a[j] + x)) b[k] = a[i++]; else b[k] = a[j++] + x; }
    a.swap(b); }
  return a;
}
int main(int c, char** a) {
  LL L = 1; for (int i = 1; i < c; i++) { ll n = llabs(atoll(a[i])); L = L / std::__gcd((ll)L, n) * n; if (L > ((LL)1 << 55)) { puts("DESBORDA"); return 1; } }
  std::vector<ll> p[2]; for (int i = 1; i < c; i++) p[i & 1].push_back((ll)L / atoll(a[i]));
  auto A = half(p[0]), B = half(p[1]); LL cnt = 0; size_t i = 0; ll j = (ll)B.size() - 1;
  while (i < A.size() && j >= 0) { ll s = A[i] + B[j]; if (s < 0) i++; else if (s > 0) j--; else {
      ll x = A[i], y = B[j]; ll m = 0, n = 0; while (i < A.size() && A[i] == x) i++, m++; while (j >= 0 && B[j] == y) j--, n++; cnt += (LL)m * n; } }
  printf("%lld\n", (ll)cnt);
}
