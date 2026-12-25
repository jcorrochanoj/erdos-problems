// Certificate generator (UNTRUSTED: nothing in the proof depends on this program).
//
//   gen interval N > intervals.cert   certificates [A,B] covering 1..N, B as large as possible
//   gen exact    N > exact.cert       one certificate per n = 1..N, from an optimal assignment
//
// Line format (all decimal integers):
//   A B s k q_1 ... q_k m x_1 b_1 ... x_m b_m
// k = number of primes <= s; q_i = large prime matched with the i-th small prime (0 = none);
// (x_j, b_j): the dual weight of the large prime x_j is x_j + b_j (all others: q itself).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <vector>
using namespace std;
typedef long long ll;
static vector<int> pr;        // primes
static vector<char> isp;

struct Cert { ll A, B; int s; vector<ll> sm, q; map<ll, ll> b; };

static ll maxpow(ll p, ll n) { ll e = 1; while (e * p <= n) e *= p; return e; }

// Optimal assignment small primes -> {alone} U large primes at n, with dual prices.
static Cert assign(ll n, int s) {
    Cert c; c.A = c.B = n; c.s = s;
    for (int p : pr) { if (p > s) break; c.sm.push_back(p); }
    int R = c.sm.size();
    set<ll> cs;
    for (ll p : c.sm)
        for (ll e = p; n / e > s; e *= p) {
            int i = upper_bound(pr.begin(), pr.end(), (int)(n / e)) - pr.begin() - 1;
            for (int t = 0; t < R && i >= 0 && pr[i] > s; t++, i--) cs.insert(pr[i]);
        }
    vector<ll> col(cs.begin(), cs.end());
    int L = col.size(), M = L + R;
    const ll INF = 4e15, BAD = 1e12;
    vector<vector<ll>> a(R + 1, vector<ll>(M + 1, BAD));
    for (int i = 0; i < R; i++) {
        for (int j = 0; j < L; j++) {
            ll e = maxpow(c.sm[i], n / col[j]);
            if (e > 1) a[i + 1][j + 1] = -(e - 1) * col[j];
        }
        a[i + 1][L + i + 1] = -maxpow(c.sm[i], n);
    }
    vector<ll> u(R + 1), v(M + 1); vector<int> P(M + 1), way(M + 1);
    for (int i = 1; i <= R; i++) {
        P[0] = i; int j0 = 0;
        vector<ll> mn(M + 1, INF); vector<char> us(M + 1, 0);
        do {
            us[j0] = 1; int i0 = P[j0], j1 = 0; ll d = INF;
            for (int j = 1; j <= M; j++) if (!us[j]) {
                ll cur = a[i0][j] - u[i0] - v[j];
                if (cur < mn[j]) { mn[j] = cur; way[j] = j0; }
                if (mn[j] < d) { d = mn[j]; j1 = j; }
            }
            for (int j = 0; j <= M; j++)
                if (us[j]) { u[P[j]] += d; v[j] -= d; } else mn[j] -= d;
            j0 = j1;
        } while (P[j0]);
        do { int j1 = way[j0]; P[j0] = P[j1]; j0 = j1; } while (j0);
    }
    c.q.assign(R, 0);
    for (int j = 1; j <= L; j++) {
        if (P[j]) c.q[P[j] - 1] = col[j - 1];
        if (v[j] < 0) c.b[col[j - 1]] = -v[j];
    }
    return c;
}

static vector<ll> weights(const Cert& c, ll B) {
    vector<ll> w;
    for (ll p : c.sm) {
        ll best = 0;
        for (ll e = p; e <= B; e *= p) {
            best = max(best, e);
            ll y = B / e;
            while (y > c.s && (!isp[y] || c.b.count(y))) y--;
            if (y > c.s) best = max(best, (e - 1) * y);
            for (auto& x : c.b) if (e * x.first <= B) best = max(best, e * x.first - x.first - x.second);
        }
        w.push_back(best);
    }
    return w;
}

// min over bad pairs of  sum m + w_p + w_r - (sum w + sum q + sum b + pr*floor(B/pr));  valid iff > 0
static ll margin(const Cert& c, ll B) {
    vector<ll> w = weights(c, B);
    ll lhs = 0, rhs = 0;
    for (size_t i = 0; i < c.sm.size(); i++) {
        lhs += w[i] + c.q[i];
        rhs += c.q[i] ? c.q[i] * maxpow(c.sm[i], c.A / c.q[i]) : maxpow(c.sm[i], c.A);
    }
    for (auto& x : c.b) lhs += x.second;
    ll m = 4e18;
    for (size_t i = 0; i < c.sm.size(); i++) for (size_t j = 0; j < i; j++) {
        ll t = c.sm[i] * c.sm[j];
        if (t <= B) m = min(m, rhs + w[i] + w[j] - lhs - B / t * t);
    }
    return m;
}

static void print(const Cert& c) {
    printf("%lld %lld %d %zu", c.A, c.B, c.s, c.sm.size());
    for (ll q : c.q) printf(" %lld", q);
    printf(" %zu", c.b.size());
    for (auto& x : c.b) printf(" %lld %lld", x.first, x.second);
    puts("");
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    ll N = atoll(argv[2]);
    ll lim = N + 2000;
    isp.assign(lim + 1, 1); isp[0] = isp[1] = 0;
    for (ll i = 2; i <= lim; i++) if (isp[i]) { pr.push_back(i); for (ll j = i * i; j <= lim; j += i) isp[j] = 0; }
    int cnt = 0; ll worst = 4e18, worstn = 0;
    if (!strcmp(argv[1], "exact")) {
        for (ll n = 1; n <= N; n++) {
            int s = 1; while ((ll)(s + 1) * (s + 1) <= n) s++;
            Cert c = assign(n, s); print(c); cnt++;
            ll m = margin(c, n); if (m < worst) worst = m, worstn = n;
        }
    } else {
        for (int s = 1; (ll)s * s <= N; s++) {
            ll A = (ll)s * s, E = min(N, (ll)(s + 1) * (s + 1) - 1);
            while (A <= E) {
                Cert c = assign(A, s);
                ll m = margin(c, A); if (m < worst) worst = m, worstn = A;
                if (m <= 0) { fprintf(stderr, "FAIL n=%lld margin=%lld\n", A, m); return 1; }
                ll lo = A, hi = E;
                while (lo < hi) { ll mid = (lo + hi + 1) / 2; if (margin(c, mid) > 0) lo = mid; else hi = mid - 1; }
                c.B = lo; print(c); cnt++; A = lo + 1;
            }
        }
    }
    fprintf(stderr, "%d certificates, smallest margin %lld at n=%lld\n", cnt, worst, worstn);
    return worst > 0 ? 0 : 1;
}
