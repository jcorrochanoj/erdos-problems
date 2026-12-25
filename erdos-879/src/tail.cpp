// Tail check 1 (C++): for every integer Y in [Y1, 4*10^9],
//   (T1)  pi(3Y/10)    + 1 + pi((5Y+4)/9)    <= pi(Y)     Y1 = 1095
//   (T2)  pi(13Y/576)  + 1 + pi((12Y+11)/13) <= pi(Y)     Y1 = 3098
// (integer divisions). Exhaustive: pi is monotone, so a block [a,b] is settled by
// pi(R b) + 1 + pi(S b) <= pi(a); otherwise it is halved, down to single integers.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <thread>
#include <algorithm>
typedef uint64_t u64;
static u64 LIM = 4000000000ULL;
static std::vector<u64> bits;       // bit i <-> 2i+1
static std::vector<uint32_t> cum;   // primes counted before word i

static u64 pi(u64 x) {
    if (x < 2) return 0;
    u64 i = (x - 1) / 2;            // last odd number <= x is 2i+1
    return cum[i >> 6] + __builtin_popcountll(bits[i >> 6] & (~0ULL >> (63 - (i & 63))));
}
static u64 rhs(int t, u64 Y) {
    return t == 1 ? pi(3 * Y / 10) + 1 + pi((5 * Y + 4) / 9) : pi(13 * Y / 576) + 1 + pi((12 * Y + 11) / 13);
}
static u64 blocks = 0, lastfail[3] = {0, 0, 0};
static void go(int t, u64 a, u64 b) {
    if (rhs(t, b) <= pi(a)) { blocks++; return; }
    if (a == b) { lastfail[t] = std::max(lastfail[t], a); return; }
    u64 m = (a + b) / 2;
    go(t, a, m); go(t, m + 1, b);
}
int main() {
    u64 n = LIM / 2 + 1, W = n / 64 + 1;
    bits.assign(W, ~0ULL);
    std::vector<uint32_t> ps;
    std::vector<char> c(63300, 0);
    for (uint32_t i = 3; i < 63300; i += 2) if (!c[i]) { ps.push_back(i); for (uint32_t j = i; j < 63300; j += i) c[j] = 1; }
    const u64 SEG = 1 << 15;        // words per segment
    const int T = 8;
    std::vector<std::thread> th;
    for (int id = 0; id < T; id++) th.emplace_back([&, id] {
        for (u64 w0 = id * SEG; w0 < W; w0 += T * SEG) {
            u64 w1 = std::min(W, w0 + SEG), lo = w0 * 64, hi = w1 * 64;
            for (u64 p : ps) {
                u64 i = (p * p - 1) / 2;
                if (i >= hi) break;
                if (i < lo) i += (lo - i + p - 1) / p * p;
                for (; i < hi; i += p) bits[i >> 6] &= ~(1ULL << (i & 63));
            }
        }
    });
    for (auto& x : th) x.join();
    // Now bit 0 (the number 1) is still set; it stands for the prime 2 in the count.
    cum.assign(W + 1, 0);
    for (u64 i = 0; i < W; i++) cum[i + 1] = cum[i] + __builtin_popcountll(bits[i]);
    if (pi(10) != 4 || pi(1000000) != 78498 || pi(1000000000) != 50847534 || pi(LIM) != 189961812) { puts("pi is wrong"); return 1; }
    const u64 start[3] = {0, 1095, 3098};
    for (int t = 1; t <= 2; t++) {
        for (u64 a = 1; a <= LIM; a += 1 << 20) go(t, a, std::min(LIM, a + (1 << 20) - 1));
        printf("tail.cpp: T%d holds for every %llu <= Y <= %llu\n", t, (unsigned long long)lastfail[t] + 1, (unsigned long long)LIM);
        if (lastfail[t] >= start[t]) { printf("tail.cpp: T%d FAILS inside the range needed\n", t); return 1; }
    }
    printf("tail.cpp: OK (%llu blocks)\n", (unsigned long long)blocks);
}
