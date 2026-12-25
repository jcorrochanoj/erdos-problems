// Verifier 1 (C++, 64-bit integers only). Shares no code with gen.cpp or verify.py.
//   verify FILE FIRST LAST [exact OUT]
// Checks that the certificates in FILE cover FIRST..LAST and that each one proves the strong
// structure on its interval. With "exact", also requires primal = dual and writes "n G(n)".
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using i64 = std::int64_t;

[[noreturn]] void die(size_t line, const std::string& why) {
    std::cerr << "verify.cpp: line " << line << ": " << why << "\n";
    std::exit(1);
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 6) return 2;
    const i64 first = std::stoll(argv[2]), last = std::stoll(argv[3]);
    const bool exact = argc == 6;
    std::ofstream out;
    if (exact) out.open(argv[5]);
    std::vector<bool> composite(last + 1, false);
    std::vector<i64> primes;
    for (i64 i = 2; i <= last; ++i) {
        if (composite[i]) continue;
        primes.push_back(i);
        for (i64 j = 2 * i; j <= last; j += i) composite[j] = true;
    }
    std::ifstream in(argv[1]);
    std::string text;
    size_t line = 0;
    i64 next = first, minMargin = INT64_MAX;
    while (std::getline(in, text)) {
        ++line;
        std::istringstream ss(text);
        i64 A, B, s, k, m;
        if (!(ss >> A >> B >> s >> k)) die(line, "syntax");
        if (A != next || B < A || B > last) die(line, "coverage");
        next = B + 1;
        if (s < 1 || s * s > A || B >= (s + 1) * (s + 1)) die(line, "s is not floor(sqrt n)");
        std::vector<i64> small;
        for (i64 p : primes) { if (p > s) break; small.push_back(p); }
        if ((i64)small.size() != k) die(line, "number of small primes");
        std::vector<i64> q(k);
        std::vector<i64> bonus(B + 1, 0);
        std::vector<bool> used(B + 1, false);
        for (auto& x : q) {
            if (!(ss >> x)) die(line, "syntax");
            if (x == 0) continue;
            if (x <= s || x > A || composite[x]) die(line, "matched number is not a large prime");
            if (used[x]) die(line, "large prime matched twice");
            used[x] = true;
        }
        if (!(ss >> m)) die(line, "syntax");
        i64 upper = 0, lower = 0;  // both without 1 + (sum of all large primes <= n)
        for (i64 j = 0; j < m; ++j) {
            i64 x, b;
            if (!(ss >> x >> b)) die(line, "syntax");
            if (x <= s || x > A || composite[x] || b < 0 || bonus[x]) die(line, "bad bonus");
            bonus[x] = b;
            upper += b;
        }
        if (ss >> text) die(line, "trailing data");
        std::vector<i64> w(k, 0);
        for (i64 i = 0; i < k; ++i) {
            const i64 p = small[i];
            // primal entry: q * (largest power of p that fits), or a pure power
            i64 v = q[i] ? q[i] : 1;
            if (v * p > A) die(line, "matched pair does not fit");
            while (v * p <= A) v *= p;
            lower += v - q[i];
            // smallest feasible dual weight: every p^j and every p^j * (large prime) up to B
            for (i64 e = p; e <= B; e *= p) {
                if (e > w[i]) w[i] = e;
                for (size_t t = k; t < primes.size() && e * primes[t] <= B; ++t) {
                    const i64 need = e * primes[t] - primes[t] - bonus[primes[t]];
                    if (need > w[i]) w[i] = need;
                }
            }
            upper += w[i];
        }
        const i64 gap = upper - lower;
        if (gap < 0) die(line, "impossible: primal > dual");
        for (i64 i = 0; i < k; ++i)
            for (i64 j = i + 1; j < k; ++j) {
                const i64 t = small[i] * small[j];
                if (t > B) break;
                const i64 margin = w[i] + w[j] - (B - B % t) - gap;
                if (margin <= 0) die(line, "a number with two small primes is not excluded");
                if (margin < minMargin) minMargin = margin;
            }
        if (exact) {
            if (A != B || gap != 0) die(line, "not an exact certificate");
            i64 G = 1 + lower;
            for (size_t t = k; t < primes.size() && primes[t] <= A; ++t) G += primes[t];
            out << A << " " << G << "\n";
        }
    }
    if (next != last + 1) die(line, "coverage stops early");
    std::cout << "verify.cpp: OK, " << line << " certificates cover " << first << ".." << last
              << ", smallest margin " << minMargin << (exact ? ", all gaps 0" : "") << "\n";
}
