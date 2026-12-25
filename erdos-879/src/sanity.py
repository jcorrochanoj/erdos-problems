#!/usr/bin/env python3
"""Sanity checks on G(n), and negative tests for both verifiers.

usage: sanity.py G_cpp G_py OEIS_bfile exact.cert intervals.cert VERIFY_BINARY VERIFY_PY WORKDIR
"""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

g1, g2, oeis, exact, inter, vbin, vpy, work = sys.argv[1:]


def table(path):
    return {int(a): int(b) for a, b in (l.split() for l in open(path) if l.strip() and l[0] != "#")}


G, H, O = table(g1), table(g2), table(oeis)
if G != H or sorted(G) != list(range(1, 5001)):
    sys.exit("the two verifiers disagree on G(n)")
if sorted(O) != list(range(1, 2501)) or any(O[n] != G[n] for n in O):
    sys.exit("mismatch with OEIS A186736")
print("sanity: G(n) agrees with OEIS A186736 for all n <= 2500")
PAD = {20: 99, 50: 446, 100: 1356, 200: 5105, 500: 24915, 1000: 85685, 2000: 302546, 5000: 1636901}
if any(G[n] != v for n, v in PAD.items()):
    sys.exit("mismatch with the Problem a Day table")
print("sanity: G(n) agrees with the 8 values of the Problem a Day report (n <= 5000)")


def brute(n):
    """Maximum over ALL admissible subsets of {1..n}, by exhaustive search on the numbers that
    are not primes > n/2; returns (G, every element that occurs in some optimal set)."""
    from math import gcd
    best, members = 0, set()

    def rec(m, chosen, total):
        nonlocal best, members
        if total + m * (m + 1) // 2 < best:
            return
        if m == 0:
            if total > best:
                best, members = total, set(chosen)
            elif total == best:
                members |= set(chosen)
            return
        if all(gcd(m, c) == 1 for c in chosen):
            rec(m - 1, chosen + [m], total + m)
        rec(m - 1, chosen, total)

    rec(n, [], 0)
    return best, members


for n in range(1, 31):
    best, members = brute(n)
    small = [p for p in (2, 3, 5) if p * p <= n]
    if best != G[n] or any(sum(a % p == 0 for p in small) > 1 for a in members):
        sys.exit("brute force disagrees at n=%d" % n)
print("sanity: exhaustive search over all admissible sets confirms G(n) and the structure of "
      "every optimal set for n <= 30")

# Negative tests: damaged certificates must be rejected by both verifiers.
random.seed(879)
ex = [l.split() for l in open(exact)]
iv = [l.split() for l in open(inter)]


def run(name, rows, first, last, mode):
    path = os.path.join(work, name + ".cert")
    with open(path, "w") as f:
        f.writelines(" ".join(r) + "\n" for r in rows)
    extra = ["exact", path + ".out"] if mode else []
    args = [path, str(first), str(last)] + extra
    return [subprocess.run(c + args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
            for c in ([vbin], [sys.executable, vpy])]


tests = []
r = [l[:] for l in iv[:60]]
last = int(r[-1][1])
tests.append(("control", r, 1, last, False, True))
t = [l[:] for l in r]; del t[30]; tests.append(("missing_line", t, 1, last, False, False))
t = [l[:] for l in r]; t[40][5] = t[40][4] = max(t[40][4], t[40][5], key=int); tests.append(("prime_used_twice", t, 1, last, False, False))
t = [l[:] for l in r]; t[40][4] = str(int(t[40][0]) // 2 * 2); tests.append(("composite_partner", t, 1, last, False, False))
t = [l[:] for l in r]; t[59][3] = str(int(t[59][3]) - 1); del t[59][4]; tests.append(("missing_small_prime", t, 1, last, False, False))
t = [l[:] for l in ex[:300]]; t[299][4:4 + int(t[299][3])] = ["0"] * int(t[299][3]); tests.append(("suboptimal_matching", t, 1, 300, True, False))
k = next(i for i in range(1000, 1400) if int(ex[i][4 + int(ex[i][3])]) > 0)
t = [l[:] for l in ex[:k + 1]]; t[k][-1] = str(int(t[k][-1]) + k + 1); tests.append(("wrong_price", t, 1, k + 1, True, False))
with ThreadPoolExecutor(3) as pool:
    res = list(pool.map(lambda x: run(*x[:5]), tests))
for x, codes in zip(tests, res):
    if any((c == 0) != x[5] for c in codes):
        sys.exit("negative test %s: exit codes %s" % (x[0], codes))
print("sanity: %d damaged certificate files rejected by both verifiers, control file accepted" % (len(tests) - 1))
