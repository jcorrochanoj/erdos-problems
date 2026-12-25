#!/usr/bin/env python3
"""Independent numerical check for the Erdős #893 uniform doubling bound.

Computes tau(2^k - 1) from scratch by factoring 2^k - 1 with the system 'factor'
(GNU coreutils; no OEIS or factor-database input), checks the factorisation by
multiplying it back and by a Miller-Rabin primality test with 12 fixed prime bases
(deterministic below about 3.2e23, a probable-prime test above), builds
f(n) = sum_{k=1..n} tau(2^k - 1), compares against OEIS A046801 and A401468, and
checks the inequalities proved in Lean on the feasible range.

Usage: python3 verify_893.py [KMAX]   (default KMAX = 200; needs 2*n <= KMAX)
"""
import subprocess
import sys
import os
from math import prod

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tau_mersenne(k: int) -> int:
    N = 2 ** k - 1
    out = subprocess.run(["factor", str(N)], capture_output=True, text=True, check=True).stdout
    lhs, rhs = out.split(":", 1)
    assert int(lhs) == N
    facs = [int(t) for t in rhs.split()]
    assert prod(facs) == N, f"factor product mismatch at k={k}"
    for p in facs:
        assert is_prime(p), f"non-prime factor {p} at k={k}"
    exps = {}
    for p in facs:
        exps[p] = exps.get(p, 0) + 1
    return prod(e + 1 for e in exps.values())


def read_bfile(path):
    d = {}
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            n, a = line.split()
            d[int(n)] = int(a)
    return d


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    tau = {k: tau_mersenne(k) for k in range(1, kmax + 1)}
    f = {0: 0}
    for k in range(1, kmax + 1):
        f[k] = f[k - 1] + tau[k]

    ok = True
    oeis_tau = read_bfile(os.path.join(HERE, "oeis", "b046801.txt"))
    oeis_f = read_bfile(os.path.join(HERE, "oeis", "b401468.txt"))
    mism_tau = [k for k in oeis_tau if k <= kmax and oeis_tau[k] != tau[k]]
    mism_f = [n for n in oeis_f if n <= kmax and oeis_f[n] != f[n]]
    print(f"KMAX = {kmax}")
    print(f"OEIS A046801 (tau(2^k-1)): compared {sum(1 for k in oeis_tau if k <= kmax)} terms, mismatches: {mism_tau}")
    print(f"OEIS A401468 (f(n)):       compared {sum(1 for n in oeis_f if n <= kmax)} terms, mismatches: {mism_f}")
    print("first values f(1..12):", [f[n] for n in range(1, 13)])
    ok &= not mism_tau and not mism_f

    # multiplicativity identity tau(2^(2k)-1) = tau(2^k-1) * tau(2^k+1)
    bad_mult = []
    for k in range(1, kmax // 2 + 1):
        m = 2 ** k + 1
        # tau(2^k+1) via factor as well
        out = subprocess.run(["factor", str(m)], capture_output=True, text=True, check=True).stdout
        facs = [int(t) for t in out.split(":", 1)[1].split()]
        assert prod(facs) == m and all(is_prime(p) for p in facs)
        exps = {}
        for p in facs:
            exps[p] = exps.get(p, 0) + 1
        t_plus = prod(e + 1 for e in exps.values())
        if tau[2 * k] != tau[k] * t_plus or t_plus < 2:
            bad_mult.append(k)
    print(f"identity tau(2^(2k)-1) = tau(2^k-1)*tau(2^k+1) and tau(2^k+1) >= 2, k <= {kmax // 2}: failures {bad_mult}")
    ok &= not bad_mult

    nmax = kmax // 2
    viol_strict = [n for n in range(1, nmax + 1) if not (2 * f[n] < f[2 * n])]
    viol_excess = [n for n in range(0, nmax + 1) if not (2 * f[n] + n <= f[2 * n])]
    eq_excess = [n for n in range(0, nmax + 1) if 2 * f[n] + n == f[2 * n]]
    print(f"2*f(n) < f(2n) for 1 <= n <= {nmax}: violations {viol_strict}")
    print(f"2*f(n) + n <= f(2n) for 0 <= n <= {nmax}: violations {viol_excess}")
    print(f"equality cases of 2*f(n) + n = f(2n): {eq_excess}")
    ratios = {n: f[2 * n] / f[n] for n in range(1, nmax + 1)}
    mn = min(ratios.values())
    print(f"min f(2n)/f(n) on 1..{nmax}: {mn:.6f} at n = {[n for n in ratios if ratios[n] == mn]}")
    for n in (1, 2, 4, 10, 50, 100):
        if n <= nmax:
            print(f"  n={n}: f(n)={f[n]}, f(2n)={f[2*n]}, f(2n)-2f(n)={f[2*n]-2*f[n]}, ratio={f[2*n]/f[n]:.6f}")
    mono = all(f[n] < f[n + 1] for n in range(0, kmax))
    ge_n = all(f[n] >= n for n in range(0, kmax + 1))
    print(f"f strictly increasing on 0..{kmax}: {mono}; f(n) >= n: {ge_n}")
    ok &= not viol_strict and not viol_excess and mono and ge_n
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
