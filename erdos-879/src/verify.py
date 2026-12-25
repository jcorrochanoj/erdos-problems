#!/usr/bin/env python3
"""Verifier 2 (plain Python integers). Works from the definitions, number by number.

usage: verify.py FILE FIRST LAST [exact OUT]

For every certificate it builds an explicit admissible set T and an explicit weight for every
prime, then looks at EVERY m <= B: m must be at most the total weight of its primes, and if m has
two small primes the excess must be larger than (dual bound) - (sum of T). It shares no code with
verify.cpp, and does not use its formulas.
"""
import sys
from multiprocessing import Pool

GPF = []  # GPF[m] = greatest prime factor of m


def init(last):
    global GPF
    GPF = list(range(last + 1))
    for i in range(2, last // 2 + 1):
        if GPF[i] == i:  # untouched by smaller primes, so i is prime; later primes overwrite
            GPF[2 * i::i] = [i] * (last // i - 1)


def is_prime(x):
    return x >= 2 and GPF[x] == x


def prime_set(x):
    f = set()
    while x > 1:
        f.add(GPF[x])
        x //= GPF[x]
    return f


def check(raw):
    """Returns (A, B, smallest margin or None, gap, G lower bound at A)."""
    nums = [int(t) for t in raw.split()]
    A, B, s, k = nums[:4]
    match, m, tail = nums[4:4 + k], nums[4 + k], nums[5 + k:]
    assert 1 <= A <= B < len(GPF) and len(tail) == 2 * m
    assert s * s <= A and B < (s + 1) ** 2
    small = [p for p in range(s + 1) if is_prime(p)]
    assert len(small) == k == len(match)
    # weights of large primes, and what they give to each m <= B
    lw = [0] * (B + 1)
    for q in range(s + 1, B + 1):
        if GPF[q] == q:
            lw[q] = q
    assert len(set(tail[::2])) == m
    for x, b in zip(tail[::2], tail[1::2]):
        assert is_prime(x) and s < x <= A and b >= 0
        lw[x] += b
    cover = [lw[g] for g in GPF[:B + 1]]  # at most one large prime divides m < (s+1)^2
    # number of small primes of each m; the small prime if it is unique
    cnt = [0] * (B + 1)
    which = [0] * (B + 1)
    for p in small:
        for x in range(p, B + 1, p):
            cnt[x] += 1
            which[x] = p
    # least weights compatible with the m that have exactly one small prime
    weight = dict.fromkeys(small, 0)
    for x in range(2, B + 1):
        if cnt[x] == 1 and x - cover[x] > weight[which[x]]:
            weight[which[x]] = x - cover[x]
    for p in small:
        w = weight[p]
        for x in range(p, B + 1, p):
            cover[x] += w
    for x in range(2, B + 1):
        assert cover[x] >= x, ("dual infeasible", A, x)
    # explicit admissible set for n = A and n = B
    entries = []
    for p, q in zip(small, match):
        v = q if q else 1
        j = 0
        while v * p ** (j + 1) <= A:
            j += 1
        assert j >= 1 and (q == 0 or (is_prime(q) and q > s))
        entries.append(v * p ** j)
    used = set()
    for v in entries:
        f = prime_set(v)
        assert not (used & f), ("not coprime", A)
        used |= f
    primal, dual = [], []
    for n in (A, B):
        big = [q for q in range(s + 1, n + 1) if GPF[q] == q]
        T = [1] + entries + [q for q in big if q not in used]
        assert max(T) <= n
        primal.append(sum(T))
        dual.append(1 + sum(weight.values()) + sum(lw[q] for q in big))
    # the gap does not depend on n: new large primes enter both sides with the same amount
    gap = dual[0] - primal[0]
    assert gap == dual[1] - primal[1] and gap >= 0
    margin = min((cover[x] - x for x in range(2, B + 1) if cnt[x] >= 2), default=None)
    if margin is not None:
        margin -= gap
        assert margin > 0, ("not excluded", A)
    return A, B, margin, gap, primal[0]


def main():
    path, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    exact = open(sys.argv[5], "w") if len(sys.argv) > 4 else None
    with open(path) as f:
        lines = f.read().splitlines()
    expect, worst = first, []
    init(last)
    with Pool(8, init, (last,)) as pool:
        for A, B, margin, gap, G in pool.imap(check, lines, chunksize=4):
            assert A == expect
            expect = B + 1
            if margin is not None:
                worst.append(margin)
            if exact:
                assert A == B and gap == 0
                exact.write("%d %d\n" % (A, G))
    assert expect == last + 1
    if exact:
        exact.close()
    print("verify.py: OK, %d certificates cover %d..%d, smallest margin %d%s"
          % (len(lines), first, last, min(worst), ", all gaps 0" if exact else ""))


if __name__ == "__main__":
    if not __debug__:
        sys.exit("do not run with -O: the checks are assertions")
    main()
