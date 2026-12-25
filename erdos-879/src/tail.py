#!/usr/bin/env python3
"""Tail check 2 (plain Python), plus the exact-rational step for Y >= 4*10^9.

Same statements (T1), (T2) as tail.cpp, checked differently: every Y <= 10^6 one by one, then a
fixed geometric grid y_0 < y_1 < ... with pi(R y_{i+1}) + 1 + pi(S y_{i+1}) <= pi(y_i), which covers
all Y in [y_i, y_{i+1}] because pi is monotone.
"""
import sys
from fractions import Fraction as F
from itertools import accumulate
from multiprocessing import Pool

LIM, LOW = 4 * 10 ** 9, 10 ** 6
START = {1: 1095, 2: 3098}
ARGS = {1: (lambda y: 3 * y // 10, lambda y: (5 * y + 4) // 9),
        2: (lambda y: 13 * y // 576, lambda y: (12 * y + 11) // 13)}


def odd_primes(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = b"\0\0"
    s[4::2] = bytes(len(range(4, n + 1, 2)))
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i::2 * i] = bytes(len(range(i * i, n + 1, 2 * i)))
    return s


BASE = [p for p, x in enumerate(odd_primes(63300)) if x and p > 2]
SEG = 1 << 21  # odd numbers per segment


def count(job):
    """primes in the segment lo+1, lo+3, ... and at most each of the points."""
    lo, pts = job
    hi = lo + 2 * SEG
    s = bytearray([1]) * SEG  # s[i] <-> lo + 1 + 2i
    if lo == 0:
        s[0] = 0
    for p in BASE:
        if p * p >= hi:
            break
        f = max(p * p, (lo // p + 1) * p)
        if f % 2 == 0:
            f += p
        f = (f - lo - 1) // 2
        s[f::p] = bytes(len(range(f, SEG, p)))
    out = []
    pos = 0
    acc = 0
    for x in pts:  # sorted, lo <= x < hi
        e = (x - lo + 1) // 2
        acc += s.count(1, pos, e)
        pos = e
        out.append(acc)
    return out, acc + s.count(1, pos)


def exp_lower(x, terms=60):
    """Rational lower bound for e^x, x >= 0 (partial Taylor sum)."""
    t, s = F(1), F(1)
    for i in range(1, terms):
        t = t * x / i
        s += t
    return s


def analytic():
    """Y >= 4e9, from Rosser-Schoenfeld (1962), Theorem 1:
         x/L (1 + 1/(2L)) < pi(x) for x >= 59,   pi(x) < x/L (1 + 3/(2L)) for x > 1,  L = log x.
    With L = log Y and c_i = e^{-b_i} the two ratios, it suffices that
      h(L) = (1 - c1 - c2) L + 1/2 - sum c_i (b_i L/(L-b_i) + 3/2 (L/(L-b_i))^2) - 2 L^2/Y > 0.
    Every subtracted term decreases in L, so h increases and one point L0 <= log(4e9) is enough."""
    L0 = F(22)
    # e^22 < 4e9, because e < 2.7182818285
    assert F(27182818285, 10 ** 10) ** 22 < LIM
    for t, cs in ((1, ((F(5, 9), F(5878, 10000)), (F(3, 10), F(12040, 10000)))),
                  (2, ((F(12, 13), F(801, 10000)), (F(13, 576), F(37912, 10000))))):
        h = (1 - sum(c for c, _ in cs)) * L0 + F(1, 2) - 2 * L0 ** 2 / exp_lower(L0)
        for c, b in cs:
            assert exp_lower(b) >= 1 / c  # hence b >= -log c
            r = L0 / (L0 - b)
            h -= c * (b * r + F(3, 2) * r * r)
        assert h > 0, t
        print("tail.py: T%d for Y >= 4e9 (Rosser-Schoenfeld): h(22) >= %.4f > 0" % (t, float(h)))


def main():
    analytic()
    pi = list(accumulate(odd_primes(LOW)))
    for t in (1, 2):
        R, S = ARGS[t]
        for y in range(START[t], LOW + 1):
            assert pi[R(y)] + 1 + pi[S(y)] <= pi[y], (t, y)
    grid = [LOW]
    while grid[-1] < LIM:
        grid.append(min(LIM, grid[-1] + grid[-1] // 1000))
    pts = sorted(set(grid) | {f(y) for y in grid for t in ARGS for f in ARGS[t]} | {10 ** 9})
    jobs, i = [], 0
    for lo in range(0, LIM + 1, 2 * SEG):
        j = i
        while j < len(pts) and pts[j] < lo + 2 * SEG:
            j += 1
        jobs.append((lo, pts[i:j]))
        i = j
    val, base = {}, 1  # the prime 2
    with Pool(8) as pool:
        for (lo, ps), (cs, tot) in zip(jobs, pool.imap(count, jobs, chunksize=4)):
            for x, c in zip(ps, cs):
                val[x] = base + c
            base += tot
    assert val[LIM] == 189961812 and val[10 ** 9] == 50847534 and val[LOW] == pi[LOW]
    for t in (1, 2):
        R, S = ARGS[t]
        for a, b in zip(grid, grid[1:]):
            assert val[R(b)] + 1 + val[S(b)] <= val[a], (t, a, b)
        print("tail.py: T%d holds for every %d <= Y <= %d" % (t, START[t], LIM))
    print("tail.py: OK (%d grid blocks)" % (len(grid) - 1))


if __name__ == "__main__":
    if not __debug__:
        sys.exit("do not run with -O: the checks are assertions")
    main()
