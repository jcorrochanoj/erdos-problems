#!/usr/bin/env python3
"""
Independent numerical & exhaustive verification for Erdős Problem #313
(Primary pseudoperfect numbers, OEIS A054377).
"""
from fractions import Fraction
import math
import sys

A054377 = [
    (2, [2]),
    (6, [2, 3]),
    (42, [2, 3, 7]),
    (1806, [2, 3, 7, 43]),
    (47058, [2, 3, 11, 23, 31]),
    (2214502422, [2, 3, 11, 23, 31, 47059]),
    (52495396602, [2, 3, 11, 17, 101, 149, 3109]),
    (8490421583559688410706771261086, [2, 3, 11, 23, 31, 47059, 2217342227, 1729101023519]),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for all n < 3.317e24
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_a054377() -> None:
    print("== 1. Verifying all 8 known terms of OEIS A054377 ==")
    for idx, (m, ps) in enumerate(A054377, 1):
        assert len(ps) == len(set(ps)) and ps == sorted(ps), f"Term {idx}: primes not strictly increasing"
        assert all(is_prime(p) for p in ps), f"Term {idx}: non-prime factor"
        assert math.prod(ps) == m, f"Term {idx}: product mismatch"
        lhs = sum(Fraction(1, p) for p in ps)
        rhs = Fraction(1, 1) - Fraction(1, m)
        assert lhs == rhs, f"Term {idx}: reciprocal sum mismatch"
        assert 1 + sum(m // p for p in ps) == m, f"Term {idx}: integer equation mismatch"
        for p in ps:
            assert (m // p + 1) % p == 0, f"Term {idx}: BJM congruence failed for p={p}"
        print(f"  a({idx}) = {m}  (|P|={len(ps)}, primes={ps}) -> OK")


def search_exact_card(k: int) -> list[tuple[int, list[int]]]:
    """
    Exact exhaustive search for all solutions (m, P) with |P| = k
    satisfying sum_{p in P} 1/p + 1/m = 1, m = prod_{p in P} p.
    Uses exact rational bounds on the remaining sum.
    """
    found = []

    def next_prime(x: int) -> int:
        if x < 2:
            return 2
        c = x + 1 if x % 2 == 0 else x + 2
        while not is_prime(c):
            c += 2
        return c

    def dfs(chosen: list[int], prod: int, rem: Fraction, slots: int, min_p: int) -> None:
        if rem <= 0:
            return
        if slots == 1:
            # Need 1/p + 1/(prod * p) = rem  <=>  (prod + 1) / (prod * p) = rem
            # <=>  p = (prod + 1) / (prod * rem)
            num = (prod + 1) * rem.denominator
            den = prod * rem.numerator
            if num % den == 0:
                p = num // den
                if p >= min_p and is_prime(p):
                    m = prod * p
                    found.append((m, chosen + [p]))
            return
        # Upper bound for next prime p:
        # rem = sum_{i=1}^slots 1/p_i + 1/(prod * prod p_i) < (slots + 1/prod) / p
        # Actually strictly: 1/p_1 + ... + 1/p_slots + 1/(prod * p_1 * ... * p_slots) <= (slots + 1/(prod * p^{slots-1})) / p < (slots + 1) / p
        # Even tighter: since p_1 < p_2 < ... < p_slots, rem <= slots / p + 1 / (prod * p) = (slots * prod + 1) / (prod * p)
        max_p = ((slots * prod + 1) * rem.denominator) // (prod * rem.numerator)
        p = min_p if is_prime(min_p) else next_prime(min_p)
        while p <= max_p:
            new_rem = rem - Fraction(1, p)
            if new_rem > 0:
                dfs(chosen + [p], prod * p, new_rem, slots - 1, p + 1)
            p = next_prime(p)

    dfs([], 1, Fraction(1, 1), k, 2)
    return found


def verify_small_cards() -> None:
    print("== 2. Exhaustive exact search for |P| = 1, 2, 3, 4, 5 ==")
    expected = {
        1: [(2, [2])],
        2: [(6, [2, 3])],
        3: [(42, [2, 3, 7])],
        4: [(1806, [2, 3, 7, 43])],
        5: [(47058, [2, 3, 11, 23, 31])],
    }
    for k in range(1, 6):
        res = search_exact_card(k)
        assert res == expected[k], f"|P|={k}: expected {expected[k]}, got {res}"
        print(f"  |P| = {k}: unique solution {res[0]} -> OK")


def verify_odd_threshold() -> None:
    print("== 3. Odd-prime harmonic threshold ==")
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    for k in (2, 4, 6, 8, 10):
        ps = odd_primes[:k]
        prod = math.prod(ps)
        s = sum(Fraction(1, p) for p in ps)
        total = s + Fraction(1, prod)
        ok_lt = total < 1
        print(f"  k={k:2d}: sum={s.numerator}/{s.denominator} ({float(s):.9f}), prod={prod}, sum+1/prod < 1: {ok_lt}")
        if k <= 8:
            assert ok_lt
        else:
            assert not ok_lt
            assert prod == 100280245065


if __name__ == "__main__":
    verify_a054377()
    verify_small_cards()
    verify_odd_threshold()
    print("ALL INDEPENDENT PYTHON CHECKS PASSED.")
