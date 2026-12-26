#!/usr/bin/env python3
"""Independent numerical verification for Erdős Problem 1059.

Checks:
1. All primes p <= LIMIT (default 1,000,000):
   - strict condition AllFactorialSubtractionsComposite(p)
   - OEIS A064152 condition AllFactorialSubtractionsNotPrime(p)
   - exact counts at powers of 10 and exact OEIS vs. strict discrepancy
   - exact minimum strict prime p = 101 and first 12 terms
   - gcd(p - k!, k!) == 1 and p - k! >= nextprime(k)^2 for every strict p and every k! < p
   - all equality hits p - k! == nextprime(k)^2 up to LIMIT
2. Independent verification of both Lean sharpness witnesses:
   - p = 769 (k = 6, nextprime(6) = 7)
   - p = 6,227,021,089 (k = 13, nextprime(13) = 17)
3. Direct check of all candidate equality points p_k = k! + nextprime(k)^2 for 1 <= k <= 20.
"""
import math
import sys


def sieve(limit: int) -> bytearray:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return is_p


def is_prime_det64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3.186 * 10^23 (Sorenson-Webster 2017, 12 prime bases <= 37)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(k: int) -> int:
    q = k + 1
    while not is_prime_det64(q):
        q += 1
    return q


def main() -> int:
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    if limit < 1000:
        raise SystemExit("LIMIT must be at least 1000")
    is_p = sieve(limit)

    facts = []
    k = 1
    while math.factorial(k) < limit:
        facts.append((k, math.factorial(k), next_prime(k)))
        k += 1

    strict_terms = []
    oeis_only = []
    eq_hits = []
    checkpoints = [10 ** e for e in range(2, 10) if 10 ** e <= limit]
    cp_idx = 0
    strict_counts = {}
    oeis_counts = {}
    oeis_total = 0

    for p in range(2, limit + 1):
        if is_p[p]:
            all_not_prime = True
            all_composite = True
            for fk, fv, npk in facts:
                if fv >= p:
                    break
                diff = p - fv
                if is_p[diff]:
                    all_not_prime = False
                    all_composite = False
                    break
                if diff <= 1:
                    all_composite = False
            if all_not_prime:
                oeis_total += 1
                if not all_composite:
                    oeis_only.append(p)
            if all_composite:
                strict_terms.append(p)
                for fk, fv, npk in facts:
                    if fv >= p:
                        break
                    diff = p - fv
                    assert math.gcd(diff, fv) == 1, f"gcd != 1 at p={p}, k={fk}"
                    assert diff >= npk * npk, f"bound violated at p={p}, k={fk}"
                    if diff == npk * npk:
                        eq_hits.append((p, fk, npk))
        if cp_idx < len(checkpoints) and p == checkpoints[cp_idx]:
            strict_counts[p] = len(strict_terms)
            oeis_counts[p] = oeis_total
            cp_idx += 1

    expected_first12 = [101, 211, 367, 409, 419, 461, 557, 673, 709, 769, 937, 967]
    assert strict_terms[:12] == expected_first12, f"Mismatch first 12: {strict_terms[:12]}"
    assert strict_terms[0] == 101, f"Minimum strict prime is not 101: {strict_terms[0]}"
    assert oeis_only == [2], f"Unexpected OEIS-only primes <= {limit}: {oeis_only}"
    assert (769, 6, 7) in eq_hits, f"Missing sharpness witness 769: {eq_hits}"

    print(f"Range checked: p <= {limit:,}")
    print(f"Minimum strict prime: {strict_terms[0]}")
    print(f"First 12 strict terms: {strict_terms[:12]}")
    print(f"OEIS-only primes (A064152 \\ strict) <= {limit:,}: {oeis_only}")
    expected_counts = {100: (0, 1), 1000: (12, 13), 10000: (94, 95), 100000: (900, 901), 1000000: (7874, 7875)}
    print("Checkpoint counts (strict vs. OEIS A064152):")
    for cp in checkpoints:
        if cp in expected_counts:
            assert (strict_counts[cp], oeis_counts[cp]) == expected_counts[cp], (
                f"Checkpoint mismatch at {cp}: got {(strict_counts[cp], oeis_counts[cp])}, expected {expected_counts[cp]}"
            )
        print(f"  10^{int(round(math.log10(cp)))}: strict={strict_counts[cp]:,}  oeis={oeis_counts[cp]:,}  diff={oeis_counts[cp] - strict_counts[cp]}")
    print(f"Equality hits p - k! == nextprime(k)^2 for p <= {limit:,}: {eq_hits}")

    # Independent check of second sharpness witness p = 6,227,021,089 = 13! + 17^2
    p2 = 6_227_021_089
    assert is_prime_det64(p2), "6227021089 failed primality check"
    assert math.factorial(13) < p2 < math.factorial(14)
    assert next_prime(13) == 17
    assert p2 - math.factorial(13) == 17 ** 2
    for fk in range(1, 14):
        diff = p2 - math.factorial(fk)
        assert diff > 1 and not is_prime_det64(diff), f"p2 - {fk}! is not composite"
        assert math.gcd(diff, math.factorial(fk)) == 1
        assert diff >= next_prime(fk) ** 2
    print(f"Second sharpness witness verified: p = {p2:,} = 13! + 17^2 (prime, all 13 subtractions composite)")

    # Scan candidate equality points k! + nextprime(k)^2 for 1 <= k <= 20
    eq_k_upto_20 = []
    for fk in range(1, 21):
        npk = next_prime(fk)
        cand = math.factorial(fk) + npk * npk
        if is_prime_det64(cand):
            ok = True
            j = 1
            while math.factorial(j) < cand:
                d = cand - math.factorial(j)
                if d <= 1 or is_prime_det64(d):
                    ok = False
                    break
                j += 1
            if ok:
                eq_k_upto_20.append((fk, npk, cand))
    print(f"Equality witnesses k! + nextprime(k)^2 for 1 <= k <= 20: {eq_k_upto_20}")
    assert eq_k_upto_20 == [(6, 7, 769), (13, 17, 6227021089)], f"Unexpected equality list: {eq_k_upto_20}"
    print("ALL PYTHON CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
