"""Verificador independiente de testigos (Python puro, enteros exactos; no usa core.py ni C++).
uso: python3 verificar.py [--mitm] log testigo.json ...
Minimalidad EXHAUSTIVA: v_i = signo*L/n_i. Se cuenta, sobre los 2^|A| subconjuntos, cuantos suman 0.
A es primitiva sii el recuento es exactamente 2 (vacio y total). Dos metodos:
 (DP)   dict suma -> numero de subconjuntos, termino a termino (primero los de mayor factor primo). Tras cada
        termino se tiran las sumas s no divisibles por g = mcd(v de los terminos pendientes): lo que falta suma un
        multiplo de g, asi que esas s no pueden acabar en 0. No se pierde ningun subconjunto de suma 0.
 (MITM) con --mitm y |A|<=46: dos mitades de 2^(|A|/2) sumas y recuento de todos los pares de suma 0, sin podas.
"""
import json, sys
from collections import Counter
from fractions import Fraction
from math import gcd, lcm


def mayor_primo(n):
    p, d = 1, 2
    while n > 1:
        while n % d == 0:
            p, n = d, n // d
        d += 1
    return p


def paso(c, x):
    d = Counter(c)
    for s, m in c.items():
        d[s + x] += m
    return d


def dp(T, L):
    v = [s * (L // n) for n, s in sorted(T, key=lambda t: (-mayor_primo(t[0]), t[0]))]
    c = Counter({0: 1})
    for i, x in enumerate(v):
        c = paso(c, x)
        g = gcd(*v[i + 1:]) if i + 1 < len(v) else 0
        c = Counter({s: m for s, m in c.items() if (s % g == 0 if g else s == 0)})
    return c[0]


def mitm(T, L):
    v = [s * (L // n) for n, s in T]
    h = []
    for w in (v[::2], v[1::2]):
        c = Counter({0: 1})
        for x in w:
            c = paso(c, x)
        h.append(c)
    assert sum(h[0].values()) * sum(h[1].values()) == 2 ** len(T)
    return sum(m * h[1].get(-s, 0) for s, m in h[0].items())


if __name__ == "__main__":
    a = sys.argv[1:]
    M = a[0] == "--mitm"
    a = a[M:]
    log, bad = open(a[0], "a"), 0
    # control del propio metodo: un conjunto de suma 0 NO primitivo debe dar 4, y uno de suma no nula, 1
    assert dp([(1, 1), (2, -1), (3, -1), (6, -1)], 6) == 2
    assert dp([(2, 1), (3, -1), (6, -1), (10, 1), (15, -1), (30, -1)], 30) == 4 and dp([(2, 1), (3, 1)], 6) == 1
    for f in a[1:]:
        d = json.load(open(f))
        N, k, T = d["N"], d["claimed_a"], [tuple(t) for t in d["terms"]]
        ns = [n for n, _ in T]
        c1 = len(T) == k == len(set(ns)) and all(type(n) is int and 1 <= n <= N for n in ns) and all(s in (1, -1) for _, s in T)
        c2 = sum(Fraction(s, n) for n, s in T) == 0
        L = lcm(*ns)
        z = dp(T, L)
        z2 = mitm(T, L) if M and k <= 46 else None
        ok = c1 and c2 and z == 2 and z2 in (None, 2)
        bad += not ok
        s = f"{f}: N={N} |A|={k} denominadores/signos={c1} suma0={c2} subconjuntos_suma_0(DP)={z} (MITM)={z2} -> {'PRIMITIVA' if ok else 'FALLO'}"
        print(s, flush=True)
        print(s, file=log, flush=True)
    sys.exit(bad > 0)
