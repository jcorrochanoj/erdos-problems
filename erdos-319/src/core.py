"""Nucleo exacto para Erdos 319: poda p-adica, enumeracion y separacion."""
import ctypes, os
from math import lcm
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(HERE, "libsep.so"))
lib.separate.restype = ctypes.c_int64
lib.enum_rel.restype = ctypes.c_int64


def ppowers(N):
    out = []
    for p in range(2, N + 1):
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            q = p
            while q <= N:
                out.append((p, q))
                q *= p
    return out


def congruence(p, q, U):
    """Poda 1: sum_{q|n} x_n*(Lq/n) = 0 mod M. Devuelve (elementos, coefs, M)."""
    G = [n for n in U if n % q == 0]
    if not G:
        return None
    Lq = lcm(*G)
    vL = 0
    while Lq % p ** (vL + 1) == 0:
        vL += 1
    vq = 0
    while q % p ** (vq + 1) == 0:
        vq += 1
    return G, [Lq // n for n in G], p ** (vL - vq + 1)


def active(N):
    """Elementos que pueden aparecer en alguna relacion segun las congruencias (punto fijo)."""
    U = list(range(1, N + 1))
    while True:
        bad = set()
        for p, q in ppowers(N):
            c = congruence(p, q, [n for n in U if n not in bad])
            if not c:
                continue
            G, C, M = c
            for i, n in enumerate(G):
                R = {0}
                for j, cj in enumerate(C):
                    if j != i:
                        R = {(r + s * cj) % M for r in R for s in (-1, 0, 1)}
                        if len(R) == M:
                            break
                if (-C[i]) % M not in R:
                    bad.add(n)
        if not bad:
            return U
        U = [n for n in U if n not in bad]


def separate(terms, maxout=200):
    """terms: [(n,signo)]. Devuelve (num. subconjuntos no vacios de suma 0, lista de cortes propios)."""
    L = lcm(*[n for n, _ in terms])
    v = (ctypes.c_int64 * len(terms))(*[s * (L // n) for n, s in terms])
    out = (ctypes.c_uint64 * maxout)()
    no = ctypes.c_int(0)
    c = lib.separate(len(terms), v, maxout, out, ctypes.byref(no))
    return c, [tuple(t for i, t in enumerate(terms) if out[j] >> i & 1) for j in range(no.value)]


def enum_rel(U, maxsize, cap=5_000_000):
    if not U:
        return []
    L = lcm(*U)
    assert L * 10 < 2 ** 62 and len(U) <= 64
    v = (ctypes.c_int64 * len(U))(*[L // n for n in U])
    a = np.zeros(cap, dtype=np.uint64)
    b = np.zeros(cap, dtype=np.uint64)
    P = ctypes.POINTER(ctypes.c_uint64)
    k = lib.enum_rel(len(U), v, maxsize, ctypes.c_int64(cap), a.ctypes.data_as(P), b.ctypes.data_as(P))
    assert k >= 0, "cap"
    res = []
    for s, p in zip(a[:k].tolist(), b[:k].tolist()):
        res.append(tuple((n, 1 if p >> i & 1 else -1) for i, n in enumerate(U) if s >> i & 1))
    return res
