"""REVISOR: verificador de testigos desde cero. Python puro (Fraction) + fuerza bruta C++ (rev_mitm) opcional.
uso: python3 rev_testigos.py [rev_mitm] -> comprueba results/witnesses/ y los enfrenta a results/a_72_107.csv.
Minimalidad en Python: todos los subconjuntos de suma 0 por eliminacion de primos: se tratan los terminos por
primo p descendente; tras decidir todos los multiplos de p la suma parcial debe ser p-entera (el resto lo es)."""
import json, os, subprocess, sys
from fractions import Fraction
from math import lcm

# Packaged layout: reads ../results/witnesses/ and the table ../results/a_72_107.csv.
# Usage: python3 rev_testigos.py [path/to/rev_mitm]   (default: ./rev_mitm next to this script)
R = os.path.dirname(os.path.abspath(__file__)); E = os.path.dirname(R); RES = os.path.join(E, "results")
MITM = sys.argv[1] if len(sys.argv) > 1 else os.path.join(R, "rev_mitm")
CL = {}
for l in open(os.path.join(E, "src/fuentes/b402839.txt")):
    if l[0] != "#":
        a, b = l.split(); CL[int(a)] = int(b)
TAB = {}
for l in list(open(os.path.join(RES, "a_72_107.csv")))[1:]:
    n, v, wf, _ = l.strip().split(","); CL[int(n)] = int(v); TAB[int(n)] = wf


def ceros(T):
    """numero de subconjuntos (con el vacio) de suma 0; exacto."""
    Lc = lcm(*[n for n, _ in T]); rest = list(T); D = {0: 1}
    for p in [q for q in range(max(n for n, _ in T), 1, -1) if all(q % d for d in range(2, q))]:
        for n, s in [t for t in rest if t[0] % p == 0]:
            x = s * (Lc // n); E2 = dict(D)
            for y, m in D.items():
                E2[y + x] = E2.get(y + x, 0) + m
            D = E2
        rest = [t for t in rest if t[0] % p]
        pk = 1
        while Lc % (pk * p) == 0:
            pk *= p
        D = {y: m for y, m in D.items() if y % pk == 0}
    for n, s in rest:  # solo puede quedar n = 1
        assert n == 1
        E2 = dict(D)
        for y, m in D.items():
            E2[y + s * Lc] = E2.get(y + s * Lc, 0) + m
        D = E2
    return D.get(0, 0)


assert ceros([(1, 1), (2, -1), (3, -1), (6, -1)]) == 2
assert ceros([(2, 1), (3, -1), (6, -1), (10, 1), (15, -1), (30, -1)]) == 4
bad = 0; vis = set(); memo = {}; brute = {}
for dr in ("witnesses",):
    for f in sorted(os.listdir(os.path.join(RES, dr))):
        if not f.endswith(".json"):
            continue
        d = json.load(open(os.path.join(RES, dr, f))); N = int(f[2:-5]); T = [tuple(t) for t in d["terms"]]
        ns = [n for n, _ in T]
        ok = d["N"] == N and d["claimed_a"] == len(T) and all(type(n) is int and 1 <= n <= N for n in ns) and len(set(ns)) == len(ns) and all(s in (1, -1) for _, s in T)
        ok = ok and sum((Fraction(s, n) for n, s in T), Fraction(0)) == 0 and len(T) == CL[N]
        key = tuple(sorted(T))
        if key not in memo:
            memo[key] = ceros(T)
            r = subprocess.run([MITM] + [str(n * s) for n, s in T], capture_output=True, text=True)
            brute[key] = r.stdout.strip()
        ok = ok and memo[key] == 2 and brute[key] == "2"
        bad += not ok; vis.add(N)
        print(f"{dr}/{f} |A|={len(T)} reclamado={CL[N]} ceros_python={memo[key]} ceros_fuerza_bruta={brute[key]} {'OK' if ok else 'FALLO'}", flush=True)
# every N in 72..107 must be covered by the table, with a witness file whose denominators are <= N
cov = 0
for n in range(72, 108):
    wf = TAB.get(n)
    if wf is None or not os.path.exists(os.path.join(RES, wf)):
        print(f"N={n}: sin testigo en la tabla"); bad += 1; continue
    d = json.load(open(os.path.join(RES, wf))); mx = max(t[0] for t in d["terms"])
    ok = int(os.path.basename(wf)[2:-5]) in vis and len(d["terms"]) == CL[n] and mx <= n
    cov += ok; bad += not ok
    if not ok:
        print(f"N={n}: testigo {wf} no valido (max denominador {mx})")
print("N=72..107 cubiertos por la tabla con testigo valido:", cov, "/ 36")
print("distintos:", len(memo), "FALLOS:", bad)
sys.exit(1 if bad else 0)
