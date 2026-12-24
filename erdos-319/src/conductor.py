"""uso: conductor.py N0 N1 L0 hilos tl_por_pregunta log dir_testigos
Calcula a(N) para N0..N1 con ./bloques. Todo testigo se comprueba aqui con Fraction.
Si N0>1 parte de dir_testigos/N_{N0-1}.json si existe (y si no, desde 0)."""
import json, os, subprocess, sys, time
from fractions import Fraction
from core import active, HERE
N0, N1, L0, T, TL = map(int, sys.argv[1:6])
LOG = os.path.join(HERE, sys.argv[6]); D = os.path.join(HERE, sys.argv[7]); os.makedirs(D, exist_ok=True)
known = {int(a): int(b) for a, b in (l.split() for l in open(os.path.join(HERE, "fuentes/b402839.txt")) if l[0] != "#")}
fh = open(LOG, "w")


def log(s, scr=True):
    fh.write(s + "\n"); fh.flush()
    if scr:
        print(s, flush=True)


wit, prev, closed, ok = [], None, True, True
f = os.path.join(D, f"N_{N0-1}.json")
if os.path.exists(f):
    wit = json.load(open(f))["terms"]
log(time.strftime("# %Y-%m-%d %H:%M:%S ") + f"N={N0}..{N1} L0={L0} hilos={T} inicio={len(wit)}")
for N in range(N0, N1 + 1):
    U = active(N)
    if U != prev:
        t = time.time()
        while True:
            k = len(wit) + 1
            r = subprocess.run([os.path.join(HERE, "bloques"), str(L0), str(k), str(T), str(TL), *map(str, U)], capture_output=True, text=True)
            log(f"--- N={N} k={k} activos={U}\n" + r.stdout + r.stderr, False)
            F = [l for l in r.stdout.splitlines() if l.startswith("FOUND")]
            if F:
                w = [int(x) for x in F[0].split(":")[1].split()]
                assert sum(Fraction(1, x) for x in w) == 0 and len({abs(x) for x in w}) == len(w) >= k and all(abs(x) <= N for x in w)
                wit = [[abs(x), 1 if x > 0 else -1] for x in w]
                continue
            closed = "INFEASIBLE" in r.stdout.splitlines()
            how = r.stdout.splitlines()[-2] + f" para tamano>={k} ({time.time()-t:.1f}s)"
            break
    else:
        how = "mismos activos que N-1"
    prev = U
    a = len(wit)
    if a:
        json.dump({"N": N, "claimed_a": a, "terms": wit}, open(os.path.join(D, f"N_{N}.json"), "w"))
    st = "" if N not in known else ("OK" if known[N] == a and closed else "*** DISTINTO ***")
    ok &= "DIST" not in st
    log(f"a({N}) {'=' if closed else '>='} {a}  OEIS={known.get(N)} {st} |activos|={len(U)} {how}")
log("RESULTADO: " + ("todo coincide con OEIS / sin discrepancias" if ok else "HAY DISCREPANCIAS O CASOS SIN CERRAR"))
