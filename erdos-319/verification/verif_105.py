"""Independent check of the 56-term witness for N = 105 (exact fractions, quartered meet-in-the-middle count).
Packaged version: default path ../results/witnesses/N_105.json; the reference list is the corrected one (-25)."""
import json
from fractions import Fraction
from collections import Counter
from math import lcm
import os, sys
p = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "witnesses", "N_105.json")
d = json.load(open(p)); t = d["terms"]; N = d["N"]
dens = [n for n, s in t]
print("k", len(t), "rango/distintos/signos", all(1 <= n <= N for n in dens) and len(set(dens)) == len(dens) and all(s in (1,-1) for n, s in t))
print("suma", sum(Fraction(s, n) for n, s in t))
L = lcm(*dens); v = [s * (L // n) for n, s in t]
def subs(xs):
    c = Counter([0])
    for x in xs:
        c2 = Counter(c)
        for y, m in c.items(): c2[y + x] += m
        c = c2
    return c
k = len(v); q = [k*i//4 for i in range(5)]
P = [subs(v[q[i]:q[i+1]]) for i in range(4)]
ab = Counter()
for a, ma in P[0].items():
    for b, mb in P[1].items(): ab[a+b] += ma*mb
cd = Counter()
for c, mc in P[2].items():
    for dd, md in P[3].items(): cd[c+dd] += mc*md
print("subconjuntos suma 0:", sum(m * cd.get(-s, 0) for s, m in ab.items()))
rep = "1, −10, −11, −13, −17, −18, −19, −20, −21, −22, −24, −25, 26, −27, −28, −30, −32, −33, 34, −35, −36, 38, −40, −42, −44, −45, −48, 51, −52, −54, 55, −56, −57, −60, 63, −65, −66, 68, −70, −72, 75, 77, −78, 80, −84, −85, −88, 90, 91, 95, −96, −99, 100, −102, −104, −105"
import re
A = [int(x) for x in re.findall(r"-?\d+", rep.replace("\u2212", "-"))]
J = [n * s for n, s in t]
print("lista informe == JSON:", A == J, len(A))
if A != J:
    print("difieren en:", [(a, j) for a, j in zip(A, J) if a != j])
