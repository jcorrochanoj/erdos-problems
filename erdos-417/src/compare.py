#!/usr/bin/env python3
"""Cross-check the outputs of implementations A and B against each other, against
published data (OEIS b-files, OEIS A221283, the Problem-a-Day table) and against the
independent summatory-totient checksum.

usage: compare.py --oeis DIR --phisum BIN [--a A.csv A.log]... [--b B.csv B.log]...
                  [--dense B_dense.csv] [--json out.json]
Exit status 0 iff every check passes.
"""
import argparse, csv, json, re, subprocess, sys

# Table from the Problem-a-Day working report (2026-07-28): x -> (V, V')
REPORT = {1: (1, 1), 2: (2, 1), 3: (2, 2), 10: (6, 4), 100: (38, 34), 1000: (291, 264),
          10**4: (2374, 2160), 10**5: (20254, 18412), 10**6: (180184, 163861),
          5 * 10**6: (840178, 763727), 10**7: (1634372, 1485793)}

ap = argparse.ArgumentParser()
ap.add_argument("--oeis", required=True)
ap.add_argument("--phisum", required=True)
ap.add_argument("--a", nargs=2, action="append", default=[])
ap.add_argument("--b", nargs=2, action="append", default=[])
ap.add_argument("--dense")
ap.add_argument("--json")
args = ap.parse_args()

checks, fails = [], 0


def check(name, ok, detail=""):
    global fails
    checks.append({"check": name, "ok": bool(ok), "detail": detail})
    if not ok:
        fails += 1
    print(("PASS " if ok else "FAIL ") + name + (" :: " + detail if detail else ""))


def read_rows(path):
    with open(path) as f:
        return {int(r["x"]): r for r in csv.DictReader(f)}


def read_bfile(path):
    d = {}
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        n, v = line.split()[:2]
        d[int(n)] = int(v)
    return d


def summary(path):
    for line in open(path):
        if line.startswith("SUMMARY"):
            return dict(kv.split("=", 1) for kv in line.split()[1:])
    raise SystemExit("no SUMMARY line in " + path)


A = [(read_rows(c), summary(l), c) for c, l in args.a]
B = [(read_rows(c), summary(l), c) for c, l in args.b]
bV = read_bfile(args.oeis + "/b264810.txt")    # V(n)
bVp = read_bfile(args.oeis + "/b061070.txt")   # V'(n)
a221283 = read_bfile(args.oeis + "/b221283.txt")  # V(10^n)

for rows, summ, name in A + B:
    tag = name.split("/")[-1]
    # 1. Problem-a-Day table
    bad = [x for x, (v, vp) in REPORT.items() if x in rows and
           (int(rows[x]["Vprime"]) != vp or (rows[x]["V_valid"] == "1" and int(rows[x]["V"]) != v))]
    n = sum(1 for x in REPORT if x in rows)
    check(f"{tag}: Problem-a-Day table ({n} rows)", n > 0 and not bad, f"mismatch at {bad}" if bad else "")
    # 2. OEIS b-files 1..10000
    small = [x for x in rows if x <= 10000]
    badp = [x for x in small if int(rows[x]["Vprime"]) != bVp[x]]
    badv = [x for x in small if rows[x]["V_valid"] == "1" and int(rows[x]["V"]) != bV[x]]
    nv = sum(1 for x in small if rows[x]["V_valid"] == "1")
    check(f"{tag}: A061070 b-file V'(n), n=1..{max(small)}", small and not badp, f"bad {badp[:5]}" if badp else "")
    check(f"{tag}: A264810 b-file V(n), {nv} values", nv > 0 and not badv, f"bad {badv[:5]}" if badv else "")
    # 3. A221283
    pts = [(k, 10**k) for k in a221283 if 10**k in rows and rows[10**k]["V_valid"] == "1"]
    badk = [k for k, x in pts if int(rows[x]["V"]) != a221283[k]]
    check(f"{tag}: A221283 V(10^k), k={[k for k, _ in pts]}", pts and not badk, f"bad {badk}" if badk else "")
    # 4. internal sanity: V' <= V, E = V - V', monotone
    xs = sorted(rows)
    ok = all(int(rows[x]["Vprime"]) <= int(rows[x]["V"]) and int(rows[x]["E"]) == int(rows[x]["V"]) - int(rows[x]["Vprime"])
             for x in xs if rows[x]["V_valid"] == "1")
    ok &= all(int(rows[x]["Vprime"]) <= int(rows[y]["Vprime"]) for x, y in zip(xs, xs[1:]))
    check(f"{tag}: V'<=V, E=V-V', V' monotone", ok)

# 5. A vs B on every common checkpoint
for ra, _, na in A:
    for rb, _, nb in B:
        common = sorted(set(ra) & set(rb))
        badp = [x for x in common if ra[x]["Vprime"] != rb[x]["Vprime"]]
        both = [x for x in common if ra[x]["V_valid"] == "1" and rb[x]["V_valid"] == "1"]
        badv = [x for x in both if ra[x]["V"] != rb[x]["V"]]
        check(f"A={na.split('/')[-1]} vs B={nb.split('/')[-1]}: V' on {len(common)} common x (max {common[-1] if common else None})",
              common and not badp, f"bad {badp[:5]}" if badp else "")
        if both:
            check(f"A vs B: V on {len(both)} common x (max {both[-1]})", not badv, f"bad {badv[:5]}" if badv else "")

if args.dense:
    with open(args.dense) as f:
        d = list(csv.DictReader(f))
    badp = [int(r["n"]) for r in d if int(r["Vprime"]) != bVp[int(r["n"])]]
    badv = [int(r["n"]) for r in d if int(r["V"]) != bV[int(r["n"])]]
    check(f"B dense table n=1..{len(d)} vs A061070 and A264810 b-files", not badp and not badv, f"{badp[:5]} {badv[:5]}")

# 6. sum of phi checksums against the summatory-totient recursion
targets = {}
for _, s, name in A:
    targets[int(s["X"])] = None
    targets[int(s["NMAX"])] = None
for _, s, name in B:
    targets[int(s["L"])] = None
out = subprocess.run([args.phisum] + [str(t) for t in sorted(targets)], capture_output=True, text=True, check=True).stdout
for line in out.split("\n"):
    if line.strip():
        n, v = line.split()
        targets[int(n)] = int(v)
for _, s, name in A:
    check(f"{name.split('/')[-1]}: sum phi(n), n<=X={s['X']} (mod 2^64) = Phi(X)", int(s["sumphi_le_X_mod2^64"]) == targets[int(s["X"])])
    check(f"{name.split('/')[-1]}: sum phi(n), n<=NMAX={s['NMAX']} (mod 2^64) = Phi(NMAX)",
          int(s["sumphi_le_NMAX_mod2^64"]) == targets[int(s["NMAX"])])
    check(f"{name.split('/')[-1]}: {s['spot_checks']} trial-division spot checks, no odd values",
          s["spot_mismatch"] == "0" and s["odd_values"] == "0" and int(s["spot_checks"]) > 0)
for _, s, name in B:
    check(f"{name.split('/')[-1]}: sum phi(n), n<=L={s['L']} (mod 2^64) = Phi(L)", int(s["sumphi_le_L_mod2^64"]) == targets[int(s["L"])])

print(f"{len(checks) - fails}/{len(checks)} checks passed")
if args.json:
    json.dump({"checks": checks, "passed": len(checks) - fails, "failed": fails}, open(args.json, "w"), indent=1)
sys.exit(1 if fails else 0)
