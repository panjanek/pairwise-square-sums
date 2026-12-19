#!/usr/bin/env python3
"""Collect and check the output of finished layers of the shell search.

usage: collect.py OUT_PREFIX LAYER_DIR [LAYER_DIR ...]

Every layer directory holds layer.txt, blocks.txt, blk-<lo>.out and blk-<lo>.done.
Checks, for the union of the layers (which must share E and the mode, and have contiguous
G -> F intervals):
  * every block of every layer is done, and the blocks tile [S_lo, S_hi) of the layer;
  * every reported five is a genuine five of the right class pattern inside the shell;
  * every five is reported from EVERY base the engine is obliged to process (all bases with both
    smaller members 2 mod 3 in the homogeneous mode with the mod-3 rule, all bases holding the
    exceptional member in the exception mode).  A missing report means a hole in the run.
Writes OUT_PREFIX.csv (distinct fives, ascending members, sorted) and OUT_PREFIX.json.
"""
import sys, os, re, json, hashlib, math

def is_square(n):
    if n < 0: return False
    r = math.isqrt(n); return r * r == n

def exception_at(r):
    if any(x % 3 == 0 for x in r): return None
    exc = [i for i, x in enumerate(r) if x % 16 == 14]
    reg = [x % 32 for x in r if x % 16 == 2]
    return exc[0] if len(exc) == 1 and len(reg) == 4 and len(set(reg)) == 1 else None

def homogeneous(r):
    return len(set(x % 32 for x in r)) == 1 and r[0] % 32 in (2, 18) and all(x % 3 for x in r)

MIN_S = int(os.environ.get("MIN_S", "0"))
prefix = sys.argv[1]
layers = []
for d in sys.argv[2:]:
    txt = open(os.path.join(d, "layer.txt")).read()
    m = re.search(r"E=(\d+) G=(\d+) F=(\d+) S=\[(\d+),(\d+)\) block=(\d+) flags=(.*?) ([0-9a-f]{64}) src=([0-9a-f]{64})", txt)
    E, G, F, slo, shi, block = (int(x) for x in m.groups()[:6])
    flags = m.group(7)
    layers.append(dict(dir=d, E=E, G=G, F=F, slo=slo, shi=shi, block=block, flags=flags,
                       binary=m.group(8), source=m.group(9),
                       exc="S4_SHELL_EXC" in flags, mod3="S4_SHELL_MOD3=0" not in flags))
layers.sort(key=lambda L: L["G"])
E = layers[0]["E"]; exc = layers[0]["exc"]; mod3 = layers[0]["mod3"]
problems = []
for a, b in zip(layers, layers[1:]):
    if a["F"] != b["G"]: problems.append(f"layers not contiguous: {a['F']} then {b['G']}")
if layers[0]["G"] != E: problems.append("first layer does not start at E")
for L in layers:
    if L["E"] != E or L["exc"] != exc or L["mod3"] != mod3: problems.append("layers differ in E or mode")
Ftop = layers[-1]["F"]

totals = {}; lines5 = 0; linesM = 0; six = []
reports = {}        # five -> set of S it was reported with
for L in layers:
    blocks = sorted(tuple(map(int, l.split())) for l in open(os.path.join(L["dir"], "blocks.txt")))
    if MIN_S:      # only the blocks at or above MIN_S are required (the rest is covered elsewhere)
        blocks = [b for b in blocks if b[0] >= MIN_S]
        L = dict(L, slo=max(L["slo"], MIN_S))
    pos = L["slo"]
    for lo, hi in blocks:
        if lo != pos: problems.append(f"{L['dir']}: block gap at {lo}")
        pos = hi
        done = os.path.join(L["dir"], f"blk-{lo}.done")
        if not os.path.exists(done):
            problems.append(f"{L['dir']}: block {lo} not done"); continue
        t = open(done).read()
        if f"S_done={hi-lo} " not in t: problems.append(f"{L['dir']}: block {lo} S_done mismatch: {t[:60]}")
        for key, val in re.findall(r"([A-Za-z0-9_-]+)=(\d+)(?=\s)", t):
            totals[key] = totals.get(key, 0) + int(val)
        w = re.search(r"wall=([0-9.]+)s", t)
        if w: totals["wall_seconds"] = round(totals.get("wall_seconds", 0) + float(w.group(1)), 1)
        out = os.path.join(L["dir"], f"blk-{lo}.out")
        for line in open(out):
            if line.startswith("5:"):
                lines5 += 1
                m = re.match(r"5: \[([0-9,]+)\] S=(\d+)", line)
                r = tuple(sorted(map(int, m.group(1).split(","))))
                reports.setdefault(r, set()).add(int(m.group(2)))
            elif line.startswith("M:"): linesM += 1
            elif "6-SET" in line: six.append(line.strip())
    if pos != L["shi"]: problems.append(f"{L['dir']}: blocks end at {pos}, not {L['shi']}")

fives = sorted(reports)
missing = 0; outside = 0; bad = 0
for r in fives:
    ok = all(is_square(r[i] + r[j]) for i in range(5) for j in range(i + 1, 5)) and len(set(r)) == 5 and r[0] > 0
    e = exception_at(r)
    ok = ok and ((e is not None) if exc else homogeneous(r))
    if not ok:
        bad += 1; problems.append(f"not a five of the mode: {r}"); continue
    if not (r[3] > E and r[4] <= Ftop):
        outside += 1; problems.append(f"five outside the shell: {r}"); continue
    for i in range(3):
        for j in range(i + 1, 3):
            S = r[i] + r[j] + r[3] + r[4]
            if exc: obliged = e in (i, j, 3, 4)
            else: obliged = (not mod3) or (r[i] % 3 == 2 and r[j] % 3 == 2)
            if obliged and S >= MIN_S and S not in reports[r]:
                missing += 1; problems.append(f"five {r} not reported from base sum {S}")

with open(prefix + ".csv", "w", newline="\n") as f:
    for r in fives: f.write(",".join(map(str, r)) + "\n")
sha = hashlib.sha256(open(prefix + ".csv", "rb").read()).hexdigest()
summary = dict(E=E, F=Ftop, mode="exception" if exc else "homogeneous", mod3_rule=mod3,
               layers=[dict(dir=os.path.basename(L["dir"].rstrip("/")), G=L["G"], F=L["F"], S=[L["slo"], L["shi"]],
                            flags=L["flags"], binary_sha256=L["binary"], source_sha256=L["source"]) for L in layers],
               five_lines=lines5, distinct_fives=len(fives), multi_extension_lines=linesM, six_sets=six,
               missing_base_reports=missing, bad_fives=bad, outside_shell=outside, min_base_sum_required=MIN_S,
               engine_totals=totals, fives_csv_sha256=sha, problems=problems[:50], problem_count=len(problems))
json.dump(summary, open(prefix + ".json", "w"), indent=1)
print(json.dumps({k: summary[k] for k in ("E", "F", "mode", "five_lines", "distinct_fives", "multi_extension_lines",
                                          "six_sets", "missing_base_reports", "bad_fives", "outside_shell", "problem_count")}))
for p in problems[:12]: print("PROBLEM:", p)
sys.exit(1 if problems else 0)
