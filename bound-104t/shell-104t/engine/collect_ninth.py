#!/usr/bin/env python3
"""Collect and check the unrestricted fourth-member census of the ninth scale.

usage: collect_ninth.py OUT_PREFIX LAYER_DIR

The layer lists every five whose four smallest members have largest member in (LOW, HIGH] and
sum in [20T, 4*HIGH-5).  Checks:
  * every block is done, the blocks tile [S_lo, S_hi), S_lo = 20T and S_hi = 4*HIGH-5;
  * every '5:' line is a genuine five, reported with the sum of its four smallest members,
    that sum lies in the block that reported it, and the fourth member lies in (LOW, HIGH];
  * no five is reported twice (a five has one set of four smallest members);
  * no six and no failed self-check anywhere.
Writes OUT_PREFIX.csv (every five, ascending members, sorted), OUT_PREFIX-inside.csv (the fives
whose largest member is at most HIGH: the ninth quotients) and OUT_PREFIX.json.
Exit code 1 on any problem.
"""
import sys, os, re, json, hashlib, math

FLOOR = 20 * 10**12

def is_square(n):
    r = math.isqrt(n); return r * r == n

prefix, d = sys.argv[1], sys.argv[2]
txt = open(os.path.join(d, "layer.txt")).read()
m = re.search(r"LOW=(\d+) HIGH=(\d+) S=\[(\d+),(\d+)\) block=(\d+) engine=(\S+) ([0-9a-f]{64}) src=([0-9a-f]{64})", txt)
low, high, slo, shi, block = (int(x) for x in m.groups()[:5])
problems = []
if slo != FLOOR: problems.append(f"the layer starts at {slo}, not at the 20T floor")
if shi != 4 * high - 5: problems.append(f"the layer ends at {shi}, not at 4*HIGH-5")
blocks = sorted(tuple(map(int, l.split())) for l in open(os.path.join(d, "blocks.txt")))
totals = {}; fives = {}; lines5 = linesM = 0; six = []; pos = slo
for lo, hi in blocks:
    if lo != pos: problems.append(f"block gap at {lo}")
    pos = hi
    done = os.path.join(d, f"blk-{lo}.done")
    if not os.path.exists(done):
        problems.append(f"block {lo} not done"); continue
    t = open(done).read()
    if f"S_done={hi-lo} " not in t: problems.append(f"block {lo} S_done mismatch: {t[:60]}")
    for key, val in re.findall(r"([A-Za-z0-9_-]+)=(\d+)(?=\s)", t):
        totals[key] = totals.get(key, 0) + int(val)
    w = re.search(r"wall=([0-9.]+)s", t)
    if w: totals["wall_seconds"] = round(totals.get("wall_seconds", 0) + float(w.group(1)), 1)
    n5 = 0
    for line in open(os.path.join(d, f"blk-{lo}.out")):
        if line.startswith("5:"):
            lines5 += 1; n5 += 1
            mm = re.match(r"5: \[([0-9,]+)\] S=(\d+)", line)
            r = tuple(sorted(map(int, mm.group(1).split(",")))); s = int(mm.group(2))
            ok = len(set(r)) == 5 and r[0] > 0 and all(is_square(r[i] + r[j]) for i in range(5) for j in range(i + 1, 5))
            if not ok: problems.append(f"not a five: {r}"); continue
            if "VERIFY FAILED" in line: problems.append(f"self-check failed: {line.strip()}")
            if sum(r[:4]) != s: problems.append(f"five {r} reported with sum {s}, not with its four smallest members")
            if not (lo <= s < hi): problems.append(f"five {r} with sum {s} in the output of block {lo}")
            if not (low < r[3] <= high): problems.append(f"fourth member outside the band: {r}")
            if r in fives: problems.append(f"five reported twice: {r}")
            fives[r] = s
        elif line.startswith("M:"): linesM += 1
        elif "6-SET" in line: six.append(line.strip())
    mm = re.search(r" 5-sets=(\d+) ", t)
    if not mm or int(mm.group(1)) != n5: problems.append(f"block {lo}: {n5} five lines, counter says {mm.group(1) if mm else '?'}")
    err = os.path.join(d, f"blk-{lo}.err")
    if os.path.exists(err) and re.search(r"FATAL|VERIFY FAILED", open(err, errors="replace").read()):
        problems.append(f"block {lo}: FATAL or VERIFY FAILED in its log")
if pos != shi: problems.append(f"blocks end at {pos}, not {shi}")
if six: problems.append(f"six-set lines: {len(six)}")
if os.path.exists(os.path.join(d, "SIXSET_FOUND.txt")): problems.append("SIXSET_FOUND.txt present")

rows = sorted(fives)
inside = [r for r in rows if r[4] <= high]
def dump(path, data):
    with open(path, "w", newline="\n") as f:
        for r in data: f.write(",".join(map(str, r)) + "\n")
    return hashlib.sha256(open(path, "rb").read()).hexdigest()
sha_all = dump(prefix + ".csv", rows)
sha_in = dump(prefix + "-inside.csv", inside)
summary = dict(low=low, high=high, S=[slo, shi], block=block, blocks=len(blocks), engine=m.group(6),
               binary_sha256=m.group(7), source_sha256=m.group(8), layer=txt.strip(),
               five_lines=lines5, distinct_fives=len(rows), fives_with_largest_member_up_to_high=len(inside),
               multi_extension_lines=linesM, six_sets=six, engine_totals=totals,
               fives_csv_sha256=sha_all, inside_csv_sha256=sha_in,
               problems=problems[:50], problem_count=len(problems))
json.dump(summary, open(prefix + ".json", "w"), indent=1)
print(json.dumps({k: summary[k] for k in ("low", "high", "blocks", "five_lines", "distinct_fives",
                                          "fives_with_largest_member_up_to_high", "multi_extension_lines",
                                          "six_sets", "problem_count")}))
for p in problems[:12]: print("PROBLEM:", p)
sys.exit(1 if problems else 0)
