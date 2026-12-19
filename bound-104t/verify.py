#!/usr/bin/env python3
"""Check the evidence in this folder without running a search (Python 3.11+, standard library).

    python3 -B verify.py [--report FILE] [--closure] [--release DIR]

It reads the files of this folder only and answers one question: do the published records say,
consistently, what README.md says they say?

  integrity     every file equals its line in SHA256SUMS
  Lean          the 27 files are a closed set, use no escape hatch, and lean/check.out is the
                record of a compile and kernel replay of exactly these files
  fives         each of the four lists is the file its receipt names; every row is a five of the
                kind the Lean hypothesis speaks of, inside the range the search covered
  closures      every closure receipt names its list by hash and reports no sixth member
  shell         the 6,691 blocks tile their ranges; the second execution of every block agrees
                with the first in every counter (one block is settled by a third execution)
  bands         the same for the 19,400 blocks of the band censuses of the premises
  certificates  the 24 certificates of the premises are linked to each other, to the Lean files
                and to the band list by the hashes they name; their counts agree with the block
                records and add up; none reports a six
  ordinary      the records of the ordinary census join without a gap from 12T to 20T
  near misses   every listed set has exactly 14 square pair sums

--closure      also repeats the search for a sixth member on the lists in fives/: the main, quarter
               and band lists and the 28,290 census fives the ninth scale needs
--release DIR  also checks the two large lists that are not in git, if you downloaded them to DIR

What this does not do: it does not repeat the searches, so it cannot show that a list is
complete. That rests on the two executions of every block and on the programs, which are here
to be read and run. Exit code 0 and "RESULT: ALL CHECKS PASS" when every check passes.
"""
import collections, gzip, hashlib, json, lzma, os, re, subprocess, sys
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
T = 10 ** 12
L104 = ['M58-104', 'QX58-104', 'N58-104']
L58 = ['A26-30', 'M30-31', 'M31-33', 'M33-34', 'M34-45', 'M45-58', 'QH-A', 'QH30-31', 'QH31-33', 'QH33-34',
       'QH34-45', 'QH45-58', 'QX-A', 'QX30-31', 'QX31-33', 'QX33-34', 'QX34-45', 'QX45-58']
EXPECT_BLOCKS = {'104': 2736, '58': 3955}
NINTH_TOP = 11555555555555            # integer part of 104T / 9
SIX_AND_A_HALF = 6500 * 10 ** 9
KEYS = ['S_done', 'pairs', 'S_ge3', 'triples', '4-sets', '5-sets', '6-sets', 'multi-ext-4sets', 'ext_cand', 'ext_sqrt']
HYPOTHESES = ['ordinaryAll', 'quarter', 'ninth', 'a', 'b', 'c', 'prior', 'band', 'shell', 'quarterShell',
              'quarterException', 'sixteenth', 'ninthShell']
NOT_LISTED = {'SHA256SUMS', 'verification.json', 'verification.local.json'}

results = []


def check(name, ok, detail=''):
    results.append({'check': name, 'passed': bool(ok), 'detail': detail})
    print(('PASS  ' if ok else 'FAIL  ') + name + (('   ' + detail) if detail else ''))
    sys.stdout.flush()
    return ok


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(*parts):
    with open(os.path.join(HERE, *parts), 'rb') as f:
        return f.read()


def load(*parts):
    return json.loads(read(*parts).decode('utf-8'))


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def rows(data):
    return [tuple(int(x) for x in line.split(b',')) for line in data.split(b'\n') if line]


def is_five(u):
    return (len(u) == 5 and 0 < u[0] < u[1] < u[2] < u[3] < u[4]
            and all(is_square(u[i] + u[j]) for i in range(5) for j in range(i + 1, 5)))


def homogeneous(u):
    """All members 2 modulo 32 or all 18 modulo 32, none divisible by 3."""
    return len({x % 32 for x in u}) == 1 and u[0] % 32 in (2, 18) and all(x % 3 for x in u)


def exception(u):
    """Four members in one class 2 or 18 modulo 32, the fifth 14 modulo 16."""
    reg = [x for x in u if x % 32 in (2, 18)]
    return (len(reg) == 4 and len({x % 32 for x in reg}) == 1 and sum(1 for x in u if x % 16 == 14) == 1
            and all(x % 3 for x in u))


def counters(s):
    return dict(re.findall(r'([A-Za-z_0-9-]+)=(\d+)', s))


def csv(fives):
    return ''.join(','.join(map(str, u)) + '\n' for u in fives).encode()


def results_json(name):
    return load('shell-104t', 'results', name)


# ------------------------------------------------------------------ integrity
def integrity():
    listed = {}
    for line in read('SHA256SUMS').decode().split('\n'):
        if line.strip():
            h, name = line.split(None, 1)
            listed[name.strip().lstrip('*')] = h
    present = set()
    for base, dirs, files in os.walk(HERE):
        dirs[:] = [d for d in dirs if d not in ('__pycache__', 'build', 'release', 'work', '.git')]
        for f in files:
            rel = os.path.relpath(os.path.join(base, f), HERE).replace(os.sep, '/')
            if rel not in NOT_LISTED:
                present.add(rel)
    wrong = [n for n in sorted(listed) if n in present and sha(read(*n.split('/'))) != listed[n]]
    missing = sorted(set(listed) - present)
    extra = sorted(present - set(listed))
    check(f'integrity: {len(listed)} files equal their lines in SHA256SUMS', not wrong and not missing and not extra,
          '' if not (wrong or missing or extra) else f'different {wrong[:3]} missing {missing[:3]} not listed {extra[:3]}')


# ------------------------------------------------------------------ Lean
def lean():
    folder = os.path.join(HERE, 'lean')
    files = sorted(f for f in os.listdir(folder) if f.endswith('.lean') and f != 'Axioms.lean')
    text = {f: read('lean', f).decode('utf-8') for f in files}
    imports = {f: re.findall(r'^\s*import\s+(\S+)', t, re.M) for f, t in text.items()}
    inside = {f[:-5] for f in files}
    foreign = sorted({m for ms in imports.values() for m in ms if m not in inside and not m.startswith(('Mathlib', 'Std'))})
    reach, todo = set(), ['ShellLargest']
    while todo:
        m = todo.pop()
        if m in reach or m not in inside:
            continue
        reach.add(m)
        todo += imports[m + '.lean']
    check(f'Lean: {len(files)} files, every import is one of them or Mathlib/Std, all are used by ShellLargest',
          len(files) == 27 and not foreign and reach == inside, f'foreign {foreign} unused {sorted(inside - reach)}' if foreign or reach != inside else '')
    words = [f for f, t in text.items() if re.search(r'\b(sorry|native_decide|axiom|unsafe|implemented_by)\b', t)]
    check('Lean: no sorry, native_decide, axiom, unsafe or implemented_by in any file', not words, str(words) if words else '')
    m = re.search(r'theorem largest_gt_104T(.*?):=', text['ShellLargest.lean'], re.S)
    names = re.findall(r'\((\w+) :', m.group(1)) if m else []
    stated = bool(m) and names[:13] == HYPOTHESES and '104000000000000<v5' in re.sub(r'\s', '', m.group(1))
    check('Lean: largest_gt_104T has the thirteen hypotheses named in README.md and concludes 104T < v 5', stated, str(names))
    out = read('lean', 'check.out').decode('utf-8', 'replace')
    recorded = dict((n, h) for h, n in re.findall(r'^([0-9a-f]{64})\s+\*?(\S+)$', out, re.M))
    same = all(recorded.get(f) == sha(read('lean', f)) for f in files + ['Axioms.lean', 'nanoda.json', 'check.sh'])
    done = re.findall(r'^compiled (\w+)$', out, re.M)
    kernel = re.search(r'Checked (\d+) declarations with no errors', out)
    ax = "'PairwiseSquares.ShellLargest.largest_gt_104T' depends on axioms: [propext, Classical.choice, Quot.sound]" in out
    others = set(re.findall(r'depends on axioms: \[(.*?)\]', out))
    allowed = all(set(x.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in others)
    check('Lean: check.out records the compile of these 27 files, by hash, and ends with CHECK OK',
          same and set(done) == inside and out.rstrip().endswith('== CHECK OK'),
          f'hashes equal {same}, compiled {len(done)}')
    check('Lean: the kernel replay passed and no theorem uses an axiom beyond propext, Classical.choice, Quot.sound',
          bool(kernel) and ax and allowed, f'{kernel.group(1) if kernel else 0} declarations')


# ------------------------------------------------------------------ lists of fives
def lists():
    L = {}
    recorded = {
        'main-104T.csv': results_json('main-104T.json')['fives_csv_sha256'],
        'quarter-104T.csv': results_json('quarter-104T.closure.json')['input_sha256'],
        'ninth-census-104T.csv': results_json('ninth-census-104T.json')['fives_csv_sha256'],
        'band-fives-26T.csv': results_json('quarter-hom.json')['band_fives_sha256'],
    }
    for name, want in recorded.items():
        data = lzma.decompress(read('fives', name + '.xz'))
        L[name] = rows(data)
        r = L[name]
        ok = sha(data) == want and all(is_five(u) for u in r) and len(set(r)) == len(r)
        check(f'fives/{name}: {len(r):,} distinct fives, the file its receipt names', ok, f'sha256 {sha(data)[:16]}')
    summary = results_json('summary-104T.json')

    m = L['main-104T.csv']
    check('main shell list: all members in one class 2 or 18 mod 32, none divisible by 3, 26T < u3, u4 <= 104T',
          len(m) == 186689 == summary['shell']['fives'] and all(homogeneous(u) and u[3] > 26 * T and u[4] <= 104 * T for u in m))

    q = L['quarter-104T.csv']
    h = sum(1 for u in q if homogeneous(u))
    x = sum(1 for u in q if exception(u))
    by = summary['quarterShell_and_quarterException']['by_pattern']
    check('quarter shell list: every row is of the homogeneous or the exception pattern, 26T < 4 u3, 4 u4 <= 104T',
          len(q) == 140091 and h + x == len(q) and (h, x) == (by['H'], by['X'])
          and all(4 * u[3] > 26 * T and 4 * u[4] <= 104 * T for u in q), f'homogeneous {h:,}, exception {x:,}')

    n = L['ninth-census-104T.csv']
    cj = results_json('ninth-census-104T.json')
    inside = [u for u in n if u[4] <= NINTH_TOP]
    inside_bytes = csv(inside)
    check('ninth-scale census list: fourth member in (6.5T, 104T/9], four-smallest sum in [20T, 46,222,222,222,215)',
          len(n) == 744984 == cj['distinct_fives']
          and all(SIX_AND_A_HALF < u[3] <= NINTH_TOP and 20 * T <= sum(u[:4]) < 46222222222215 for u in n))
    check('ninth-scale census list: the fives with fifth member up to 104T/9 are the list the scale-9 closure used',
          len(inside) == 28290 == cj['fives_with_largest_member_up_to_high'] and sha(inside_bytes) == cj['inside_csv_sha256'],
          f'{len(inside):,} fives')

    b = L['band-fives-26T.csv']
    hom = results_json('quarter-hom.json')
    per = collections.Counter()
    for u in b:
        for band in hom['bands']:
            if band['low'] < u[3] <= band['high']:
                per[band['high']] += 1
    check('band list: homogeneous fives with fourth member up to 26T and four-smallest sum at least 20T, counts per band',
          len(b) == 224009 == hom['band_fives'] and all(homogeneous(u) and u[3] <= 26 * T and sum(u[:4]) >= 20 * T for u in b)
          and all(per[band['high']] == band['fives'] for band in hom['bands']))
    part = [u for u in b if u[3] > SIX_AND_A_HALF and u[4] <= 26 * T]
    check('band list: its fives with 6.5T < u3 and u4 <= 26T are in the quarter shell list (homogeneous quotients)',
          len(part) == hom['selected'] and set(part) <= set(q), f'{len(part):,} fives')
    check('band list: the record that names it also names the comparison of both executions of the band censuses',
          hom['replay_summary_sha256'] == sha(read('premises-26t', 'bands', 'summary.json')) and hom['replay_blocks_identical'] == 19400
          and hom['quarter_engine_58T']['identical'] is True, f'{hom["quarter_engine_58T"]["band_fives_same_region"]:,} fives found by both searches up to 58T')
    return L


# ------------------------------------------------------------------ closures
def closures(L):
    tool = sha(read('shell-104t', 'closure', 'close_fives.py'))
    summary = results_json('summary-104T.json')
    lj = results_json('lists.json')
    want = {
        'main-104T.closure.json': (1, 186689, 'main-104T.csv'),
        'quarter-104T.closure.json': (4, 140091, 'quarter-104T.csv'),
        'closure-sixteenth.json': (16, 1000689, lj['sixteenth']['sha256']),
        'closure-ninth-archive-part.json': (9, 1400944, lj['ninth']['sha256_without_new_census']),
        'closure-ninth-new-census-part.json': (9, 28290, results_json('ninth-census-104T.json')['inside_csv_sha256']),
    }
    bad = []
    for path, (mult, n, name) in want.items():
        r = results_json(path)
        ok = (r['status'] == 'ok' and r['multiplier'] == mult and r['rows'] == n and r['methods_agree']
              and r['rows_with_extension_count'] == 0 and not r['rows_with_extension'] and r['tool_sha256'] == tool)
        ok = ok and r['input_sha256'] == (sha(csv(L[name])) if name in L else name)
        if not ok:
            bad.append(path)
    check('closures: five receipts, each for the list its record names, two methods agreeing on every row, no row with a sixth member',
          not bad, str(bad) if bad else 'scales 1, 4, 16, 9 and 9; 2,756,703 rows')
    n9 = lj['ninth']
    check('closures: the lists of the sixteenth and ninth scale are the archive rows plus the census fives the records name',
          lj['sixteenth']['rows'] == lj['sixteenth']['archive_rows'] + lj['sixteenth']['census_fives_with_fifth_member_inside'] == 1000689
          and n9['rows_without_new_census'] == n9['archive_rows'] + n9['old_census_fives_with_fifth_member_inside'] == 1400944
          and n9['rows'] == n9['rows_without_new_census'] + n9['new_census_fives'] == 1429234 and n9['complete'] is True
          and n9['new_census_file_sha256'] == results_json('ninth-census-104T.json')['inside_csv_sha256'])
    check('closures: the summary of the step to 104T has no problem and backs all five new hypotheses',
          summary['problems'] == [] and summary['verdict'].startswith('all hypotheses of largest_gt for F = 104T')
          and summary['sixteenth']['rows'] == 1000689 and summary['ninthShell']['rows'] == 1429234)


def run_closure(L):
    tool = os.path.join(HERE, 'shell-104t', 'closure', 'close_fives.py')
    work = os.path.join(HERE, 'work')
    os.makedirs(work, exist_ok=True)
    jobs = [('main-104T.csv', 1, L['main-104T.csv']), ('quarter-104T.csv', 4, L['quarter-104T.csv']),
            ('ninth-census-inside.csv', 9, [u for u in L['ninth-census-104T.csv'] if u[4] <= NINTH_TOP]),
            ('band-fives-26T.csv', 1, L['band-fives-26T.csv'])]
    for name, mult, data in jobs:
        src, rec = os.path.join(work, name), os.path.join(work, name + '.closure.json')
        with open(src, 'wb') as f:
            f.write(csv(data))
        code = subprocess.call([sys.executable, '-I', '-B', tool, src, '-m', str(mult), '--receipt', rec])
        r = json.load(open(rec)) if os.path.exists(rec) else {}
        check(f'closure repeated: {name} at scale {mult}: no sixth member for any of {len(data):,} fives',
              code == 0 and r.get('rows_with_extension_count') == 0 and r.get('methods_agree') is True and r.get('rows') == len(data))


# ------------------------------------------------------------------ shell blocks, two executions
def source_table(*folder):
    """sources.json of a folder: {hash of a source as it was compiled: published file}, after checking the files."""
    table = load(*folder, 'sources.json')['sources']
    ok = all(sha(read(*folder, e['file'])) == e['sha256'] for e in table)
    return {e['sha256_as_compiled']: e['file'] for e in table}, ok


def shell_blocks():
    sources, sources_ok = source_table('shell-104t', 'engine')
    states = {}
    for line in read('shell-104t', 'blocks', 'second-execution.txt').decode().split('\n'):
        mm = re.match(r'(\S+) blocks=(\d+) compared=(\d+) same=(\d+) different=(\d+)', line)
        if mm:
            states[mm.group(1)] = tuple(int(x) for x in mm.groups()[1:])
    tot = collections.Counter()
    per_group = collections.defaultdict(collections.Counter)
    bad = collections.defaultdict(list)
    settled = []
    for layer in L104 + L58:
        grp = '104' if layer in L104 else '58'
        first = gzip.decompress(read('shell-104t', 'blocks', layer + '.first.txt.gz')).decode().rstrip('\n').split('\n')
        head = first[0]
        slo, shi, width = (int(x) for x in re.search(r'S=\[(\d+),(\d+)\) block=(\d+)', head).groups())
        named = re.findall(r' (?:src|sparse_src)=([0-9a-f]{64})', head)
        if not named or any(x not in sources for x in named):
            bad['engine source'].append(layer)
        blocks = {}
        for line in first[1:]:
            lo, rest = line.split(' ', 1)
            blocks[int(lo)] = rest.strip()
        los = sorted(blocks)
        floor = 20 * T if layer == 'QH-A' else slo          # QH-A: base sums below 20T are archive rows (METHOD.md)
        if not (los[0] == floor and all(b - a == width for a, b in zip(los, los[1:])) and los[-1] < shi <= los[-1] + width
                and len(los) == len(first) - 1):
            bad['tiling'].append(layer)
        second = collections.defaultdict(list)
        for line in read('shell-104t', 'blocks', layer + '.second.txt').decode().split('\n'):
            mm = re.match(r'^(\d+) (SAME|DIFFERENT|THIRD:) ', line)
            if mm:
                second[int(mm.group(1))].append(line)
        if set(second) != set(los):
            bad['a block without a second execution'].append(layer)
        same = 0
        for lo in los:
            a = blocks[lo]
            c = counters(a)
            hi = min(lo + width, shi)
            if not (list(c) == KEYS and int(c['S_done']) == hi - lo and c['6-sets'] == '0'):
                bad['first execution'].append((layer, lo))
            for k, v in c.items():
                per_group[layer[0] if layer[0] in 'AMN' else 'Q'][k] += int(v)
            lines = second.get(lo, [])
            if lines == [f'{lo} SAME {a}']:
                same += 1
            elif len(lines) == 2 and ' DIFFERENT ' in lines[0]:
                rb = re.search(r'prod\[(.*?)\] replay\[(.*?)\] fives (\w+) (\w+)', lines[0])
                tb = re.search(r'THIRD: third agrees with the REPLAY, the PRODUCTION block is wrong third\[(.*?)\] fives (\w+)', lines[1])
                if rb and tb and rb.group(1) == a and rb.group(2) == tb.group(1) != a and rb.group(3) == rb.group(4) == tb.group(2):
                    d = counters(rb.group(2))
                    settled.append((layer, lo, {k: (c[k], d[k]) for k in c if c[k] != d[k]}))
                else:
                    bad['second execution'].append((layer, lo))
            else:
                bad['second execution'].append((layer, lo))
        tot[grp] += len(los)
        if states.get(layer) != (len(los), len(los), same, len(los) - same):
            bad['state lines'].append(layer)
    n = tot['104'] + tot['58']
    check(f'shell: 21 layers, {n:,} blocks, contiguous blocks that end at each layer\'s last base sum',
          not bad['tiling'] and dict(tot) == EXPECT_BLOCKS, str(bad['tiling']) if bad['tiling'] else f'{tot["58"]:,} up to 58T, {tot["104"]:,} from 58T to 104T')
    check('shell: every first execution covered its whole block and found no six',
          not bad['first execution'], str(bad['first execution'][:3]) if bad['first execution'] else '')
    check('shell: every block has a second execution equal to the first in every counter, one block settled by a third',
          not bad['second execution'] and not bad['a block without a second execution'] and not bad['state lines'] and len(settled) == 1,
          f'settled: {settled}' if len(settled) == 1 else str(dict(bad)))
    check('shell: the engine source named in each layer\'s record is a file of shell-104t/engine (sources.json)',
          sources_ok and not bad['engine source'], str(bad['engine source']) if bad['engine source'] else f'{len(sources)} sources')
    main = results_json('main-104T.json')['engine_totals']
    cen = results_json('ninth-census-104T.json')['engine_totals']
    am = per_group['A'] + per_group['M']
    ok = all(am[k] == main[k] for k in am) and all(per_group['N'][k] == cen[k] for k in per_group['N'])
    check('shell: the block counters of the first execution add up to the totals of the collected lists',
          ok, f'main shell {am["4-sets"]:,} fours and {am["5-sets"]:,} five lines; census {per_group["N"]["4-sets"]:,} and {per_group["N"]["5-sets"]:,}')


# ------------------------------------------------------------------ band censuses of the premises, two executions
def band_blocks():
    spec = load('premises-26t', 'bands', 'blocks.json')
    summ = load('premises-26t', 'bands', 'summary.json')
    sources, sources_ok = source_table('premises-26t', 'bands', 'sources')
    by = {b['band']: b for b in summ['bands']}
    bad = collections.defaultdict(list)
    engines = set()
    binaries = {}
    variants = {}
    n = fives = 0
    for band in spec['bands']:
        tag = f'{band["low"]}-{band["high"]}'
        first = lzma.decompress(read('premises-26t', 'bands', 'first', tag + '.txt.xz'))
        cmpf = lzma.decompress(read('premises-26t', 'bands', 'second', tag + '.cmp.txt.xz'))
        if sha(first) != band['block_list_sha256'] or sha(first) != by[tag]['block_list_sha256'] or sha(cmpf) != by[tag]['comparison_sha256']:
            bad['table hashes'].append(tag)
        blocks = [x.split() for x in first.decode().split('\n') if x]
        second = {}
        for x in cmpf.decode().split('\n'):
            if x:
                p = x.split()
                second.setdefault(int(p[0]), []).append(p)
        totals = collections.Counter()
        prev = 20 * T
        for p in blocks:
            lo, hi = int(p[0]), int(p[1])
            if lo != prev or int(p[4]) != hi - lo:
                bad['tiling'].append((tag, lo))
            prev = hi
            for k, v in zip(KEYS, p[4:]):
                totals[k] += int(v)
            want = [str(lo), 'SAME', p[2]] + [f'{k}={v}' for k, v in zip(KEYS, p[4:])] + [p[3]]
            if second.get(lo) != [want]:
                bad['second execution'].append((tag, lo))
        if prev != band['sum_end_exclusive'] or prev != 4 * band['high'] - 5:
            bad['tiling'].append((tag, 'end'))
        builds = re.findall(r'^(\S+) source_sha256=(\w{64}) first_run_binary=(\w{64}) rebuilt_O3=(\w{64}) (\w+) replay_O2=(\w{64})',
                            read('premises-26t', 'bands', 'second', tag + '.builds.txt').decode(), re.M)
        for variant, src, ran, o3, word, o2 in builds:
            if not (sources.get(src) == f'{variant}-{src[:8]}.c' and ran == o3 != o2 and word == 'REPRODUCED'):
                bad['builds'].append((tag, variant))
            engines.add(src)
            binaries[ran] = f'{tag} {variant}'
        if {b[0] for b in builds} != {p[2] for p in blocks}:
            bad['builds'].append((tag, 'variants'))
        if any(totals[k] != band['totals'][k] for k in KEYS) or len(blocks) != band['blocks'] or set(second) != {int(p[0]) for p in blocks}:
            bad['totals'].append(tag)
        variants[band['high']] = dict(collections.Counter(p[2] for p in blocks))
        n += len(blocks)
        fives += totals['5-sets']
    check(f'bands: 13 censuses, {n:,} blocks, each tiling the base sums from 20T to 4 HIGH - 5',
          not bad['tiling'] and not bad['table hashes'] and n == 19400 == spec['blocks'], str(dict(bad)) if bad['tiling'] or bad['table hashes'] else '')
    check('bands: every block has a second execution with the same ten counters and the same output hash',
          not bad['second execution'] and summ['same'] == 19400 and summ['problems'] == 0,
          str(bad['second execution'][:3]) if bad['second execution'] else '')
    check('bands: the source of every engine is in bands/sources (sources.json); the program of the first execution was rebuilt from it',
          sources_ok and not bad['builds'] and len(engines) == 6, str(bad['builds'][:3]) if bad['builds'] else f'{len(engines)} sources')
    check('bands: the block counters add up to the recorded totals; 224,009 fives, no six',
          not bad['totals'] and fives == 224009 == spec['totals']['5-sets'] and spec['totals']['6-sets'] == 0)
    return spec, binaries, variants


# ------------------------------------------------------------------ the certificates of the premises
def hashes_in(obj, out=None):
    out = [] if out is None else out
    if isinstance(obj, dict):
        for v in obj.values():
            hashes_in(v, out)
    elif isinstance(obj, list):
        for v in obj:
            hashes_in(v, out)
    elif isinstance(obj, str) and re.fullmatch(r'[0-9a-f]{64}', obj):
        out.append(obj)
    return out


def certificates(L, spec, binaries, variants):
    folder = os.path.join(HERE, 'premises-26t', 'certificates')
    names = sorted(f for f in os.listdir(folder) if f.endswith('.json'))
    raw = {f: read('premises-26t', 'certificates', f) for f in names}
    cert = {f: json.loads(raw[f].decode('utf-8')) for f in names}
    h = {f: sha(raw[f]) for f in names}
    lean_sha = {f: sha(read('lean', f)) for f in os.listdir(os.path.join(HERE, 'lean')) if f.endswith('.lean')}
    bad = collections.defaultdict(list)

    def need(ok, kind, what):
        if not ok:
            bad[kind].append(what)

    def shown(*kinds):
        return str({k: bad[k][:3] for k in kinds if bad[k]})

    # the thirteen band certificates
    bands = spec['bands']
    regular = [f'regular-{b["high"]}.json' for b in bands]
    quotient = ['quotient20.json'] + [f'quotient-{x}.json' for x in (22400000000000, 23200000000000, 24000000000000, 25000000000000, 26000000000000)]
    slices = set()
    for b, f in zip(bands, regular):
        r = cert[f]
        part = [u for u in L['band-fives-26T.csv'] if b['low'] < u[3] <= b['high']]
        slices.add(sha(csv(part)))
        need(r['five_sha256'] == sha(csv(part)) and r['totals']['5-sets'] == len(part), 'band fives', f)
        need(r['fourth_low_exclusive'] == b['low'] and r['fourth_high_inclusive'] == b['high'] and r['start'] == 20 * T
             and r['end_exclusive'] == b['sum_end_exclusive'] and r['blocks'] == b['blocks'] and r['engines'] == variants[b['high']]
             and all(r['totals'][k] == b['totals'][k] for k in KEYS), 'band counts', f)
        need(r['positive_sextuples'] == [] and r['totals']['6-sets'] == 0 and r['unrestricted_fifth'] is True, 'six', f)
        need(r['gate']['lean_sha256'] == lean_sha['RegularFive.lean'] and r['regular_band_proof_sha256'] == lean_sha['RegularBand.lean']
             and (b['high'] < 25 * T or r['regular_spacing_proof_sha256'] == lean_sha['RegularBeyondTwentyFour.lean']), 'Lean files', f)
        gate = [v for k, v in r['gate'].items() if re.fullmatch(r'quotient\d+_sha256', k)]
        need(len(gate) == 1 and gate[0] in [h[q] for q in quotient], 'links', f)
        if f != regular[0]:
            need(r['previous_certificate_sha256'] == h[regular[regular.index(f) - 1]], 'links', f)
        for key in ('odd_execution', 'interval_execution'):
            if r.get(key):
                need(r[key]['binary_sha256'] in binaries, 'programs', f)
    need(cert[regular[-1]]['second_largest_strictly_greater_than'] == 26 * T, 'band counts', 'the bound of the last band certificate')
    check('certificates: the 13 band certificates name the fives of the published band list, band by band, and the counts of the block records',
          not bad['band fives'] and not bad['band counts'] and not bad['six'],
          shown('band fives', 'band counts', 'six') if bad['band fives'] or bad['band counts'] or bad['six'] else '224,009 fives, no six')

    # the censuses of all fours with fourth member up to 6.5T
    fours_sources = {e['sha256_in_certificates']: e['file'] for e in load('premises-26t', 'fours', 'sources.json')['sources']}
    census_fives = {}
    for f in ('four-native-5600000000000.json', 'four-native-5800000000000.json'):
        c = cert[f]
        got = [tuple(u) for b in c['buckets'] for u in b['larger_fives']]
        census_fives[f] = got
        need(c['positive_sextuples'] == [] and c['native_counts']['close_four']['fours'] == c['native_counts']['four_factors']['fours'] == c['fours']
             == sum(b['fours'] for b in c['buckets']) and len(got) == c['larger_fives'] and c['floor'] == 20 * T
             and all(is_five(u) and u[3] <= c['horizon'] and sum(u[:4]) >= c['floor'] for u in got), 'census', f)
        named = list(c['enumerator_gate']['sources'].values()) + list(c['enumerator_gate']['underlying_sources'].values())
        need(all(x in fours_sources for x in named), 'programs', f)
    prev = {'third-band-6000000000000.json': 'four-native-5600000000000.json', 'third-band-6250000000000.json': 'third-band-6000000000000.json',
            'third-band-6500000000000.json': 'third-band-6000000000000.json'}
    for f, before in prev.items():
        c = cert[f]
        got = [tuple(u) for u in c['larger_fives']]
        census_fives[f] = got
        need(c['positive_sextuples'] == [] and c['counts']['6-sets'] == 0 and c['counts']['5-sets'] == len(got) and c['floor'] == 20 * T
             and c['five_sha256'] == sha(csv(got)) and all(is_five(u) and c['low'] < u[3] <= c['high'] and sum(u[:4]) >= c['floor'] for u in got)
             and c['sum_end_exclusive'] <= 4 * c['high'] - 5, 'census', f)
        need(c['previous_sha256'] == h[before] and c['lean_sha256'] == lean_sha['ThirdBand.lean'], 'links', f)
    f56, f58, t60, t65 = ('four-native-5600000000000.json', 'four-native-5800000000000.json', 'third-band-6000000000000.json',
                          'third-band-6500000000000.json')
    c60, c65 = cert[t60], cert[t65]
    need(c60['completed_blocks'] == c60['total_blocks'] and c65['completed_blocks'] == c65['total_blocks']
         and c60['third_largest_strictly_greater_than'] == c60['high'] and c65['third_largest_strictly_greater_than'] == c65['high'] == SIX_AND_A_HALF
         and c60['overlap_sha256'] == h[f58]
         and set(census_fives[f58]) == set(census_fives[f56]) | {u for u in census_fives[t60] if u[3] <= cert[f58]['horizon']}
         and len(census_fives[f58]) - len(census_fives[f56]) == c60['overlap_fives'], 'census', 'the censuses up to 5.6T, 5.8T, 6T and 6.5T')
    old = census_fives[f56] + census_fives[t60] + census_fives[t65]
    n9, n16 = results_json('lists.json')['ninth'], results_json('lists.json')['sixteenth']
    src9 = {f: v for f, v in n9['census_sources'].items() if 'sha256' in v}
    need(len(old) == len(set(old)) == n9['old_census_fives_fourth_member_up_to_6500G'] == sum(v['rows'] for v in src9.values())
         and set(src9) == {f56, t60, t65} and all(v['sha256'] == h[f] and v['rows'] == len(census_fives[f]) for f, v in src9.items())
         and sum(1 for u in old if 9 * u[3] > 26 * T and u[4] <= NINTH_TOP) == n9['old_census_fives_with_fifth_member_inside']
         and sum(1 for u in old if 16 * u[3] > 26 * T and 16 * u[4] <= 104 * T) == n16['census_fives_with_fifth_member_inside'],
         'census', 'the census fives used by the shell search')
    check('certificates: the censuses of all fours with fourth member up to 6.5T list fives of their ranges and no six; the shell search used these fives',
          not bad['census'], shown('census') if bad['census'] else
          f'{len(old):,} fives; {n9["old_census_fives_with_fifth_member_inside"]} are in the ninth-scale list and {n16["census_fives_with_fifth_member_inside"]} in the sixteenth-scale list')

    # the lists of quotient fives, step by step
    tails = {'quotient-22400000000000.json': f56, 'quotient-23200000000000.json': f58, 'quotient-24000000000000.json': t60,
             'quotient-25000000000000.json': 'third-band-6250000000000.json', 'quotient-26000000000000.json': t65}
    rows_at = {}
    for i, f in enumerate(quotient):
        q = cert[f]
        need(q['ordinary_sum_floor'] == 20 * T and q['lean_source_sha256'] in lean_sha.values(), 'links', f)
        for k, scale in (('2', 4), ('3', 9)):
            c = q['cohorts'][k]
            added = c['additional']['rows'] if i == 0 else c['ordinary_rows'] + len(c['tail_fives'])
            need(c['scale'] == scale and c['total_rows'] == c['previous_rows'] + added and c['independent_closures'] == 2
                 and c['positive_sextuples'] == [], 'quotient lists', (f, k))
            if i:
                p = cert[quotient[i - 1]]
                need(c['previous_rows'] == p['cohorts'][k]['total_rows'] and len(set(c['closure_sha256'])) == 1, 'quotient lists', (f, k))
                need(all(is_five(tuple(u)) and scale * u[3] <= q['second_largest_cap'] and scale * sum(u[:4]) >= 20 * T for u in c['tail_fives']),
                     'quotient lists', (f, k, 'census fives'))
            rows_at[(q['second_largest_cap'], scale)] = c['total_rows']
        if i:
            need(q['prior_sha256'] == h[quotient[i - 1]] and q['prior_cap'] == cert[quotient[i - 1]]['second_largest_cap']
                 and q['tail_certificate_sha256'] == h[tails[f]], 'links', f)
    slab = cert['quotient-26000000000000.json']['cohorts']
    need((rows_at[(25 * T, 4)], rows_at[(25 * T, 9)]) == (2680299, 1622582) and (rows_at[(26 * T, 4)], rows_at[(26 * T, 9)]) == (2844505, 1722543)
         and (slab['2']['ordinary_rows'], len(slab['2']['tail_fives']), slab['3']['ordinary_rows'], len(slab['3']['tail_fives'])) == (163540, 666, 99961, 0),
         'quotient lists', 'the row counts named in the README')
    check('certificates: the lists of quotient fives grow from step to step by the rows each certificate names, each list closed twice, no six',
          not bad['quotient lists'], shown('quotient lists') if bad['quotient lists'] else
          f'{rows_at[(26 * T, 4)]:,} rows at scale 4 and {rows_at[(26 * T, 9)]:,} at scale 9 up to 26T')
    check('certificates: every certificate names its predecessor, its census and its Lean file by the hash of a file of this folder',
          not bad['links'] and not bad['Lean files'] and not bad['programs'],
          shown('links', 'Lean files', 'programs') if bad['links'] or bad['Lean files'] or bad['programs'] else '')

    # every hash the certificates hold: how many name something that is here
    known = set(h.values()) | set(lean_sha.values()) | slices | set(binaries) | set(fours_sources)
    known |= {sha(csv(v)) for v in census_fives.values()} | {sha(b'')}
    for base, dirs, files in os.walk(HERE):
        dirs[:] = [d for d in dirs if d not in ('__pycache__', 'build', 'release', 'work', '.git', 'fives')]
        for name in files:
            known.add(sha(open(os.path.join(base, name), 'rb').read()))
    named = [x for f in names for x in hashes_in(cert[f])]
    here = sum(1 for x in named if x in known)
    check('certificates: none of the 24 reports a six', len(names) == 24 and all(c['positive_sextuples'] == [] for c in cert.values() if 'positive_sextuples' in c),
          f'{here:,} of the {len(named):,} hashes they hold name files or lists of this folder; the others name files that are not published')


# ------------------------------------------------------------------ ordinary census from 12T to 20T
def ordinary():
    folder = os.path.join(HERE, 'premises-26t', 'ordinary')
    audits = sorted((f for f in os.listdir(folder) if f.endswith('.audit.json')), key=lambda f: int(f.split('-')[0]))
    engines = {tuple(r['four_smallest_sum']): r for r in load('premises-26t', 'ordinary', 'engines.json')['runs']}
    at, blocks, fives, bad = 12 * T, 0, 0, []
    for f in audits:
        a = load('premises-26t', 'ordinary', f)
        ver = load('premises-26t', 'ordinary', f.replace('.audit.json', '.verification.json'))
        e = engines.get((a['new_interval_lo'], a['new_interval_hi']), {})
        if not (a['passed'] and ver['passed'] and a['new_interval_lo'] == at and a['frontier'] == a['new_interval_hi'] == ver['frontier']
                and f == f'{a["new_interval_lo"]}-{a["new_interval_hi"]}.audit.json'
                and a['completed_blocks'] == a['attempted_blocks'] == e.get('blocks') and a['positive_sextuples'] == [] and ver['positive_sextuples'] == []
                and a['raw_counts_including_frontier_preflight']['six'] == 0
                and e.get('engine_sha256') == sha(read('premises-26t', 'ordinary', e.get('engine', 'engines.json')))):
            bad.append(f)
        at = a['new_interval_hi']
        blocks += a['completed_blocks']
        fives += a['unique_five_sets']
    check('ordinary census: four runs join without a gap from four-smallest sum 12T to 20T, no six, both checks of each run passed',
          len(audits) == 4 and not bad and at == 20 * T, str(bad) if bad else f'{blocks:,} blocks, {fives:,} fives')


# ------------------------------------------------------------------ near misses
def near():
    def wrong_pairs(s):
        return [(s[i], s[j]) for i in range(6) for j in range(i + 1, 6) if not is_square(s[i] + s[j])]
    cat = [tuple(int(x) for x in line.split(',')) for line in read('near-misses', 'catalogue-2987.csv').decode().split('\n') if line]
    check('near misses: the catalogue has 2,987 distinct sets of six, each with exactly 14 square pair sums',
          len(cat) == 2987 == len(set(cat)) and all(len(s) == 6 and 0 < s[0] and list(s) == sorted(set(s)) and len(wrong_pairs(s)) == 1 for s in cat))
    mine = []
    for line in read('near-misses', 'shell-104T.csv').decode().split('\n'):
        if line and not line.startswith('#'):
            p = line.split(',')
            mine.append((tuple(int(x) for x in p[:6]), (int(p[6]), int(p[7])), p[9]))
    raw = set()
    for f in ('main-104T.multi.txt', 'ninth-census-104T.multi.txt'):
        for mm in re.finditer(r'M: \[([0-9,]+)\] ext=\[([0-9,]+)\]', read('shell-104t', 'results', f).decode()):
            raw.add(tuple(sorted(int(x) for x in (mm.group(1) + ',' + mm.group(2)).split(','))))
    check('near misses: the 37 of the shell search are the fours with two fifth members of its outputs, each with 14 square sums',
          len(mine) == 37 and {s for s, _, _ in mine} == raw and all(wrong_pairs(s) == [pair] for s, pair, _ in mine),
          f'{sum(1 for _, _, k in mine if k == "new")} not in the catalogue')


# ------------------------------------------------------------------ the two large lists outside git
def release(folder, L):
    lj = results_json('lists.json')
    for name, key, mult in (('ninth-104T.csv', 'ninth', 9), ('sixteenth-104T.csv', 'sixteenth', 16)):
        path = os.path.join(folder, name + '.xz')
        if not os.path.exists(path):
            check(f'release: {name}.xz', False, 'not found in ' + folder)
            continue
        data = lzma.decompress(open(path, 'rb').read())
        r = rows(data)
        top = 104 * T // mult
        ok = (sha(data) == lj[key]['sha256'] and len(r) == lj[key]['rows'] and all(is_five(u) for u in r) and len(set(r)) == len(r)
              and all(mult * u[3] > 26 * T and mult * u[4] <= 104 * T for u in r))
        check(f'release: {name}: {len(r):,} fives, the list its record names, quotients with 26T < {mult} u3 and {mult} u4 <= 104T',
              ok, f'largest quotient {max(u[4] for u in r):,} of at most {top:,}')
        if key == 'ninth':
            inside = {u for u in L['ninth-census-104T.csv'] if u[4] <= NINTH_TOP}
            rest = [u for u in r if u not in inside]
            check('release: ninth-104T.csv is the list of the first scale-9 closure plus the 28,290 census fives of the second',
                  inside <= set(r) and len(rest) == lj[key]['rows_without_new_census'] and sha(csv(rest)) == lj[key]['sha256_without_new_census'],
                  f'{len(rest):,} + {len(inside):,} fives')


def main():
    args = sys.argv[1:]
    print('Verification of the evidence for "largest member > 104,000,000,000,000" (verify.py)')
    integrity()
    lean()
    L = lists()
    closures(L)
    shell_blocks()
    spec, binaries, variants = band_blocks()
    certificates(L, spec, binaries, variants)
    ordinary()
    near()
    if '--release' in args:
        release(args[args.index('--release') + 1], L)
    if '--closure' in args:
        run_closure(L)
    failed = [r['check'] for r in results if not r['passed']]
    print()
    print(f'{len(results) - len(failed)} of {len(results)} checks passed')
    print('RESULT: ALL CHECKS PASS' if not failed else 'RESULT: FAILED: ' + '; '.join(failed))
    if '--report' in args:
        report = {'tool': 'verify.py', 'tool_sha256': sha(read('verify.py')), 'sha256sums_sha256': sha(read('SHA256SUMS')),
                  'python': sys.version.split()[0], 'options': [a for a in args if a.startswith('--') and a != '--report'],
                  'passed': not failed, 'checks': results}
        with open(args[args.index('--report') + 1], 'w', newline='\n') as f:
            json.dump(report, f, indent=1)
            f.write('\n')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
