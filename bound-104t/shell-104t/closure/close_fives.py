#!/usr/bin/env python3
"""All-height closure of sets with square pairwise sums (standard library only).

For every row u_1,...,u_n of the input CSV and the multiplier m, the members are
M = [m*u_1, ..., m*u_n].  The tool decides whether a positive integer y exists,
y not in M, with y + x a perfect square for every x in M, and lists every such y.

Completeness at any height of y.  Take two members B < A.  If y + A = s^2 and
y + B = r^2 with 0 <= r < s, then (s - r)(s + r) = A - B, so (s - r, s + r) is a
factor pair u < v of A - B with u = v (mod 2), and y = ((v - u)/2)^2 - B
= ((u + v)/2)^2 - A.  A - B has finitely many factor pairs; trying all of them
tries every possible y, however large.

Two methods, written separately, must return the same answer for every row:

  method A  pair (smallest, second smallest member); the difference is factored
            into primes (small-prime trial division, deterministic Miller-Rabin,
            Pollard rho with fixed seeds), divisors are built from the prime
            factorisation; y = r^2 - B.
  method B  pair (second largest, largest member); with a third member W (the
            third largest) W + A = s0^2 and W + B = r0^2, hence
            A - B = (s0 - r0)(s0 + r0); the two cofactors are factored by trial
            division with sieved primes, the exponents are added and the divisors
            of A - B are built from the result; y = s^2 - A.

With --members 5 (default) method A reads only the two smallest members to build
its candidates and method B only the three largest.  By default the divisor sets
of both differences are also computed by the other method's routine and compared
(--no-cross-check switches this off).

Usage:
    python -I -B close_fives.py ROWS.csv -m {1,4,9,16} [--members N] [--receipt OUT.json]

Input: one row per line, N integers separated by commas, any order; empty lines
and lines starting with # are ignored; a .gz file (gzip magic) is decompressed.
Every row is validated first (N distinct positive integers, all pair sums of the
scaled members square); one bad row rejects the whole input.

Exit code: 0  both methods agree on every row (extensions, if any, are listed in
              the receipt: read "rows_with_extension");
           1  the methods disagree on at least one row;
           2  input rejected (bad row, bad arguments, unreadable file);
           3  internal error (positive control or a self-check failed).
"""
import argparse
import gzip
import hashlib
import json
import platform
import re
import sys
import time
from datetime import datetime, timezone
from math import gcd, isqrt

TOOL_VERSION = "1.0"
ALLOWED_MULTIPLIERS = (1, 4, 9, 16)

# A five with square pairwise sums, used as the built-in positive control: each
# member must be found by both methods as an extension of the other four.
CONTROL = (71624322450, 396338387634, 3102723666450, 14382134953650, 15365180938450)


class InputError(Exception):
    """The input file or the arguments are not acceptable."""


class InternalError(Exception):
    """A self-check failed; the result must not be trusted."""


def is_square(n):
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


# --------------------------------------------------------------------------
# Method A: prime factorisation by Miller-Rabin + Pollard rho
# --------------------------------------------------------------------------

_A_SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
            67, 71, 73, 79, 83, 89, 97)
_A_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
# The strong pseudoprime test to the 13 prime bases above is a primality proof
# below this bound (Sorenson and Webster, Math. Comp. 86 (2017)).
_A_BOUND = 3317044064679887385961981


def a_is_prime(n):
    if n < 2:
        return False
    for p in _A_BASES:
        if n % p == 0:
            return n == p
    if n >= _A_BOUND:
        raise InternalError("%d is too large for the deterministic Miller-Rabin test" % n)
    d, s = n - 1, 0
    while not d & 1:
        d >>= 1
        s += 1
    for a in _A_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def a_split(n):
    """A divisor d of the odd composite n with 1 < d < n."""
    root = isqrt(n)
    if root * root == n:
        return root
    for c in range(1, 100):                 # x -> x^2 + c, Brent's cycle search
        y, q, g, r = 2, 1, 1, 1
        x = ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(64, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += 64
            r <<= 1
        if g == n:                           # overshoot: redo the last batch one step at a time
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    f = 3                                    # guaranteed fallback
    while f * f <= n:
        if n % f == 0:
            return f
        f += 2
    raise InternalError("no factor found for the composite %d" % n)


def a_factor(n):
    """{prime: exponent} for n >= 1."""
    if n < 1:
        raise InternalError("a_factor needs a positive integer")
    fac = {}
    rest = n
    for p in _A_SMALL:
        while rest % p == 0:
            rest //= p
            fac[p] = fac.get(p, 0) + 1
    stack = [rest] if rest > 1 else []
    while stack:
        t = stack.pop()
        if a_is_prime(t):
            fac[t] = fac.get(t, 0) + 1
            continue
        d = a_split(t)
        if not 1 < d < t or t % d:
            raise InternalError("bad split of %d" % t)
        stack.append(d)
        stack.append(t // d)
    check = 1
    for p, e in fac.items():
        check *= p ** e
    if check != n:
        raise InternalError("factorisation of %d does not multiply back" % n)
    return fac


def a_divisors(n):
    divs = [1]
    for p, e in a_factor(n).items():
        layer = divs
        power = 1
        grown = list(divs)
        for _ in range(e):
            power *= p
            grown.extend(d * power for d in layer)
        divs = grown
    return divs


def method_a(members):
    """members: ascending list.  Returns (extensions, member hits, counters, divisors)."""
    low, high = members[0], members[1]
    diff = high - low
    divs = a_divisors(diff)
    order = members[2:] + [low, high]
    inside = set(members)
    found, coincide = [], []
    pairs = cands = positive = 0
    for u in divs:
        v = diff // u
        if u >= v:
            continue
        pairs += 1
        if (u ^ v) & 1:
            continue
        cands += 1
        r = (v - u) >> 1
        y = r * r - low
        if y <= 0:
            continue
        positive += 1
        for x in order:
            t = isqrt(y + x)
            if t * t != y + x:
                break
        else:
            (coincide if y in inside else found).append(y)
    return sorted(found), sorted(coincide), (pairs, cands, positive), divs


# --------------------------------------------------------------------------
# Method B: shared square link + trial division with sieved primes
# --------------------------------------------------------------------------

_B_SIEVE_CAP = 200_000_000
_b_primes = []
_b_limit = 1


def b_primes(limit):
    """All primes <= some bound >= limit, ascending."""
    global _b_primes, _b_limit
    if limit > _b_limit:
        if limit > _B_SIEVE_CAP:
            raise InternalError("trial division up to %d is beyond the sieve cap" % limit)
        top = max(limit, 2 * _b_limit, 1 << 16)
        flags = bytearray(b"\x01") * (top + 1)
        flags[0] = flags[1] = 0
        for i in range(2, isqrt(top) + 1):
            if flags[i]:
                flags[i * i::i] = bytes(len(range(i * i, top + 1, i)))
        _b_primes = [i for i in range(top + 1) if flags[i]]
        _b_limit = top
    return _b_primes


def b_factor(n):
    """[(prime, exponent)] for n >= 1, by trial division."""
    if n < 1:
        raise InternalError("b_factor needs a positive integer")
    rest = n
    parts = []
    for p in b_primes(isqrt(n)):
        if p * p > rest:
            break
        if rest % p == 0:
            e = 0
            while rest % p == 0:
                rest //= p
                e += 1
            parts.append((p, e))
    if rest > 1:                             # no prime factor <= sqrt(rest): rest is prime
        parts.append((rest, 1))
    check = 1
    for p, e in parts:
        check *= p ** e
    if check != n:
        raise InternalError("trial division of %d does not multiply back" % n)
    return parts


def b_linked_divisors(witness, low, high):
    """Divisors of high - low, split through the squares witness + low, witness + high."""
    s0, r0 = isqrt(witness + high), isqrt(witness + low)
    if s0 * s0 != witness + high or r0 * r0 != witness + low:
        raise InternalError("witness sums are not squares")
    left, right = s0 - r0, s0 + r0
    if left * right != high - low or left < 1:
        raise InternalError("square link does not reproduce the difference")
    exponents = {}
    for p, e in b_factor(left) + b_factor(right):
        exponents[p] = exponents.get(p, 0) + e
    divs = [1]
    for p in sorted(exponents):
        divs = [d * p ** k for d in divs for k in range(exponents[p] + 1)]
    return divs


def method_b(members):
    """members: ascending list.  Returns (extensions, member hits, counters, divisors)."""
    n = len(members)
    witness, low, high = members[n - 3], members[n - 2], members[n - 1]
    diff = high - low
    divs = b_linked_divisors(witness, low, high)
    found, coincide = set(), set()
    pairs = cands = positive = 0
    for u in divs:
        v, rem = divmod(diff, u)
        if rem:
            raise InternalError("%d does not divide %d" % (u, diff))
        if u >= v:
            continue
        pairs += 1
        if (v - u) % 2:
            continue
        cands += 1
        s = (u + v) // 2
        y = s * s - high
        if y <= 0:
            continue
        positive += 1
        for x in members:
            if not is_square(y + x):
                break
        else:
            (coincide if y in members else found).add(y)
    return sorted(found), sorted(coincide), (pairs, cands, positive), divs


# --------------------------------------------------------------------------
# Input
# --------------------------------------------------------------------------

_TOKEN = re.compile(r"[0-9]{1,40}\Z")


def read_rows(path, members, multiplier):
    """Returns (raw bytes, data bytes, was_gzip, rows) with rows = [(line, given, scaled)]."""
    try:
        with open(path, "rb") as handle:
            raw = handle.read()
    except OSError as exc:
        raise InputError("cannot read %s: %s" % (path, exc))
    was_gzip = raw[:2] == b"\x1f\x8b"
    try:
        data = gzip.decompress(raw) if was_gzip else raw
    except (OSError, EOFError) as exc:
        raise InputError("cannot decompress %s: %s" % (path, exc))
    if data[:2] in (b"\xff\xfe", b"\xfe\xff"):
        text = data.decode("utf-16")
    else:
        try:
            text = data.decode("utf-8-sig")
        except UnicodeDecodeError as exc:
            raise InputError("%s is not text: %s" % (path, exc))
    rows, errors = [], []
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        tokens = [t.strip() for t in line.split(",")]
        if not all(_TOKEN.match(t) for t in tokens):
            errors.append("line %d: not a row of non-negative decimal integers separated by commas: %r"
                          % (number, line[:120]))
        elif len(tokens) != members:
            errors.append("line %d: %d members, expected %d" % (number, len(tokens), members))
        else:
            given = [int(t) for t in tokens]
            scaled = sorted(multiplier * u for u in given)
            if scaled[0] <= 0:
                errors.append("line %d: member %d is not positive" % (number, scaled[0] // multiplier))
            elif len(set(scaled)) != members:
                errors.append("line %d: members are not distinct" % number)
            else:
                bad = [(scaled[i], scaled[j]) for i in range(members) for j in range(i + 1, members)
                       if not is_square(scaled[i] + scaled[j])]
                if bad:
                    errors.append("line %d: %d of %d pair sums are not perfect squares, first: "
                                  "%d + %d = %d (members after the multiplier %d)"
                                  % (number, len(bad), members * (members - 1) // 2,
                                     bad[0][0], bad[0][1], bad[0][0] + bad[0][1], multiplier))
                else:
                    rows.append((number, given, scaled))
        if len(errors) >= 20:
            break
    if errors:
        raise InputError("\n".join(errors))
    if not rows:
        raise InputError("no data rows in %s" % path)
    return raw, data, was_gzip, rows


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------

def close_row(scaled, cross_check):
    """Run both methods on one ascending member list."""
    ext_a, hit_a, count_a, divs_a = method_a(scaled)
    ext_b, hit_b, count_b, divs_b = method_b(scaled)
    if cross_check:
        n = len(scaled)
        if sorted(divs_a) != sorted(b_linked_divisors(scaled[2], scaled[0], scaled[1])):
            raise InternalError("divisor lists differ for the difference of method A, members %r" % (scaled,))
        if sorted(divs_b) != sorted(a_divisors(scaled[n - 1] - scaled[n - 2])):
            raise InternalError("divisor lists differ for the difference of method B, members %r" % (scaled,))
    return ext_a, hit_a, count_a, ext_b, hit_b, count_b


def positive_control(multiplier):
    """Each member of the scaled control five must be found from the other four."""
    cases = 0
    for i, dropped in enumerate(CONTROL):
        rest = sorted(multiplier * x for x in CONTROL[:i] + CONTROL[i + 1:])
        if not all(is_square(a + b) for k, a in enumerate(rest) for b in rest[k + 1:]):
            raise InternalError("the control five is not valid")
        ext_a, _, _, ext_b, _, _ = close_row(rest, True)
        if ext_a != ext_b or multiplier * dropped not in ext_a:
            raise InternalError("positive control failed: member %d not recovered" % (multiplier * dropped))
        cases += 1
    return cases


def run(args):
    started = time.perf_counter()
    started_utc = datetime.now(timezone.utc).isoformat(timespec="seconds")
    raw, data, was_gzip, rows = read_rows(args.csv, args.members, args.multiplier)
    controls = positive_control(args.multiplier)

    total_a = [0, 0, 0]
    total_b = [0, 0, 0]
    with_extension, disagreements, member_hits = [], [], []
    rows_ext_a = rows_ext_b = n_ext_a = n_ext_b = 0
    largest = 0
    for index, (line, given, scaled) in enumerate(rows, 1):
        ext_a, hit_a, count_a, ext_b, hit_b, count_b = close_row(scaled, not args.no_cross_check)
        for k in range(3):
            total_a[k] += count_a[k]
            total_b[k] += count_b[k]
        largest = max(largest, scaled[-1])
        rows_ext_a += bool(ext_a)
        rows_ext_b += bool(ext_b)
        n_ext_a += len(ext_a)
        n_ext_b += len(ext_b)
        if ext_a != ext_b or hit_a != hit_b:
            disagreements.append({"line": line, "row": given, "members": scaled,
                                  "method_a": ext_a, "method_b": ext_b,
                                  "member_hits_a": hit_a, "member_hits_b": hit_b})
        elif ext_a:
            with_extension.append({"line": line, "row": given, "members": scaled, "extensions": ext_a})
        if hit_a and hit_a == hit_b:
            member_hits.append({"line": line, "members_with_square_double": hit_a})
        if args.progress and index % args.progress == 0:
            print("%d/%d rows, %.1f s" % (index, len(rows), time.perf_counter() - started),
                  file=sys.stderr, flush=True)

    agree = not disagreements
    with open(__file__, "rb") as handle:
        tool_hash = hashlib.sha256(handle.read()).hexdigest()

    def block(pair, how, totals, rows_ext, n_ext):
        return {"pair": pair, "factoring": how, "factor_pairs_examined": totals[0],
                "candidates_examined": totals[1], "positive_candidates_tested": totals[2],
                "rows_with_extension": rows_ext, "extensions": n_ext}

    receipt = {
        "tool": "close_fives.py",
        "tool_version": TOOL_VERSION,
        "tool_sha256": tool_hash,
        "python": platform.python_version(),
        "status": "ok" if agree else "disagreement",
        "statement": ("for every input row, the listed extensions are all positive integers y, not a member, "
                      "with y + x a perfect square for every member x = multiplier * entry; "
                      "rows not listed have none, at any height of y"),
        "input": args.csv,
        "input_sha256": hashlib.sha256(raw).hexdigest(),
        "input_bytes": len(raw),
        "input_gzip": was_gzip,
        "data_sha256": hashlib.sha256(data).hexdigest(),
        "multiplier": args.multiplier,
        "members_per_row": args.members,
        "rows": len(rows),
        "distinct_rows": len({tuple(scaled) for _, _, scaled in rows}),
        "largest_member": largest,
        "candidates_examined": {"method_a": total_a[1], "method_b": total_b[1]},
        "method_a": block("two smallest members", "Miller-Rabin and Pollard rho, divisors from the "
                          "prime factorisation", total_a, rows_ext_a, n_ext_a),
        "method_b": block("two largest members", "square link through the third largest member, "
                          "trial division of the two cofactors", total_b, rows_ext_b, n_ext_b),
        "methods_agree": agree,
        "disagreements": disagreements,
        "rows_with_extension_count": len(with_extension),
        "rows_with_extension": with_extension,
        "member_hits_excluded": member_hits,
        "divisor_cross_check": not args.no_cross_check,
        "positive_control_cases": controls,
        "started_utc": started_utc,
        "elapsed_seconds": round(time.perf_counter() - started, 3),
        "exit_code": 0 if agree else 1,
    }
    return receipt


def write_receipt(path, receipt):
    text = json.dumps(receipt, indent=1) + "\n"
    if path:
        with open(path, "w", encoding="ascii", newline="\n") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


def main(argv=None):
    parser = argparse.ArgumentParser(description="All-height closure of sets with square pairwise sums.")
    parser.add_argument("csv", help="CSV file of integer rows (optionally gzip)")
    parser.add_argument("-m", "--multiplier", type=int, required=True, choices=ALLOWED_MULTIPLIERS,
                        help="every entry is multiplied by this number")
    parser.add_argument("--members", type=int, default=5, help="entries per row (default 5, at least 3)")
    parser.add_argument("--receipt", help="write the JSON receipt here (default: print it)")
    parser.add_argument("--no-cross-check", action="store_true",
                        help="skip the comparison of the divisor sets by the other method's routine")
    parser.add_argument("--progress", type=int, default=0, metavar="N", help="report every N rows on stderr")
    args = parser.parse_args(argv)
    if args.members < 3:
        parser.error("--members must be at least 3")
    try:
        receipt = run(args)
    except InputError as exc:
        print("close_fives: INPUT REJECTED\n%s" % exc, file=sys.stderr)
        code, status, message = 2, "rejected", str(exc)
    except InternalError as exc:
        print("close_fives: INTERNAL ERROR, no result\n%s" % exc, file=sys.stderr)
        code, status, message = 3, "internal_error", str(exc)
    else:
        write_receipt(args.receipt, receipt)
        if args.receipt:
            print(json.dumps({k: receipt[k] for k in (
                "status", "rows", "multiplier", "members_per_row", "candidates_examined", "methods_agree",
                "rows_with_extension_count", "elapsed_seconds", "exit_code")}))
        return receipt["exit_code"]
    if args.receipt:                         # never leave an older receipt in place after a failure
        write_receipt(args.receipt, {"tool": "close_fives.py", "tool_version": TOOL_VERSION,
                                     "status": status, "input": args.csv, "multiplier": args.multiplier,
                                     "members_per_row": args.members, "methods_agree": None,
                                     "error": message, "exit_code": code})
    return code


if __name__ == "__main__":
    sys.exit(main())
