# The closure tool

`close_fives.py` tests every five of a list for a sixth member. Python with its standard library
only. Each receipt repeats the SHA-256 of the tool as `tool_sha256`.

## What a receipt with exit code 0 establishes

For every row `u_1,...,u_n` of the input file and the multiplier m (1, 4, 9 or 16), with
members `M = {m*u_i}`:

> the receipt lists **every** integer y > 0, y not in M, with y + x a perfect square for
> all x in M. A row that is not listed under `rows_with_extension` has no such y. The size
> of y is not restricted.

Reason. Take two members B < A. If y + A = s² and y + B = r², then (s − r)(s + r) = A − B,
so (s − r, s + r) is a factor pair u < v of A − B with u ≡ v (mod 2), and
y = ((v − u)/2)² − B = ((u + v)/2)² − A. A − B has finitely many factor pairs and the tool
tries all of them.

Exit code 0 means "both methods agree on every row", **not** "no extension". Read
`rows_with_extension_count` (and `rows_with_extension`). With five members per row a
non-empty list would be a six.

What it does not establish: that the input list is complete or satisfies the range
conditions of the search (that is the engine's job). Nothing here is a Lean proof; the
receipt is the finite computation behind a hypothesis.

## The two methods

| | Pair used | How the difference is factored |
|---|---|---|
| A | the two smallest members | primes up to 97 by division, then deterministic Miller-Rabin and Pollard rho; divisors from the prime factorisation |
| B | the two largest members | with W the third largest member, W + A = s0² and W + B = r0², so A − B = (s0 − r0)(s0 + r0); each cofactor by trial division with sieved primes |

With five members, A reads only the two smallest members to build its candidates and B only
the three largest. The two candidate loops, the divisor builders and the factoring routines
are separate code. Both test each positive candidate against all members with `math.isqrt`.

Checks built into every run:

* every row is validated before anything else: the right number of entries, decimal digits
  only, positive, distinct, all pair sums of the scaled members square. One bad row rejects
  the whole file (exit code 2);
* positive control: the five (71624322450, 396338387634, 3102723666450, 14382134953650,
  15365180938450) times m; each member must be found by both methods from the other four;
* divisor cross-check: the divisor list of A's difference is recomputed with B's routine and
  the divisor list of B's difference with A's routine; the sorted lists must be equal for
  every row (a difference is exit code 3);
* a candidate y that equals a member (it passes every test exactly when 2·member is a
  square) is excluded as the statement requires. Both methods must report the same such
  members; they are listed in `member_hits_excluded`.

Exit codes: 0 methods agree; 1 methods disagree on some row; 2 input rejected; 3 internal
check failed.

## How to run

    python3 -I -B close_fives.py FIVES.csv -m 1 --receipt RECEIPT.json
    python3 -I -B close_fives.py QUOTIENTS.csv -m 16 --receipt RECEIPT.json --progress 5000

Input: one row per line, integers separated by commas, any order; empty lines and lines
starting with `#` are skipped; a gzip file is decompressed. `--members N` (default 5) sets the
row length. Without `--receipt` the receipt is printed.

The receipts of the five lists of the bound are in `../results/`. `python3 -B verify.py
--closure` in the top folder runs the tool again on the lists of `../../fives/`.
