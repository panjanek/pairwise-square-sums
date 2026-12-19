# The shell search: method and completeness argument

T = 10^12. A *five* is a set u0 < u1 < u2 < u3 < u4 of positive integers whose ten pairwise sums
are squares; a *six* likewise with fifteen sums.

## 1. What is being proved

The premises ([`../premises-26t/`](../premises-26t/README.md)) give: the second-largest member of
any six exceeds E0 = 26T. To prove that the largest member exceeds F it is therefore enough to
exclude sixes whose two largest members both lie in (E0, F]. The theorem `largest_gt` of
`ShellLargest.lean` ([`../lean/`](../lean/README.md); for F ≤ 104T) reduces this to five finite
statements, by the cases of the Lean trichotomy "five members divisible by 9, or by 4, or
homogeneous":

| Lean hypothesis | Fives to list (then test each for a sixth member at any height) | Source |
|---|---|---|
| `RegularFive.ShellClear 26T F` | all five members 2 mod 32 or all 18 mod 32, none divisible by 3, 26T < u3, u4 ≤ F | main shell search |
| `QuarterShellClear 26T F` | same class pattern for the quotients u of members 4u, 26T < 4u3, 4u4 ≤ F | quarter shell, homogeneous mode; above 58T the band censuses of the premises |
| `QuarterExceptionClear 26T F` | four quotients in one class 2 or 18 mod 32, one quotient 14 mod 16, 26T < 4u3, 4u4 ≤ F | quarter shell, exception mode |
| `ScaledClear 26T F 4` | quotients u of members 16u, 26T < 16u3, 16u4 ≤ F | archive and the census of fours with fourth member up to 6.5T |
| `ScaledClear 26T F 3` | quotients u of members 9u, 26T < 9u3, 9u4 ≤ F | archive, the census up to 6.5T and the census of this search above it |

The *archive* is the list of all fives whose four smallest members sum to less than 20T, the
output of the ordinary census. The exception pattern exists because five integers that are 2
mod 4 with square pair sums need not share a class modulo 32 (Lean: `two_classes`,
`inhomogeneous_five`).

## 2. The scan of a shell by base sums

Fix E < F and a layer bound G (E ≤ G < F). Target: every five of the class pattern with
E < u3 and G < u4 ≤ F.

**Base four.** Take two of the three smaller members, w1 < w2, and the two largest:
d = w1 < c = w2 < b = u3 < a = u4, S = a + b + c + d. Then E + G < S < 4F and S has three
complementary representations as a sum of two squares:

* the *anchor* (c + d, a + b): its larger square a + b exceeds E + G;
* two *cross pairs* (b + d, a + c) and {a + d, b + c}: each smaller square exceeds b > E.

**Sieve.** For each S of the admissible residue class the engine records only pairs p ≤ q,
p² + q² = S, that can serve as an anchor (q² > E + G) or as a cross pair (p² > E). The
anchors are a thin ring, the cross pairs a small triangle; this is what makes the scan cheap.

**Triples.** With the representations of S ordered by increasing p, the anchor comes first
(c + d < b + d < min(a + d, b + c)). For x < y < z the engine reconstructs
a = (Qx + Qy + X3 − S)/2 and so on (X3 = Qz or Pz), keeps the fours with E < b, G < a ≤ F and
the right classes, and extends each four to every fifth member up to F: below, between or
above the base. The fifth is found from the factorisations of a difference of two members.

**Completeness.** Let u be a five of the pattern in the layer and {w1, w2} any admissible
choice. All three representations pass the sieve conditions, the anchor is not cut by the
`Q[x] <= E+G` break (earlier representations have larger Q), y is not skipped (P[y] = b + d > E),
z is not cut (P[z] < P[x] + P[y] because b + c < b + c + 2d), the reconstruction returns the base
and the extension returns the missing member. So the five is printed once for every admissible
base, with the base sum S. `engine/collect.py` uses this redundancy as a hole detector: every
five must have been printed from every base the engine is obliged to process.

**Mod-3 rule** (homogeneous mode). No member is a multiple of 3, and two members that are
1 mod 3 would sum to 2 mod 3, not a square. So at most one member is 1 mod 3; two of the three
smaller members are 2 mod 3, and for that base c + d = 1 mod 3, so the anchor root p is not a
multiple of 3. Anchors with 3 | p are skipped: a quarter fewer fours, one obliged base (or
three) per five. Lean: `base_mod_three`.

**Exception mode.** The base must hold the exceptional member (possible for every such five).
Regular + regular = 4 mod 32 (root 2 mod 4), regular + exceptional = 0 mod 16 (root 0 mod 4):
S = 4 mod 16 and every representation has one root of each kind. The fifth member is regular
and is found from a difference of two regular base members. No mod-3 rule.

**Layers.** Shell (E, F] = union of layers (E; G_k, G_{k+1}]. The engine rejects fours with
a ≤ G before the extension, so a layer does not repeat the fours of the layers below it. It does
repeat the sieve: the pairs recorded for a sum S do not depend on G, and the sieve is most of
the work. So a layer costs nearly as much as the whole shell above its lowest base sum, and a
ceiling is best raised in one thick layer.

**Quarter shells and the archive.** The quarter hypotheses carry no floor on the four-smallest
sum, so they are discharged in two parts. A quotient five whose four smallest members sum to
less than 20T is a row of the archive (73,719 rows for F = 104T). A five with that sum at 20T
or more has every base sum above 20T (base sum minus four-smallest sum = u4 minus the omitted
small member > 0), so the quarter layers run base sums from 20T upward only. The two sources
overlap: the layers also report every archive five that has an obliged base sum above 20T,
which gives a cross-check in both directions (45,668 of 45,668 such rows were found).

**Quarter shell, homogeneous pattern, above 58T.** A quotient five has u4 ≤ 26T (Lean:
`quarter_fourth`). With four-smallest sum at least 20T, its four smallest members are a
homogeneous four with largest member below 26T: a four of the thirteen band censuses of the
premises, which recorded every larger fifth member and were executed twice. The fives are read
from those censuses; no engine run. Up to 58T, where the quarter layers ran as well, the two
lists are the same 4,670 fives. The exception pattern has no such source and keeps its layers
up to 104T.

**Sixteenth scale.** A quotient five has u4 ≤ 6.5T (Lean: `sixteenth_fourth`; up to 80T even
its four-smallest sum is below 20T, `sixteenth_sum`). The list is the archive rows plus the
fives of the census of fours with fourth member up to 6.5T (premises) whose fifth member is at
most 6.5T: 3 fives. No engine run.

**Ninth scale.** A quotient five has u4 ≤ 11,555,555,555,555, the integer part of 104T/9
(Lean: `ninth_fourth_wide`). Its sources are three: archive rows (four-smallest sum below
20T); the census up to 6.5T (sum at least 20T, u3 ≤ 6.5T; 179 of its 1,074 fives have their
fifth member inside); and, for u3 above 6.5T, that census continued by this search: every four
with fourth member in (6.5T, 11,555,555,555,555] and sum in [20T, 46,222,222,222,215), of any
class, with every larger fifth member (layer `N58-104`, engine `engine/census.c`). This is the
one part of the search that is a census by the fourth member and not a shell. It can be
cross-checked in both directions: its homogeneous fives must be exactly the fives of the band
censuses in that region (25,489), and its fives of the two quarter patterns exactly those of
the quarter list (17,350).

**Engine limit.** The base sums of the main shell reach 416T, above 2^48 = 281.5T, the limit
of `engine/shell.c`. `engine/shell49.c` is `shell.c` with the limit raised to 2^49 and nothing
else changed (`shellx49.c` likewise). A read-through tried to find an operation that overflows
or loses precision below 416T and found none: roots stay below 2^25, members and their
differences below 2^47, candidate roots below 2^44 against the 2^53 of a double, and the
rounding error of the square-root test is 0.002 against the 0.5 it may reach. Two guards come
into reach and both stop the program instead of giving a wrong answer: the 8-bit divisor-count
table (first overflow at base sums of 4.763·10^14, a ceiling of 119T) and the divisor capacity
of 16,384.

**Controls built into the search.** (1) Every five must be printed from every obliged base
(`engine/collect.py`): three bases for most fives, in different blocks. (2) Every square
multiple of a known five that lands in the shell must be present (`results/*.scaled-control.json`).
(3) The archive cross-check above for the quarter shells, and the two cross-checks of the
ninth-scale census (`results/ninth-control.json`).

## 3. Why it is cheaper for the largest member

A band census for a 1T band of the fourth member handles every homogeneous four whose fourth
member lies in the band, with the fifth member unrestricted; it bounds the second-largest
*and* the largest member. The shell needs only fours with *two* members in (E, F], about fifty
times fewer for a 1T shell, and the sieve touches only the anchor ring and the cross triangle.
The price: it bounds only the largest member, and the number of fours grows roughly with the
square of the shell width, so the advantage shrinks as F − E grows. Bands (to raise the
second-largest member) and shells (to raise the largest) are complementary.

## 4. Programs

* `engine/shell.c`: homogeneous shell engine: `-DS4_BAND_LO=E -DS4_BAND_HI=F [-DS4_TOP_LO=G]
  [-DS4_SHELL_MOD3=0]`. It was written from the band engine of the premises
  (`../premises-26t/bands/sources/`).
* `engine/shellx.c`: the same plus the exception mode: `-DS4_SHELL_EXC -DS4_SHELL_MOD3=0`.
* `engine/shell49.c`, `engine/shellx49.c`: the two sources with the base-sum limit raised from
  2^48 to 2^49.
* `engine/census.c`, `engine/census-sparse.c`: the engine of the census by the fourth member and
  its second version, which walks the representations in another order.
* `engine/build_shell.sh`, `engine/build_census.sh`: the builds.
* `engine/collect.py`, `engine/collect_ninth.py`: collection of the block outputs into a list,
  with the per-five checks and the every-base hole detector.
* `closure/close_fives.py`: any-height test for a sixth member (two independent methods).
