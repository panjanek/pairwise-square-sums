# A115040: a(6) > 10^14

**Result.** If six distinct positive integers have all fifteen pairwise sums square, the largest
of them is greater than **104,000,000,000,000**. In the notation of OEIS
[A115040](https://oeis.org/A115040) this is a(6) > 1.04·10^14, hence **a(6) > 10^14**. The
previous bound of this repository was a(6) > 3·10^12 ([`../exhaustive`](../exhaustive)). No such
set of six was found, and it is still unknown whether one exists.

This work was performed by the AI coding agents Claude (Anthropic) and Codex (OpenAI) under my
supervision ([section 7](#7-who-did-what)).

T = 10^12. A *five* (a *six*) is a set of five (six) distinct positive integers whose pairwise
sums are all squares. Its members are written in increasing order, a five as
u0 < u1 < u2 < u3 < u4.

**What kind of result this is.** A proof checked by the Lean proof assistant shows that thirteen
finite statements imply the bound. Twelve of them say that no five of a certain finite family
can be extended to a six; the first says that the four smallest members of a six sum to at
least 20T. The statements are established by computer searches: one program lists every five of
a family, and a second one tries every possible sixth member of each five, of any size, by exact
factorization. The searches are computations, not proofs. This folder holds their programs, the
lists of fives they produced, and the records of two executions of every block of the two large
searches. The result has not been refereed.

## 1. How the bound follows

Write a six as a < b < c < d < e < f.

| Step | Statement about every six | How | Evidence |
|---|---|---|---|
| 1 | a + b + c + d ≥ 12T | Census of all fours by their sum, with every fifth and sixth member | [`../exhaustive`](../exhaustive) |
| 2 | a + b + c + d ≥ 20T | The same census continued | [`premises-26t/`](premises-26t/README.md) |
| 3 | e > 26T | Thirteen censuses of fives by their fourth member, checks of the fives divided by 4 and 9, Lean | [`premises-26t/`](premises-26t/README.md) |
| 4 | f > 104T | The shell search, Lean | [`shell-104t/`](shell-104t/README.md), [`lean/`](lean/README.md) |

Steps 1 to 3 are the *premises*. Step 4 is new. Given e > 26T, a six with f ≤ 104T has its two
largest members in the *shell* (26T, 104T]. Lean proves that such a six contains a five with e
and f as its two largest members which, as it stands or after all its members are divided by 4,
9 or 16, belongs to one of five families (rows 9 to 13 of the table below). So it is enough to
list every five of these families and to show that none has a sixth member. A five with two
members in the shell is searched from those two members and two smaller ones, which needs far
fewer fours than a census by the fourth member:
[`shell-104t/METHOD.md`](shell-104t/METHOD.md) describes the search and why it misses nothing.

### The theorem

`largest_gt_104T` in [`lean/ShellLargest.lean`](lean/ShellLargest.lean) concludes 104T < f from
thirteen hypotheses. Below, "closed at scale m" means: there is no positive integer y, different
from every m·u_i, such that y + m·u_i is a square for all five i. *Homogeneous* means: all five
members in one class 2 or 18 modulo 32 and none divisible by 3.

| # | Hypothesis | The fives u it speaks of | Scale | Established by |
|---:|---|---|---:|---|
| 1 | `ordinaryAll` | (about sixes) a + b + c + d ≥ 20T | | ordinary census, steps 1 and 2 |
| 2 | `quarter` | 4·u3 ≤ 25T and 4·(u0+u1+u2+u3) ≥ 20T | 4 | premises: lists of quotient fives |
| 3 | `ninth` | 9·u3 ≤ 25T and 9·(u0+u1+u2+u3) ≥ 20T | 9 | premises |
| 4 | `a` | 25T < 4·u3 ≤ 26T, u0+u1+u2+u3 between 5T and 20T | 4 | premises |
| 5 | `b` | 25T < 4·u3 ≤ 26T, u0+u1+u2+u3 ≥ 20T | 4 | premises: census of all fours with fourth member up to 6.5T |
| 6 | `c` | 25T < 9·u3 ≤ 26T, 9·(u0+u1+u2+u3) ≥ 20T, u0+u1+u2+u3 < 20T | 9 | premises |
| 7 | `prior` | homogeneous, u3 ≤ 25T, u0+u1+u2+u3 ≥ 20T | 1 | premises: twelve band censuses |
| 8 | `band` | homogeneous, 25T < u3 ≤ 26T, u0+u1+u2+u3 ≥ 20T | 1 | premises: the thirteenth band census |
| 9 | `shell` | homogeneous, 26T < u3, u4 ≤ 104T | 1 | main shell search: 186,689 fives |
| 10 | `quarterShell` | homogeneous, 26T < 4·u3, 4·u4 ≤ 104T | 4 | quarter shell: 82,424 fives |
| 11 | `quarterException` | four members in one class 2 or 18 modulo 32, the fifth 14 modulo 16, none divisible by 3, 26T < 4·u3, 4·u4 ≤ 104T | 4 | quarter shell: 57,667 fives |
| 12 | `sixteenth` | any five with 26T < 16·u3, 16·u4 ≤ 104T | 16 | 1,000,689 fives |
| 13 | `ninthShell` | any five with 26T < 9·u3, 9·u4 ≤ 104T | 9 | 1,429,234 fives |

Each of the hypotheses 2 to 13 says that every five of its row is closed at its scale. The
exact statements are the Lean definitions, printed at the end of
[`lean/check.out`](lean/check.out). Hypotheses 1 to 8 are the premises; 9 to 13 are established
by the shell search.

## 2. The computations of step 4

**Listing.** The shell search ran in 21 layers and 6,691 blocks. A block is one range of the
*base sum*, the sum of the two shell members and two smaller members of a five.

| Part | Layers | Blocks | Fours examined | Fives found |
|---|---:|---:|---:|---:|
| Main shell (hypothesis 9) | 7 | 4,505 | 2,510,217,352,381 | 186,689 |
| Quarter shell, homogeneous pattern (10), up to 58T | 6 | 555 | 124,917,169,213 | 4,670 |
| Quarter shell, exception pattern (11) | 7 | 975 | 685,598,510,146 | 27,339 |
| Census for the ninth scale (13): all fours with fourth member in (6.5T, 104T/9] and sum from 20T | 1 | 656 | 1,060,958,135,594 | 744,984 |
| Total | 21 | 6,691 | 4,381,691,167,334 | |

The lists behind hypotheses 10 to 13 are joined from several sources, because a five whose four
smallest members sum to less than 20T is already a row of the ordinary census (the *archive*):

* quarter shell, 140,091 fives: 73,719 archive rows, 39,033 homogeneous fives read from the band
  censuses of the premises (Lean: such a five has fourth member at most 26T), and 27,339 fives
  of the exception pattern from the search. Up to 58T the search listed the homogeneous fives
  itself: the same 4,670 as the band censuses hold for that range;
* sixteenth scale, 1,000,689 fives: 1,000,686 archive rows and 3 fives of the census with fourth
  member up to 6.5T;
* ninth scale, 1,429,234 fives: 1,400,765 archive rows, 179 fives of the census up to 6.5T and
  28,290 of the 744,984 fives of the census above it.

**Closing.** [`shell-104t/closure/close_fives.py`](shell-104t/closure/README.md) tests each five
for a sixth member of any size. If y + A and y + B are both squares for two members A > B, then
A − B is a product of two factors of equal parity that determine y, so trying every factor pair
of A − B tries every y. Two separately written methods, using different pairs of members and
different ways of factoring, must agree on every row. All 2,756,703 rows of the five lists
(scales 1, 4, 16, 9 and 9) have no sixth member.

**Two executions.** Every one of the 6,691 blocks was executed twice, as two separate runs of
differently built programs, and the two executions were compared in all ten counters and in
the set of fives they printed. 6,690 blocks are identical. In the one block that differs (main
shell, base sums from 226.2T) the first execution counted 1,412,164,844 fours and the second
1,412,164,845. A third execution agrees with the second, and the 187 fives of the block are
the same in all three; the first execution is taken to be a hardware error. The table above
counts this block as the second execution did.

This is why every block has a second execution: in the first execution a few blocks were stopped
by the engines' own consistency checks and run again from their start, and this one block
finished with a wrong counter and no sign of it.

**Controls.** The engine reports a five once from each base it is obliged to process (one or
three bases in the main shell, usually in different blocks), and the collecting program
requires every such report: a hole in the search would show as a missing report, and none is
missing. Every square multiple of a known five that falls into a searched family must be in the
list: 51,177 of 51,177 in the main shell, 93,546 of 93,546 in the quarter shell, 468,373 of
468,373 in the ninth-scale lists. Where two independent searches cover the same fives they
agree: the ninth-scale census contains exactly the 25,489 fives of the band censuses and the
17,350 fives of the quarter list in its region. [`shell-104t/README.md`](shell-104t/README.md)
describes the records.

## 3. Verify the supplied evidence (no search)

    python3 -B verify.py --report verification.local.json

Python 3.11 or newer with its standard library. It checks that

* every file equals its line in `SHA256SUMS`;
* the 27 Lean files are a closed set without `sorry` or added axioms, and `lean/check.out` is
  the record of a compile and kernel replay of exactly these files;
* each list in `fives/` is the file its receipt names, every row is a five of the kind and
  range its hypothesis speaks of, and the lists agree with each other where they overlap;
* every closure receipt names its list by hash and reports no sixth member;
* the 6,691 blocks of the shell search tile their ranges, and the second execution of every
  block equals the first in every counter, with the one exception settled by a third;
* the same for the 19,400 blocks of the band censuses of the premises;
* the 24 certificates of the premises are linked to each other, to the Lean files and to the
  band list by the hashes they name, their counts agree with the block records, and none
  reports a six;
* the records of the ordinary census join without a gap from 12T to 20T;
* every listed near miss has exactly 14 square pair sums.

`--closure` also repeats the search for a sixth member on the lists in `fives/` (the main,
quarter and band lists, and the 28,290 fives of the census list that the ninth scale needs).
`--release FOLDER` also checks the two lists that are not in git
([`fives/README.md`](fives/README.md)). [`verification.json`](verification.json) is the record
of a run with both options.

The verifier does not repeat the searches, so it cannot show that a list is complete.

## 4. What the evidence shows and what it does not

* **The theorem is an implication.** Lean checks that the thirteen hypotheses give the bound.
  The hypotheses are established by computation, not by Lean.
* **Completeness of the lists rests on the search programs.** Two executions that agree exclude
  a fault of the computer in either one. They do not exclude an error of the program, because
  both builds come from closely related sources. Against such an error stand the completeness
  argument in `shell-104t/METHOD.md`, the controls above, and the tests of the engines before
  the search: every obliged base of 5,238 known fives was found
  ([`shell-104t/README.md`](shell-104t/README.md), section 5).
* **The ordinary census was executed once per block** (steps 1 and 2, hypothesis 1 and the
  archive rows of hypotheses 2 to 6 and 10 to 13). Its records were audited and its engine is
  the long-tested `s4.c`, but there is no second execution to compare.
* **Part of the premises is attested, not replayable from this folder** (step 3). The band
  censuses have two executions per block and their list of fives is here. The lists of
  quotient fives behind hypotheses 2 to 6 are named by hash in the certificates, with their
  counts and the result of two closures each; the lists themselves and the fours of the
  censuses are not published ([`premises-26t/README.md`](premises-26t/README.md)).
* **The raw outputs are not published.** The per-block records here were written from the raw
  output files of both executions, which I keep.
* **No independent implementation** has repeated any of the searches.

## 5. Reproduce

* **One block of the shell search:** `bash reproduce_block.sh M58-104 270200000000000` builds
  the engine named in the layer's record, runs that block on one thread and compares its
  counters with the published ones. Linux with gcc. `bash reproduce_block.sh M58-104
  226200000000000` runs the block in which the first execution was faulty. The layers and
  their blocks are the files `shell-104t/blocks/*.first.txt.gz`.
* **The closures:** `python3 -B verify.py --closure`.
* **The Lean check:** `bash lean/check.sh /path/to/mathlib4` ([`lean/README.md`](lean/README.md)).
* **A block of a band census:** [`premises-26t/README.md`](premises-26t/README.md).

## 6. Files

| Path | Contents |
|---|---|
| `README.md`, `LICENSE` | This file; MIT license |
| `verify.py`, `verification.json` | The verifier of section 3 and the record of its run |
| `SHA256SUMS`, `make_checksums.py`, `.gitattributes` | File hashes, the program that writes them, and the rule that keeps exact bytes in git |
| `reproduce_block.sh` | Runs one block of the shell search again |
| [`lean/`](lean/README.md) | The 27 Lean files of the deduction, the checker and its recorded output |
| [`shell-104t/`](shell-104t/README.md) | Step 4: method, engines, closure tool, records of both executions of every block, summaries |
| [`premises-26t/`](premises-26t/README.md) | Steps 2 and 3: both executions of the band censuses with their engines, the certificates, the records of the ordinary census from 12T to 20T |
| [`fives/`](fives/README.md) | Four lists of fives, 1,295,773 in all (37 MB) |
| [`near-misses/`](near-misses/README.md) | Sets of six with 14 of 15 pair sums square: 37 from the shell search and a catalogue of 2,987 |

The records are published as they were written, with three kinds of changes. The time each
block or program took is left out. Where a record named a list by the path it had during the
computation, it now names the file of this folder. In the engine sources, comment lines that
referred to files outside this folder were reworded; the code is untouched, and the file
`sources.json` beside the sources gives both hashes of each file: the one the block records
name and the one of the text published here.

## 7. Who did what

The programs, the Lean proofs and the computations are the work of two AI coding agents under
my supervision. Codex (OpenAI) carried out the campaign up to 26T: the censuses, their
certificates and the Lean development behind the premises. Claude (Anthropic) reviewed that
campaign and executed its band censuses a second time, designed and ran the shell search from
26T to 104T, proved the shell theorem in Lean, and assembled this folder. I set the goals,
decided what was run, and read the results.

Maciej Siekierski

## License

MIT, see [`LICENSE`](LICENSE).
