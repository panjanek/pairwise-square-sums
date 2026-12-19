# The premises up to 26T

The theorem ([`../README.md`](../README.md), section 1) takes its first eight hypotheses from
the work that came before the shell search: the ordinary census of fours up to sum 20T, and a
campaign that raised the bound on the second-largest member of a six to 26T. This folder holds
their records. T = 10^12; a *five* is u0 < u1 < u2 < u3 < u4; *homogeneous* means all five
members in one class 2 or 18 modulo 32 and none divisible by 3.

| Path | Contents |
|---|---|
| `ordinary/` | The ordinary census from 12T to 20T: audit and verification records of its four runs, and its engine |
| `bands/` | The thirteen band censuses: both executions of every block, the engine sources |
| `certificates/` | The 24 certificates of the campaign, as they were written |
| `fours/` | The programs of the census of all fours with fourth member up to 5.8T |

## 1. What each hypothesis rests on

| Hypothesis | Rests on | Record |
|---|---|---|
| `ordinaryAll`: the four smallest members of a six sum to at least 20T | The ordinary census: every four with sum below 20T, all its fifth members, and every pair of them tested. Below 12T it is [`../../exhaustive`](../../exhaustive); from 12T to 20T the four runs of section 2. | `ordinary/` |
| `quarter`, `ninth`: no five u with 4·u3 ≤ 25T (9·u3 ≤ 25T) and scaled four-smallest sum at least 20T has a sixth member at scale 4 (9) | The lists of quotient fives: 2,680,299 rows at scale 4 and 1,622,582 at scale 9, built up in steps from the archive of the ordinary census and the censuses of fours below. Each list was closed twice, by two programs. | `certificates/quotient20.json`, `quotient-22400000000000.json` to `quotient-25000000000000.json` |
| `a`, `b`, `c`: the same for 25T < 4·u3 ≤ 26T and 25T < 9·u3 ≤ 26T | 163,540 archive rows and 666 census fives at scale 4, 99,961 archive rows at scale 9. | `certificates/quotient-26000000000000.json` |
| `prior`: no homogeneous five with u3 ≤ 25T and four-smallest sum at least 20T has a sixth member | Twelve band censuses. | `bands/`, `certificates/regular-13000000000000.json` to `regular-25000000000000.json` |
| `band`: the same for 25T < u3 ≤ 26T | The thirteenth band census. | `bands/`, `certificates/regular-26000000000000.json` |

The census fives of the quotient lists come from censuses of **all** fours, of any class, with
sum at least 20T and fourth member in a range, each with every larger fifth member:

| Fourth member | Fours | Fives | Record | Program |
|---|---:|---:|---|---|
| up to 5.6T | 66,984,211 | 8 | `certificates/four-native-5600000000000.json` | `fours/` |
| up to 5.8T | 252,818,350 | 39 | `certificates/four-native-5800000000000.json` | `fours/` |
| (5.6T, 6T] | 629,106,686 | 114 | `certificates/third-band-6000000000000.json` | the census engine |
| (6T, 6.5T] | 3,535,504,677 | 952 | `certificates/third-band-6500000000000.json` | the census engine |

The second census overlaps the third: its 39 fives are the 8 of the first and 31 of the 114.
`third-band-6250000000000.json` is the state of the last census at 250 of its 300 blocks. The
census engine is the one the shell search continues above 6.5T (layer `N58-104` of
[`../shell-104t/`](../shell-104t/README.md), source `../shell-104t/engine/census.c`). The shell
search uses these 8 + 114 + 952 = 1,074 fives in its sixteenth- and ninth-scale lists.

## 2. The ordinary census from 12T to 20T

| Four-smallest sum | Blocks | Fives | Sixes | Engine |
|---|---:|---:|---:|---|
| [12T, 12.3785T) | 82 | 133,789 | 0 | `ordinary/s4-24a3d52c.c` |
| [12.3785T, 16.1292T) | 751 | 1,251,320 | 0 | `ordinary/s4-01fb0eb3.c` |
| [16.1292T, 16.3292T) | 40 | 63,667 | 0 | `ordinary/s4-01fb0eb3.c` |
| [16.3292T, 20T) | 184 | 1,111,766 | 0 | `ordinary/s4-01fb0eb3.c` |
| Total | 1,057 | 2,560,542 | 0 | |

The two engines are later, faster versions of `s4.c` in [`../../exhaustive`](../../exhaustive);
`ordinary/engines.json` gives their hashes. For each run, `ordinary/LOW-HIGH.audit.json` is the
audit of its block chain (the blocks attempted and completed, the fives counted and distinct,
no six) and `ordinary/LOW-HIGH.verification.json` the record of a second, separately written
check of the same outputs. The fives of these runs are part of the *archive*, the list of all
fives with four-smallest sum below 20T. The archive is not in git; the rows that the bound uses
are the two lists of the release ([`../fives/README.md`](../fives/README.md)).

**Each block of the ordinary census was executed once.** This is the same standard as the
evidence below 12T in `../../exhaustive`, and weaker than the two executions per block of the
band censuses and of the shell search.

## 3. The band censuses

A band census lists every homogeneous five whose fourth member lies in the band and whose four
smallest members sum to at least 20T, with the fifth member unrestricted.

| Band (fourth member) | Blocks | Fives |
|---|---:|---:|
| (0, 13T] | 800 | 42,832 |
| (13T, 15T] | 1,000 | 27,693 |
| (15T, 16T] | 1,100 | 14,429 |
| (16T, 17T] | 1,200 | 14,880 |
| (17T, 18T] | 1,300 | 14,586 |
| (18T, 19T] | 1,400 | 14,496 |
| (19T, 20T] | 1,500 | 14,290 |
| (20T, 21T] | 1,600 | 13,985 |
| (21T, 22T] | 1,700 | 13,768 |
| (22T, 23T] | 1,800 | 13,514 |
| (23T, 24T] | 1,900 | 13,365 |
| (24T, 25T] | 2,000 | 13,213 |
| (25T, 26T] | 2,100 | 12,958 |
| Total | 19,400 | 224,009 |

The censuses counted 829,622,595,963 fours. The 224,009 fives are the list
[`../fives/band-fives-26T.csv.xz`](../fives/README.md). Every one of the 19,400 blocks was
executed twice, the second time with a different build of the same source (`-O2` instead of
`-O3`): all ten counters and the SHA-256 of the output file are identical in every block.

* `bands/first/LOW-HIGH.txt.xz`: the first execution, one line per block: first and last base
  sum, engine variant, SHA-256 of the output file, the ten counters (their meaning:
  `../shell-104t/README.md`, section 2).
* `bands/second/LOW-HIGH.cmp.txt.xz`: the second execution, one line per block: first base
  sum, verdict, engine variant, the ten counters, SHA-256 of its output file.
* `bands/second/LOW-HIGH.builds.txt`: for each engine variant of the band, the hash of its
  source, of the program of the first execution, of that program built again from the source
  (the same hash: the first program is reproduced) and of the program of the second execution.
* `bands/blocks.json`, `bands/summary.json`: totals per band, and the hashes of the tables.
* `bands/sources/`: the six engine sources that the builds name, with `sources.json`. The
  engine was changed between bands, which is why there are six.

To run a block again (Linux, gcc), with LOW and HIGH the bounds of the band:

    gcc -O3 -march=native -Wall -Wextra -DS4_REGULAR_PACKED -DS4_BAND_CAP=$((HIGH+2)) \
        -DS4_BAND_LO=LOW -DS4_BAND_HI=HIGH bands/sources/SOURCE.c -pthread -lm -o band
    ./band LO HI 1 25 --verify --ckpt blk.ckpt --out blk.out 2> blk.err

LO and HI are the first two numbers of the block's line. The counters are in the last `TOTAL:`
line of `blk.err`, and `sha256sum blk.out` is the hash of the record.

## 4. The certificates

A certificate is a JSON file written by the campaign when a step was finished. It holds the
counts of the step and the SHA-256 of what it rests on: the previous certificate, the Lean file
it instantiates, the lists of fives it closed. `verify.py` in the parent folder checks that

* every such hash that names a file of this repository equals that file: the certificates
  among each other, the Lean files in `../lean/`, the programs in `fours/`;
* the fives of each band certificate are the rows of the published band list in that band (by
  hash), and its counts equal the block records of `bands/`;
* the row counts of the quotient lists add up from step to step;
* the fives listed inside the census certificates are fives of the stated range;
* no certificate reports a six.

Hashes of files that are not in this repository (lists of quotient fives, programs as they
were built, working tables) are left as they were recorded. They cannot be checked from here.

## 5. Limits

* The theorem is conditional: Lean proves that the hypotheses imply the bound, and the
  hypotheses are established by these computations. The link from a census to a hypothesis is
  the chain of certificates, not a Lean term.
* The quotient lists behind `quarter`, `ninth`, `a`, `b` and `c` are attested by the
  certificates (row counts, hashes, two closures each) and are not published. The fours of the
  censuses are not stored.
* Both executions of a band block use the same source, so they exclude a fault of the computer
  and not an error of the program. Against such an error: a review of the engine found its
  filters no stronger than the hypothesis; brute-force searches of small windows and
  closed-form counts of representations agree with it; all 110,045 square multiples of known
  fives that must appear in the bands are present; the ninth-scale census of the shell search,
  a different engine, found exactly the same 25,489 fives in the region both cover; and all
  224,009 fives were closed again with `../shell-104t/closure/close_fives.py`
  (`python3 -B verify.py --closure` repeats it).
* The ordinary census was executed once per block (section 2).
