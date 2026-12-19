# The shell search from 26T to 104T

This folder holds the programs and the records behind hypotheses 9 to 13 of the theorem
([`../README.md`](../README.md), section 1). The method and the argument that it misses nothing
are in [`METHOD.md`](METHOD.md). T = 10^12; a *five* is u0 < u1 < u2 < u3 < u4.

| Path | Contents |
|---|---|
| `METHOD.md` | The search and its completeness argument |
| `engine/` | The search programs, the build scripts and the collecting programs |
| `closure/` | The program that tests every five for a sixth member |
| `blocks/` | Both executions of every one of the 6,691 blocks |
| `results/` | Summaries of the collected lists, closure receipts, controls |
| `validation/` | Tests of the engines on fives that were known before |

## 1. Layers

A layer lists the fives of one family with u3 above a floor E and u4 in a range (G, F]. Its
blocks are ranges of the *base sum* S = w1 + w2 + u3 + u4, where w1 and w2 are two of the three
smaller members. In the quarter layers the members are the quotients of a five whose members
are all divisible by 4, so their bounds are a quarter of the shell's.

| Layer | Family | E | u4 in | Base sums | Blocks | Fours | Five lines |
|---|---|---:|---|---|---:|---:|---:|
| `A26-30` | homogeneous | 26T | (26T, 30T] | [52T, 120T) | 340 | 13,515,405,911 | 2,773 |
| `M30-31` | homogeneous | 26T | (30T, 31T] | [56T, 124T) | 340 | 7,604,920,260 | 1,722 |
| `M31-33` | homogeneous | 26T | (31T, 33T] | [57T, 132T) | 375 | 19,816,116,749 | 4,841 |
| `M33-34` | homogeneous | 26T | (33T, 34T] | [59T, 136T) | 385 | 12,063,106,010 | 2,717 |
| `M34-45` | homogeneous | 26T | (34T, 45T] | [60T, 180T) | 600 | 209,311,149,840 | 54,154 |
| `M45-58` | homogeneous | 26T | (45T, 58T] | [71T, 232T) | 805 | 375,419,281,884 | 96,355 |
| `M58-104` | homogeneous | 26T | (58T, 104T] | [84T, 416T) | 1,660 | 1,872,487,371,726 | 450,979 |
| `QH-A` | quarter, homogeneous | 6.5T | (6.5T, 7.5T] | [20T, 30T) | 50 | 953,859,239 | 192 |
| `QH30-31` | quarter, homogeneous | 6.5T | (7.5T, 7.75T] | [20T, 31T) | 55 | 710,737,190 | 191 |
| `QH31-33` | quarter, homogeneous | 6.5T | (7.75T, 8.25T] | [20T, 33T) | 65 | 2,227,374,077 | 676 |
| `QH33-34` | quarter, homogeneous | 6.5T | (8.25T, 8.5T] | [20T, 34T) | 70 | 1,562,725,609 | 506 |
| `QH34-45` | quarter, homogeneous | 6.5T | (8.5T, 11.25T] | [20T, 45T) | 125 | 38,530,544,853 | 17,632 |
| `QH45-58` | quarter, homogeneous | 6.5T | (11.25T, 14.5T] | [20T, 58T) | 190 | 80,931,928,245 | 41,806 |
| `QX-A` | quarter, exception | 6.5T | (6.5T, 7.5T] | [20T, 30T) | 50 | 1,247,508,655 | 142 |
| `QX30-31` | quarter, exception | 6.5T | (7.5T, 7.75T] | [20T, 31T) | 55 | 925,173,922 | 99 |
| `QX31-33` | quarter, exception | 6.5T | (7.75T, 8.25T] | [20T, 33T) | 65 | 2,891,283,104 | 458 |
| `QX33-34` | quarter, exception | 6.5T | (8.25T, 8.5T] | [20T, 34T) | 70 | 2,025,220,151 | 306 |
| `QX34-45` | quarter, exception | 6.5T | (8.5T, 11.25T] | [20T, 45T) | 125 | 49,804,681,931 | 10,402 |
| `QX45-58` | quarter, exception | 6.5T | (11.25T, 14.5T] | [20T, 58T) | 190 | 104,416,969,179 | 24,858 |
| `QX58-104` | quarter, exception | 6.5T | (14.5T, 26T] | [20T, 104T) | 420 | 524,287,673,204 | 119,670 |
| `N58-104` | census: any class, u3 in (6.5T, 11,555,555,555,555] | | any | [20T, 46,222,222,222,215) | 656 | 1,060,958,135,594 | 744,984 |
| Total | | | | | 6,691 | 4,381,691,167,333 | |

The numbers are those of the first execution. A five is printed once from every base the
engine is obliged to process, so the five lines of the shell layers are more than the fives. In
the census layer `N58-104` the base is the four smallest members, S is their sum, and each five
is printed once. The homogeneous quarter layers stop at 58T: above it the homogeneous quarter
fives are read from the band censuses of the premises (`METHOD.md`, section 2).

## 2. Records of the blocks

* `blocks/LAYER.first.txt.gz`: the first execution. The first line gives the layer's
  parameters, the compiler flags beyond those of the build script, the SHA-256 of the program
  and the SHA-256 of its source (`src=`; for the census layer also those of the second engine).
  Every other line is one block: its first base sum and the engine's totals for it.
* `blocks/LAYER.second.txt`: the second execution, one line per block: `SAME` and the totals
  when all counters and the set of five lines equal the first execution. The one block that
  differs has two lines: `DIFFERENT` with the totals of the first execution (`prod`) and of the
  second (`replay`) and the hashes of their sets of five lines, and `THIRD:` with the verdict
  and the totals of a third execution, which was run with the program of the first.
* `blocks/second-execution.txt`: the state per layer.

The ten counters of a block: `S_done` base sums covered; `pairs` representations of base sums
as two squares that passed the sieve; `S_ge3` base sums with at least three of them; `triples`
triples of representations examined; `4-sets` fours with all six sums square, of the right
classes and ranges; `5-sets` five lines printed; `6-sets` sixes (0 everywhere);
`multi-ext-4sets` fours with two or more fifth members; `ext_cand`, `ext_sqrt` candidates for a
fifth member and those that reached the exact square test.

The programs of the two executions:

| Layers | First execution | Second execution |
|---|---|---|
| main and quarter layers up to 58T | `engine/shell.c` (homogeneous), `engine/shellx.c` with `-DS4_SHELL_EXC -DS4_SHELL_MOD3=0` (exception), built with `-O3` | `engine/shellx.c` in the mode of the layer, built with `-O2` |
| `M58-104` | `engine/shell49.c`, `-O3` | `engine/shellx49.c`, `-O2` |
| `QX58-104` | `engine/shellx.c`, `-O3` | `engine/shellx49.c`, `-O2` |
| `N58-104` | `engine/census.c` | `engine/census-sparse.c`, which walks the representations in another order |

## 3. Run a block again

`bash ../reproduce_block.sh LAYER BASE_SUM` builds the program of the first execution and runs
one block. By hand, for a shell layer with the parameters E, G, F and FLAGS of its record:

    bash engine/build_shell.sh engine/SOURCE.c bin E F -DS4_TOP_LO=G FLAGS
    ./bin LO HI 1 25 --out blk.out --ckpt blk.ckpt 2> blk.err

and for the census layer:

    sh engine/build_census.sh engine/census.c bin 6500000000000 11555555555555
    ./bin LO HI 1 25 --out blk.out --ckpt blk.ckpt 2> blk.err

LO is the block's first base sum and HI = LO + the block width of the record (the last block
of a layer ends at the layer's last base sum). The last `TOTAL:` line of `blk.err` holds the
counters; `blk.out` holds the five lines (`5:`) and the fours with several fifth members (`M:`).
`engine/sources.json` says which published source has the hash a record names.

## 4. Lists and summaries

The lists themselves are in [`../fives/`](../fives/README.md). In `results/`:

| File | What it records |
|---|---|
| `main-104T.json` | Collection of the seven main layers by `engine/collect.py`: 613,541 five lines, 186,689 distinct fives, no five missing from a base that had to report it, none outside the shell or of a wrong class, no six; the totals of the block counters; the hash of the list |
| `quarter-H-58T-raw.json`, `quarter-X-104T-raw.json` | The same for the six homogeneous and the seven exception layers of the quarter shell |
| `quarter-hom.json` | The homogeneous quarter fives read from the band censuses: 39,033 of the 224,009 fives of the band list; up to 58T they are the 4,670 fives that the quarter layers found |
| `quarter-104T.json` | The quarter list joined from its three sources (73,719 archive rows, 39,033 fives of the band censuses, 27,339 fives of the exception layers), with the cross-check that the layers found all 45,668 archive rows they had to find |
| `ninth-census-104T.json` | Collection of the census layer by `engine/collect_ninth.py`: 744,984 fives, of which 28,290 have their largest member within 104T/9 |
| `ninth-control.json` | Cross-checks of the census list against the band list and the quarter list |
| `lists.json` | The archive parts of the quotient lists and the joined sixteenth- and ninth-scale lists, with their hashes |
| `*.closure.json`, `closure-*.json` | Receipts of the closure tool for the five lists: scale, rows, hash of the input, both methods, rows with a sixth member (none) |
| `*.scaled-control.json` | Square multiples of known fives that must be in a list, and how many are |
| `*.multi.txt` | The fours with two fifth members (the near misses of [`../near-misses/`](../near-misses/README.md)) |
| `summary-104T.json` | One summary of the five hypotheses with the numbers above |

The archive is the list of all fives whose four smallest members sum to less than 20T, the
output of the ordinary census. Its rows that the bound uses are in the two lists of the release
(`../fives/README.md`).

## 5. Tests of the engines before the search

The engines were tested on shells whose fives were already known from the band censuses of the
premises. For every known five of the shell, the engine was run on a small window of base sums
around each of its bases, and it had to report the five from every base it is obliged to
process.

* `validation/homogeneous-full.log`: the shell (19T, 26T] in the homogeneous mode: 5,238 known
  fives, 14,532 of 14,532 obliged bases found.
* `validation/homogeneous-layers.log`: the same shell cut into two layers, one five in fifteen.
* `validation/exception.log`: the exception mode on the shell (10T, 12T] and on its top layer,
  and the homogeneous mode of `shellx.c` on the same shell.

In the searches themselves the same test runs on every five that is found: `engine/collect.py`
requires a report from every obliged base.
