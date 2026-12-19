# Lists of fives

A *five* is a set of five distinct positive integers whose ten pairwise sums are all squares.
Each file is plain text compressed with xz: one five per line, its members in increasing order
`u0,u1,u2,u3,u4`, the lines in increasing order. T = 10^12.

| File | Fives | What the list is | SHA-256 of the uncompressed file |
|---|---:|---|---|
| `main-104T.csv.xz` | 186,689 | Every five with all members in one class 2 or 18 modulo 32, none divisible by 3, 26T < u3 and u4 ≤ 104T. Output of the main shell search. | `7f716570ed59be51192f85e5fd3b428781d6a7644a0e9038b2a6c0c83f54f5d5` |
| `quarter-104T.csv.xz` | 140,091 | The fives u for which the five 4·u has 26T < 4·u3 and 4·u4 ≤ 104T and u is of one of two class patterns: all members in one class 2 or 18 modulo 32 (82,424 rows), or four members so and the fifth 14 modulo 16 (57,667 rows); no member divisible by 3. | `3c1fcb826fd0a14bf1eeac7e3b6ad34a8c97f3413f8c613290f828eb3d8efe99` |
| `ninth-census-104T.csv.xz` | 744,984 | Every five, of any class, whose fourth member u3 lies in (6.5T, 11,555,555,555,555] and whose four smallest members sum to at least 20T (their sum is below 46,222,222,222,215); the fifth member is unrestricted. Output of the ninth-scale census. | `da052233bafb333dbc46c9a56a355401a0f95018ae496458423d60e1841b33b4` |
| `band-fives-26T.csv.xz` | 224,009 | Every five with all members in one class 2 or 18 modulo 32, none divisible by 3, fourth member u3 ≤ 26T and u0+u1+u2+u3 ≥ 20T; the fifth member is unrestricted (the largest is 2,563,497,913,718,768,450). Output of the thirteen band censuses of the premises. | `397d00a90ba638dd081dc0bde180f5a724e2a5f62a2a189ecb36492b2050b0e8` |

The hashes are those recorded by the programs that made the lists
(`../shell-104t/results/main-104T.json`, `quarter-104T.closure.json`, `ninth-census-104T.json`,
`quarter-hom.json`). `verify.py` in the parent folder checks them, checks that every row is a
five of the stated kind and range, and checks the lists against each other.

No five in these lists can be extended to a six: for each of them every positive integer that
could be a sixth member, at any size, was tried by exact factorization
([`../shell-104t/closure/README.md`](../shell-104t/closure/README.md)). For the first two lists
the receipts are `../shell-104t/results/main-104T.closure.json` and `quarter-104T.closure.json`.
Of the third list the bound needs the 28,290 fives with u4 ≤ 11,555,555,555,555 (receipt
`../shell-104t/results/closure-ninth-new-census-part.json`). The fives of the fourth list were
closed by the campaign that made them (`../premises-26t/certificates/`) and again with the
same closure tool. `python3 -B verify.py --closure` repeats all four closures.

## Two lists that are not in git

The bound also uses two lists drawn from the *archive*, the list of all fives whose four
smallest members sum to less than 20T. They are attached to the release `bound-104t` of this
repository, because together they are 69 MB:

| File | Fives | What the list is | SHA-256 of the uncompressed file |
|---|---:|---|---|
| `ninth-104T.csv.xz` | 1,429,234 | Every five u with 26T < 9·u3 and 9·u4 ≤ 104T: 1,400,765 archive rows, 179 fives of the census of fours with fourth member up to 6.5T and the 28,290 fives named above. | `d51504b35b98652c53b5b6bae3fc2565f3fe01a5d0be3d18fc5a875d57a5c213` |
| `sixteenth-104T.csv.xz` | 1,000,689 | Every five u with 26T < 16·u3 and 16·u4 ≤ 104T: 1,000,686 archive rows and 3 fives of the census of fours with fourth member up to 6.5T. | `a7d250665ddde4ea4b433f3c5019de9d7f19b63c83fee141eaf13a10e2a57409` |

Download them into a folder and run `python3 -B verify.py --release FOLDER` to check them
against the hashes that the closure receipts record (`../shell-104t/results/lists.json`).

## What is not here

The *fours* (sets of four with six square sums) that the searches went through are not stored
anywhere: the shell search alone counted about 4.4·10^12 of them. Their numbers per block are in
`../shell-104t/blocks/` and `../premises-26t/bands/`, from two executions each, so any block
can be run again and compared (`../reproduce_block.sh`).
