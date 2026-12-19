# Near misses

A *near miss* is a set of six distinct positive integers with exactly 14 of its 15 pairwise sums
square. Each line lists the six members in increasing order.

| File | Sets | What it is |
|---|---:|---|
| `shell-104T.csv` | 37 | The near misses that the shell search met between 26T and 104T: fours with two different fifth members whose sum is not a square. 2 come from the main shell search and 35 from the ninth-scale census. After the six members, each line gives the pair whose sum is not a square, the search it comes from, and whether its primitive form is in the catalogue below: 35 are, 2 are new. |
| `catalogue-2987.csv` | 2,987 | All primitive near misses I knew of before the shell search, from the censuses and from targeted searches on known fives. Primitive: no square greater than 1 divides all six members. |

The catalogue is a list of known near misses. It is not complete for any range of the largest
member: the targeted searches that produced most of it look only near known fives. None of these
sets is close to a six in any sense that helps the search; they are recorded because they are
the nearest objects that exist.

`verify.py` in the parent folder checks the 14 square sums of every line of both files and that
the 37 are the lines marked `M:` in the outputs of the search
(`../shell-104t/results/main-104T.multi.txt`, `ninth-census-104T.multi.txt`).
