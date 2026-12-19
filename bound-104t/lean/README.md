# The Lean deduction

`ShellLargest.lean` proves `PairwiseSquares.ShellLargest.largest_gt`: for every ceiling F up to
104,000,000,000,000, thirteen finite hypotheses imply that the largest member of every six
exceeds F. `largest_gt_104T` is the instance for F = 104T. The other 26 files are what
`ShellLargest.lean` imports; together they need only Mathlib and Std.

    theorem largest_gt_104T
        (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000 ≤ w 0 + w 1 + w 2 + w 3)
        (quarter : QuotientTwenty.Clear 25000000000000 2)
        (ninth : QuotientTwenty.Clear 25000000000000 3)
        (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
        (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
        (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
        (prior : RegularFive.Clear 25000000000000)
        (band : RegularFive.BandClear 25000000000000 26000000000000)
        (shell : RegularFive.ShellClear 26000000000000 104000000000000)
        (quarterShell : QuarterShellClear 26000000000000 104000000000000)
        (quarterException : QuarterExceptionClear 26000000000000 104000000000000)
        (sixteenth : ScaledClear 26000000000000 104000000000000 4)
        (ninthShell : ScaledClear 26000000000000 104000000000000 3)
        (v : Fin 6 → ℤ) (six : PositiveSix v) : 104000000000000 < v 5

`PositiveSix v` says that v is positive, strictly increasing and has all fifteen pairwise sums
square. Every hypothesis after the first has the form "no five of a certain finite family has a
sixth member"; the definitions are printed at the end of `check.out` and explained in the table
of the parent README. The first eight hypotheses are those of
`RegularFive.after_runner_26t` (`RegularBeyondTwentyFour.lean`), which gives the bounds 26T on the
second-largest member and 26,000,159,045,910 on the largest.

**Lean proves the implication only.** The thirteen hypotheses are established by the
computations described in `../README.md`, not by Lean.

## Check it

    bash check.sh /path/to/mathlib4

compiles the 27 files from source, in the order of their imports, replays the theorems of
`ShellLargest.lean` in the Nanoda kernel with only `propext`, `Classical.choice` and `Quot.sound`
permitted (`nanoda.json`), and prints the axioms and statements (`Axioms.lean`). It needs Lean
4.36.0, mathlib at tag `v4.36.0` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with its
compiled cache, the exporter `lean4export` on PATH as `leanexport`, and Nanoda as `nanoda_bin`.

`check.out` is the output of this script on these files: every file compiled, 4,831 declarations replayed with no errors, and no listed theorem uses an axiom beyond
the three. It starts with the SHA-256 of every source, which `verify.py` in the parent folder
compares with the files here.

## Lemmas that the searches rely on

| Lemma | Use |
|---|---|
| `two_classes`, `exception_classes`, `inhomogeneous_five` | Five integers that are 2 modulo 4 with square pair sums need not share a class modulo 32; the one other pattern is the exception pattern of the quarter shell. |
| `base_mod_three` | In the main shell the anchor root is never a multiple of 3, which removes a quarter of the fours. |
| `sixteenth_sum`, `sixteenth_fourth` | Where the sixteenth-scale fives can be found: in the archive up to 80T, and with fourth member at most 6.5T up to 104T. |
| `ninth_fourth`, `ninth_fourth_wide` | The same for the ninth scale: fourth member at most 6.5T up to 58.5T, and at most 11,555,555,555,555 up to 104T. |
| `quarter_fourth` | A quarter-scale five has fourth member at most 26T, so its homogeneous part is covered by the band censuses of the premises. |

The method and its completeness argument are in [`../shell-104t/METHOD.md`](../shell-104t/METHOD.md).
