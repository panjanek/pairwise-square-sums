#!/usr/bin/env bash
# Compile the 27 Lean files of this folder from source and replay the theorems of
# ShellLargest.lean in the Nanoda kernel, with only the three standard axioms permitted.
#
# usage: bash check.sh /path/to/mathlib4
#
# Needs: Lean 4.36.0 with lake (elan), a mathlib checkout at tag v4.36.0 with its compiled
# cache (`lake exe cache get` inside it), and on PATH the exporter `leanexport` (lean4export)
# and the kernel `nanoda_bin` (Nanoda). OUT=folder chooses where the .olean files go
# (default: build/ in this folder). LAKE=program replaces `lake`.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(cd -- "${1:?Pass the pinned mathlib checkout}" && pwd)
out=${OUT:-$here/build}
mkdir -p "$out"
out=$(cd -- "$out" && pwd)
cd "$mathlib"
"${LAKE:-lake}" env bash -euo pipefail -c '
    cd "$1"
    out=$2
    export LEAN_PATH="$out:$LEAN_PATH"
    lean --version
    echo "== sources (sha256)"
    sha256sum *.lean nanoda.json check.sh
    echo "== lines with sorry, native_decide, axiom, unsafe or implemented_by: $(cat *.lean | grep -c -w -e sorry -e native_decide -e axiom -e unsafe -e implemented_by || true)"
    echo "== compile, in the order of the imports"
    for m in PartitionAMGM SquareGaps RectangleGaps MinorBounds ParityGaps MinorParity RootMinor SixMinor \
             AllPartitions ExactPartitionCertificates MiddlePartitions MiddlePartitionCertificates SharpKernel \
             ExactSix ClusteredTop PrimitiveCensus SecondBand QuotientTwenty RegularFive RegularBand \
             QuotientTail RootPatterns StepParity ThirdBand RegularBeyondTwentyFour RegularShell ShellLargest; do
        lean -j1 -M 5000 -o "$out/$m.olean" "$m.lean"
        echo "compiled $m"
    done
    echo "== kernel replay (Nanoda)"
    terms=()
    for t in largest_gt largest_gt_of_two largest_gt_of_census \
             largest_gt_28T largest_gt_30T largest_gt_31T largest_gt_32T largest_gt_33T largest_gt_34T \
             largest_gt_35T largest_gt_40T largest_gt_45T \
             largest_gt_50T largest_gt_55T largest_gt_58T largest_gt_58_5T largest_gt_60T largest_gt_70T \
             largest_gt_80T largest_gt_104T sixteenth_sum ninth_fourth \
             sixteenth_fourth ninth_fourth_wide quarter_fourth \
             quarter_parity quarter_height regular_pair two_classes exception_classes \
             inhomogeneous_three inhomogeneous_five quarter_pair quarter_six quarter_of_two \
             scaled_sum quotients_26t quarter_slabs quarter_of_census \
             base_mod_three base_sum exception_sums; do
        terms+=("PairwiseSquares.ShellLargest.$t")
    done
    leanexport ShellLargest -- "${terms[@]}" |
        (ulimit -v 5000000; nanoda_bin nanoda.json)
    echo "== axioms and statements"
    lean -j1 -M 5000 Axioms.lean
    echo "== CHECK OK"
' bash "$here" "$out"
