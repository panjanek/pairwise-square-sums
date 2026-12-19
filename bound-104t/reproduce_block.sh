#!/usr/bin/env bash
# Run one block of the shell search again and compare its counters with the published record.
#
# usage: bash reproduce_block.sh LAYER BASE_SUM
#        bash reproduce_block.sh M58-104 270200000000000
#
# LAYER is one of the 21 layers (shell-104t/blocks/LAYER.first.txt.gz), BASE_SUM the first
# column of one of its lines. Needs Linux with gcc. The block runs on one thread. The engine is
# built from the source that the layer's record names by hash, with the flags of that record.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
layer=${1:?usage: reproduce_block.sh LAYER BASE_SUM}
lo=${2:?usage: reproduce_block.sh LAYER BASE_SUM}
rec=$here/shell-104t/blocks
eng=$here/shell-104t/engine
[ -f "$rec/$layer.first.txt.gz" ] || { echo "There is no layer $layer in shell-104t/blocks."; exit 2; }
head=$(gzip -dc "$rec/$layer.first.txt.gz" | awk 'NR == 1')
want=$(gzip -dc "$rec/$layer.first.txt.gz" | awk -v lo="$lo" '$1 == lo' | cut -d' ' -f2-)
[ -n "$want" ] || { echo "No block starts at base sum $lo in layer $layer."; exit 2; }
published() {    # the file of shell-104t/engine whose hash as compiled is $1
    sed -n 's/.*"file": "\([^"]*\)".*"sha256_as_compiled": "'"$1"'".*/\1/p' "$eng/sources.json"
}
shell='E=([0-9]+) G=([0-9]+) F=([0-9]+) S=\[([0-9]+),([0-9]+)\) block=([0-9]+) flags=(.*) ([0-9a-f]{64}) src=([0-9a-f]{64})'
census='LOW=([0-9]+) HIGH=([0-9]+) S=\[([0-9]+),([0-9]+)\) block=([0-9]+) engine=[a-z]+ ([0-9a-f]{64}) src=([0-9a-f]{64})'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [[ $head =~ $shell ]]; then
    E=${BASH_REMATCH[1]}; G=${BASH_REMATCH[2]}; F=${BASH_REMATCH[3]}; shi=${BASH_REMATCH[5]}
    block=${BASH_REMATCH[6]}; flags=${BASH_REMATCH[7]}; srcsha=${BASH_REMATCH[9]}
    src=$(published "$srcsha")
    [ -n "$src" ] || { echo "shell-104t/engine/sources.json names no source with the hash $srcsha."; exit 2; }
    echo "layer $layer: second-largest member above $E, largest in ($G, $F]"
    echo "source $src, flags: -DS4_TOP_LO=$G $flags"
    # shellcheck disable=SC2086
    bash "$eng/build_shell.sh" "$eng/$src" "$work/bin" "$E" "$F" -DS4_TOP_LO="$G" $flags > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
elif [[ $head =~ $census ]]; then
    low=${BASH_REMATCH[1]}; high=${BASH_REMATCH[2]}; shi=${BASH_REMATCH[4]}
    block=${BASH_REMATCH[5]}; srcsha=${BASH_REMATCH[7]}
    src=$(published "$srcsha")
    [ -n "$src" ] || { echo "shell-104t/engine/sources.json names no source with the hash $srcsha."; exit 2; }
    echo "layer $layer: census of fours with fourth member in ($low, $high]"
    echo "source $src"
    sh "$eng/build_census.sh" "$eng/$src" "$work/bin" "$low" "$high" > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
else
    echo "Cannot read the first line of shell-104t/blocks/$layer.first.txt.gz."
    exit 2
fi
hi=$((lo + block)); [ "$hi" -gt "$shi" ] && hi=$shi
echo "base sums [$lo, $hi)"
"$work/bin" "$lo" "$hi" 1 25 --out "$work/blk.out" --ckpt "$work/blk.ckpt" 2> "$work/blk.err"
got=$(grep -E '^TOTAL' "$work/blk.err" | tail -n 1 | sed 's/ *wall=.*//')
echo "this run         $got   ($(grep -c '^5:' "$work/blk.out" || true) five lines)"
echo "first execution  $want"
{ grep -E "^$lo (SAME|DIFFERENT|THIRD:) " "$rec/$layer.second.txt" || true; } | cut -c1-420 | sed 's/^/second execution: /'
if [ "$got" = "$want" ]; then
    echo "RESULT: the same counters as the published first execution"
elif grep -q "^$lo DIFFERENT .*replay\[$got\]" "$rec/$layer.second.txt"; then
    echo "RESULT: the same counters as the published second and third executions (the first execution of this block is the faulty one)"
else
    echo "RESULT: DIFFERENT from the published record"
    exit 1
fi
