#!/bin/sh
# Build the census engine: every four of any class whose fourth member lies in (LOW, HIGH],
# with every larger fifth member.
# usage: sh build_census.sh SOURCE.c OUT_BINARY LOW HIGH
set -eu
src=$1; out=$2; low=$3; high=$4
test "$low" -ge 0 && test "$low" -lt "$high" && test "$high" -le 20000000000000
mkdir -p "$(dirname "$out")"
gcc -O3 -march=native -Wall -Wextra -Werror -DS4_BAND_CAP=$((high+2)) \
    -DS4_BAND_LO="$low" -DS4_BAND_HI="$high" "$src" -pthread -lm -o "$out"
sha256sum "$out"
