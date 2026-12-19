#!/bin/bash
# Build the shell engine for homogeneous fives with E < u3 and u4 <= F.
# usage: build_shell.sh SOURCE.c OUT_BINARY E F [extra gcc flags]
set -eu
src=$1; out=$2; low=$3; high=$4; shift 4
mkdir -p "$(dirname "$out")"
tmp=$(mktemp --suffix=.c)
tr -d '\r' < "$src" > "$tmp"
gcc -O3 -march=native -Wall -Wextra -DS4_REGULAR_PACKED -DS4_BAND_CAP=$((high+2)) \
    -DS4_BAND_LO="$low" -DS4_BAND_HI="$high" "$@" "$tmp" -pthread -lm -o "$out"
rm -f "$tmp"
sha256sum "$out"
