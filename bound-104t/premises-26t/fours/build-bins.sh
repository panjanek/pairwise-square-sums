#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$1
mkdir -p "$out"
for unit in close_four four_factors; do
    patch --no-backup-if-mismatch -s -o "$out/$unit.cpp" "$src/$unit.cpp" "$src/$unit.cpp.bins.patch"
    g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror -I"$src" \
        -static-libstdc++ -static-libgcc "$out/$unit.cpp" -o "$out/$unit"
done
