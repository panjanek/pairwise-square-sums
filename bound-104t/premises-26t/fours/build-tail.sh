#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
out=$1
sh "$src/build-bins.sh" "$out"
# cap <= 6T and 2*cap < floor < 4*cap are still enforced by both
# enumerators. At floor = 20T, the root interval is < 640000 through 6T.
# Products j*(h-j) are bounded by K^2/4, and the divisor loop uses u>product/u.
test "$(grep -c 'if(K>390000) return 2;' "$out/four_factors.cpp")" = 1
sed 's/if(K>390000)/if(K>640000)/' "$out/four_factors.cpp" > "$out/four_tail.cpp"
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror -I"$src" \
    -static-libstdc++ -static-libgcc "$out/four_tail.cpp" -o "$out/four_factors"
