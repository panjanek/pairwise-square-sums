#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mkdir -p "$1"
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror -static-libstdc++ -static-libgcc \
    "$src/close_bucket.cpp" -o "$1/close_bucket"
