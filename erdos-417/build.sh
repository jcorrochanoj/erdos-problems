#!/usr/bin/env bash
# Compile the three programs into ./bin
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$here/bin"
CXX="${CXX:-g++}"
"$CXX" -O3 -march=native -fopenmp -std=c++17 -Wall -o "$here/bin/totient_sieve" "$here/src/totient_sieve.cpp"
"$CXX" -O3 -march=native -std=c++17 -Wall -o "$here/bin/minpre_linear" "$here/src/minpre_linear.cpp"
"$CXX" -O3 -march=native -std=c++17 -Wall -o "$here/bin/phisum" "$here/src/phisum.cpp"
echo "build ok"
