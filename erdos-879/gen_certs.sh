#!/usr/bin/env bash
# Regenerates certs/ (untrusted step; the verifiers never trust the generator).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build certs
g++ -O2 -std=c++17 -Wall -o build/gen src/gen.cpp
./build/gen interval "${1:-200000}" > certs/intervals.cert
./build/gen exact "${2:-5000}" > certs/exact.cert
wc -lc certs/*.cert
