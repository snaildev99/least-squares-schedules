#!/bin/bash
# Full exact verification of the chain 3 -> 4 -> 5 -> 6 machines. usage: bash verify6.sh TMPDIR [threads]
# Needs g++, python 3.9+ and xz; about 20 minutes with 8 threads. Stops with a nonzero exit code at the first failure.
set -euo pipefail
mkdir -p "$1"; T=$(cd "$1" && pwd); P=${2:-8}; export PROCS=$P; cd "$(dirname "$0")"
D=$(mktemp -d "$T/verify6.XXXXXX"); trap 'rm -rf "$D"' EXIT
FILES="A B C D E0 E1 E2"                       # the same list is used for coverage and for verification
sha256sum -c --quiet SHA256SUMS.txt
python -I check5.py 3 13/12 certs/m3.txt
python -I check5.py 4 10/9 certs/m4.txt r3=13/12
python -I check5.py 5 9/8 certs/m5.txt r3=13/12 r4=10/9
R="r3=13/12 r4=10/9 r5=9/8"                    # exactly what the three runs above proved
g++ -O2 -march=native -static -std=c++20 -DMM=6 check5fast.cpp -o "$D/c6"
python cover.py $(for r in $FILES; do echo certs/m6/$r.xz; done)
for r in $FILES; do
  "$D/c6" 17 15 certs/m6/$r.xz "$D/rest" "$P" $R
  python check_rest.py "$D/rest" $R patch=certs/m6/$r.patch
  rm "$D/rest" "$D/rest.bad"
done
echo "ALL SIX-MACHINE REGIONS VERIFIED"
