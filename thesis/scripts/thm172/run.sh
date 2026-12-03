#!/bin/sh
# jobs: k samples seed
cd "$(dirname "$0")"
{
for s in 1; do echo "5 20000 $s"; echo "6 20000 $s"; echo "7 20000 $s"; echo "8 10000 $s"; done
for s in 1 2; do echo "9 3000 $s"; done
for s in 1 2 3 4; do echo "10 1000 $s"; done
for s in $(seq 1 12); do echo "11 400 $s"; echo "12 150 $s"; echo "13 40 $s"; echo "14 8 $s"; done
} | xargs -P 12 -L 1 sh -c './quotients sample $0 $1 $2' > samples-raw.txt
echo finished
