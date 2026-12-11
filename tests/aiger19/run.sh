#!/bin/bash
# Usage: run.sh <dir with avy and avybmc> <dir with aigtoaig and aigsim from the AIGER tools>
# Checks the exit code of avy and avybmc on small AIGER 1.9 models and replays their witnesses with aigsim.
A=$1; T=$2; fail=0
cd "$(dirname "$0")"; W=$(mktemp -d)
check() { # model tool expected_exit_code
  $T/aigtoaig $1.aag $W/$1.aig
  args=""; [ $2 = avybmc ] && args="--depth 10"
  timeout -s KILL 60 $A/$2 $args --cex $W/$1_$2.cex $W/$1.aig > /dev/null 2>&1; rc=$?
  w=""
  if [ $rc = 1 ]; then
    out=$($T/aigsim -c $W/$1.aig $W/$1_$2.cex 2>&1)
    if [ $? = 0 ] && ! echo "$out" | grep -q '\*\*\*'; then w=" witness ok"; else w=" witness does not replay"; rc=bad; fi
  fi
  if [ "$rc" = "$3" ]; then echo "PASS $1 $2$w"; else echo "FAIL $1 $2: exit $rc, expected $3$w"; fail=1; fi
}
for t in avy avybmc; do
  safe=0; [ $t = avybmc ] && safe=2   # avybmc exits 2 when it finds no failure up to the depth
  check c_true $t 1; check d_true_in $t 1; check c_in_pos $t 1; check d_never $t $safe
  check twobad $t $safe; check twobad_out $t $safe
  check dc_latch $t 1; check init1 $t 1; check comb $t $safe
done
rm -rf $W
exit $fail
