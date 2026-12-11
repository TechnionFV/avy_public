#!/bin/bash
# Usage: run.sh <dir with avybmc> <dir with aigtoaig and aigsim from the AIGER tools>
# Checks that avybmc finds the failure of each model and that its witness replays with aigsim.
A=$1; T=$2; fail=0
cd "$(dirname "$0")"; W=$(mktemp -d)
for m in init_fail step1_fail; do
  $T/aigtoaig $m.aag $W/$m.aig
  for o in --opt-bmc=true --opt-bmc=false; do
    timeout -s KILL 60 $A/avybmc $o --depth 5 --cex $W/$m.cex $W/$m.aig > /dev/null 2>&1; rc=$?
    if [ $rc = 1 ] && $T/aigsim -c $W/$m.aig $W/$m.cex > $W/sim.txt 2>&1 && ! grep -q '\*\*\*' $W/sim.txt; then
      echo "PASS $m $o"
    else
      echo "FAIL $m $o: exit $rc"; fail=1
    fi
  done
done
rm -rf $W
exit $fail
