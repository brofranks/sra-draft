#!/usr/bin/env bash
# The lifted engines on every stored all-queries benchmark, against the stored answers of the
# explicit engines, then on the all-links fat trees (beyond the explicit engines' 64 bits), where
# the lifted engines and the SMT baseline are compared with each other.
# Usage: sym-sweep.sh <out> <pilot>
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
out=$1
export PILOT=$2
mkdir -p "$out"
cat /proc/loadavg > "$out/loadavg-start"
check=$here/pilot/sym-check.sh
ft=$here/results/ft-20261125T030850Z
base=$here/results/baselines-20261125T030902Z
{
  for f in 4-sp 4-vf 6-sp 6-vf 8-sp 8-vf; do
    for k in 1 2 3 4 5 6; do
      "$check" "$ft/results.txt" "$ft/fat$f.spec" $k "fat=${f%-*} p=${f#*-} k=$k engine=bits-all" sym-fwd-all sym-all
    done
  done
  for k in 1 2 3 4 5 6 7 8; do
    "$check" "$base/results.txt" "$here/specs/i2-a18f-8_8_8_0_24.spec" $k "bits-all $k " sym-fwd-all sym-all sym-search-all
  done
} | tee "$out/stored.txt"
# All-links fat trees: no stored answers; every engine's answer string is printed for comparison.
for k in 6 8 10 12; do
  for p in sp vf; do
    for b in 1 2 3; do
      spec=$here/specs/wide/fat$k-$p-all.spec
      for e in sym-fwd-all sym-all; do
        line=$( (/usr/bin/time -f "maxrss_kb=%M" timeout 300 "$PILOT" "file:$spec" 0 0 0 $e $b) 2>&1 | tr '\n' ' ')
        echo "fat$k-$p-all k=$b $line"
      done
      if [ $k -le 8 ] && [ $b -le 2 ]; then
        line=$( (/usr/bin/time -f "maxrss_kb=%M" timeout 300 "$here/.venv/bin/python3" "$here/baselines/smt.py" "$spec" all $b) 2>&1 | tr '\n' ' ')
        echo "fat$k-$p-all k=$b $line"
      fi
    done
  done
done | tee "$out/wide.txt"
cat /proc/loadavg > "$out/loadavg-end"
