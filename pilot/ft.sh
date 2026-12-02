#!/usr/bin/env bash
# Fat-tree fault tolerance sweep: `gen` specs (sp, vf) answered by bits-all, fwd-all, and smt-all.
# Usage: ft.sh <out> <bindir>. SMT runs for budgets up to 4; every run has a 300 s cap.
set -u
out=$1; bin=$2; mkdir -p "$out"; cat /proc/loadavg > "$out/loadavg-start"
run() { echo "$1 $(timeout 300 /usr/bin/time -f maxrss_kb=%M "${@:2}" 2>&1 | grep -v '^searched=' | tr '\n' ' ' | sed 's/file=[^ ]* //')"; }
for f in 4 6 8; do for p in sp vf; do
  spec=$out/fat$f-$p.spec; "$bin/gen" fat:$f 64 $p "$spec" >> "$out/specs.txt"
  for k in 1 2 3 4 5 6; do
    run "fat=$f p=$p k=$k" "$bin/pilot" "file:$spec" 0 0 0 bits-all $k
    run "fat=$f p=$p k=$k" "$bin/pilot" "file:$spec" 0 0 0 fwd-all $k
    if [ $k -le 4 ]; then
      run "fat=$f p=$p k=$k" .venv/bin/python3 baselines/smt.py "$spec" all $k
    fi
  done
done; done > "$out/results.txt"
cat /proc/loadavg > "$out/loadavg-end"
