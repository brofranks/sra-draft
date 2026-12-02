#!/usr/bin/env bash
# Step 1 baselines: the search engine against forward enumeration and the Z3 encoding, on
# synthetic families (one query each) and on a translated spec (all queries at once). One fresh
# process per run, 60 s timeout, 4 GB cap. Usage: baselines.sh <out> [spec]
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
bin=$here/engine/target/release/examples/pilot
py=$here/.venv/bin/python3
out=$1
spec=${2:-$here/specs/i2-a18f-8_8_8_0_24.spec}
mkdir -p "$out"
cat /proc/loadavg > "$out/loadavg-start"
run() {
  local line
  line=$( (ulimit -v 4000000; /usr/bin/time -f "maxrss_kb=%M" timeout 60 "$@") 2>&1 | tr '\n' ' ')
  echo "args=${*#$here/} $line" | tee -a "$out/results.txt"
}
one() {  # family size bits budget: every engine on one synthetic case
  DUMP=$out/case.spec run "$bin" $1 $2 $3 1 bits-env-first $4
  for e in bits fwd; do run "$bin" $1 $2 $3 1 $e $4; done
  run "$py" "$here/baselines/smt.py" "$out/case.spec"
}
for k in 1 2 3 4 5 6; do one hop 32 32 $k; done
for k in 1 2 3 4 5; do one fat 6 64 $k; one fat 8 64 $k; done
for f in gr gr-leak; do for b in 8 16 24 32; do one $f 64 $b ""; done; done
for k in 1 2 3 4 5 6 7 8; do
  for e in fwd-all bits-all; do run "$bin" "file:$spec" 0 0 0 $e $k; done
  run "$py" "$here/baselines/smt.py" "$spec" all $k
done
cat /proc/loadavg > "$out/loadavg-end"
