#!/usr/bin/env bash
# Phase 1 baseline sweep: one fresh process per case, 60 s timeout, 4 GB address-space cap.
set -u
bin=$(dirname "$0")/../engine/target/release/examples/pilot
out=$1
mkdir -p "$out"
cat /proc/loadavg > "$out/loadavg-start"
run() {
  local line
  line=$( (ulimit -v 4000000; /usr/bin/time -f "maxrss_kb=%M" timeout 60 "$bin" "$@") 2>&1 | tr '\n' ' ')
  echo "args=$* status=${PIPESTATUS[0]} $line" | tee -a "$out/results.txt"
}
for n in 2 3 4 5 6 7; do run ring $n $n 1; done
for n in 8 16 32; do for b in 2 4 6 8 10 12; do run hop $n $b 1; done; done
for b in 1 2 3 4 6 8; do run fat 4 $b 1; done
for f in gr gr-leak; do for n in 6 8 16 32; do for b in 1 2 4 6 8 10; do run $f $n $b 1; done; done; done
cat /proc/loadavg > "$out/loadavg-end"
