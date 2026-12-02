#!/usr/bin/env bash
# Phase 2 comparison: the same cases on the table baseline and the generic search with the
# environment enumerated or as bits. One fresh process per run, 60 s timeout, 4 GB cap.
set -u
bin=$(dirname "$0")/../engine/target/release/examples/pilot
out=$1
mkdir -p "$out"
cat /proc/loadavg > "$out/loadavg-start"
run() {
  local line
  line=$( (ulimit -v 4000000; /usr/bin/time -f "maxrss_kb=%M" timeout 60 "$bin" "$@") 2>&1 | tr '\n' ' ')
  echo "args=$* $line" | tee -a "$out/results.txt"
}
cases=()
for n in 3 5 7; do cases+=("ring $n $n 1"); done
for n in 8 16 32; do for b in 4 8 12 16 24 32; do cases+=("hop $n $b 1"); done; done
for b in 2 4 8 16 32; do cases+=("fat 4 $b 1"); done
for b in 4 16 64; do cases+=("fat 6 $b 1"); done
for f in gr gr-leak; do for n in 8 16 32 64; do for b in 2 4 8 16 32; do cases+=("$f $n $b 1"); done; done; done
for c in "${cases[@]}"; do
  for e in table enum bits bits-env-first; do
    # The table and enumerated engines materialize 2^bits environments; skip them past 2^12.
    b=$(echo $c | cut -d' ' -f3)
    if [ "${e#bits}" = "$e" ] && [ "$b" -gt 12 ]; then continue; fi
    run $c $e
  done
done
cat /proc/loadavg > "$out/loadavg-end"
