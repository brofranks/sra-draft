#!/usr/bin/env bash
# The lifted engines and the SMT baseline on the Internet2 specs with symbolic input communities
# (`translate/communities.py`), then the per-query environment-set report of `sym-sets-all`.
# One fresh process per run, 900 s timeout. Usage: comm.sh <out> <pilot>
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
out=$1 bin=$2
mkdir -p "$out"
cat /proc/loadavg > "$out/loadavg-start"
for f in a11-hijack-as-is a11-hijack-hardened a18-bte a64-bte-115 a229-bte-115; do
  spec=$here/specs/comm/$f.spec
  for e in sym-fwd-all sym-all; do
    line=$( (/usr/bin/time -f "maxrss_kb=%M" timeout 900 "$bin" "file:$spec" 0 0 0 $e) 2>&1 | tr '\n' ' ')
    echo "$f $line"
  done
  line=$( (/usr/bin/time -f "maxrss_kb=%M" timeout 900 "$here/.venv/bin/python3" "$here/baselines/smt.py" "$spec" all) 2>&1 | tr '\n' ' ')
  echo "$f $line"
  "$bin" "file:$spec" 0 0 0 sym-sets-all 2>&1 | grep '^query=' | sed "s/^/$f /" >> "$out/sets.txt"
done | tee "$out/results.txt"
cat /proc/loadavg > "$out/loadavg-end"
