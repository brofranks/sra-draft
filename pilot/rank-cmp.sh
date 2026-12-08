#!/bin/bash
# rank-cmp.sh NAME TOPOLOGY BUDGET...: six queries at three routers, both engines, one process each.
name=$1; topo=$2; shift 2
A=/repos/symbolic-ra/hybrid-approaches/ask; B=/repos/symbolic-ra/hybrid-approaches/base/engine/target/release/examples
d=${OUT:-results/rank-cmp}; mkdir -p $d
$B/gen $topo 100000 sp $d/$name.full > $d/$name.gen
grep -q "^sym" $d/$name.full || { echo "$name not in sym format"; exit 1; }
n=$(grep "^origin" $d/$name.full | wc -w); n=$((n-1))
qs=""; for v in 1 $((n/2)) $((n-1)); do qs="$qs reach:$v len:$v"; done
grep -v "^query" $d/$name.full > $d/$name.spec
for q in $qs; do grep "^query $q " $d/$name.full >> $d/$name.spec; done
python3 $A/pilot/sym2rec.py $d/$name.full $d/$name.rec $qs
for b in "$@"; do
  r=$( (ulimit -v 4000000; /usr/bin/time -f "%e %M" timeout 100 $B/pilot file:$d/$name.spec 0 0 0 sym-project $b 2>&1) | grep -E "^projection=|^[0-9.]+ [0-9]+$|panic" )
  k=$( (ulimit -v 4000000; HYBRID_ASK=bits,min,mid,need,prod,reach,bucket /usr/bin/time -f "%e %M" timeout 100 $A/engine/target/release/examples/ask $d/$name.rec $b 2>&1) | grep -v "^#" )
  rc=$(echo "$r" | grep "^projection" | sed 's/.*query=\([^ ]*\) count=\([^ ]*\).*/\1=\2/' | sort | tr '\n' ' ')
  kc=$(echo "$k" | awk -F'\t' 'NF>5 {print $1"="$5}' | sort | tr '\n' ' ')
  echo "$name routers=$n bits=$(grep -o 'bits=[0-9]*' $d/$name.gen) budget=$b rank[s,kB]=$(echo "$r" | tail -1) key[s,kB]=$(echo "$k" | tail -1) agree=$([ "$rc" = "$kc" ] && [ -n "$rc" ] && echo yes || echo "NO rank:{$rc} key:{$kc}")"
done
