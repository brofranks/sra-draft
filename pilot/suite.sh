#!/usr/bin/env bash
# Fault-tolerance suite with every link failable: `gen` specs on fat trees, Topology Zoo graphs,
# and random graphs, answered by sym-all at budgets 0 to 3 and compared with the graph oracle
# (baselines/graph.py, on the topology `gen` writes beside each spec, 60 s cap). Prints per
# case the agreement, the queries an exact question decided (any `e` or `E` in `how`) against
# all queries, the exact questions asked (every `e` and `E`), the stage times, the peak store
# nodes, and the peak resident memory.
# Usage: suite.sh <out> [topology...] (default: the list below). Runs are capped at 300 s
# and 2 GB of address space.
set -u
cd /repos/workspaces/symbolic-relational-algebra/hybrid-search
out=$1; shift; mkdir -p "$out"
B=engine/target/release/examples
Z=/repos/KATch/master/apkeep/apk
tops=${@:-fat:4 fat:6 fat:8 zoo:$Z/Itnet_topo.apk zoo:$Z/Aarnet_topo.apk zoo:$Z/Funet_topo.apk zoo:$Z/Grnet_topo.apk zoo:$Z/Iris_topo.apk zoo:$Z/Garr201108_topo.apk zoo:$Z/Sinet_topo.apk zoo:$Z/VtlWavenet2011_topo.apk zoo:$Z/Ion_topo.apk zoo:$Z/Cogentco_topo.apk rand:20:10:1 rand:50:25:2 rand:100:50:3}
cat /proc/loadavg > "$out/loadavg-start"
for t in $tops; do
  for p in sp vf; do
    [ $p = vf ] && [ "${t%%:*}" != fat ] && continue
    name=$(basename "${t//:/-}" .apk)-$p
    spec=$out/$name.spec
    $B/gen "$t" 100000 $p "$spec" > /dev/null
    for k in 0 1 2 3; do
      o=$(timeout 60 python3 -I baselines/graph.py "$spec" $k 2>&1 | grep -o 'envs=[0-9]* ms=[0-9]* answers=[01]*')
      r=$( (ulimit -v 2000000; timeout 300 /usr/bin/time -f maxrss_kb=%M $B/pilot "file:$spec" 0 0 0 sym-all $k) 2>&1)
      got=$(echo "$r" | grep -o 'answers=[01]*')
      want=$(echo "$o" | grep -o 'answers=[01]*')
      if [ -z "$got" ]; then verdict=FAILED; elif [ -z "$want" ]; then verdict=no-oracle; elif [ "$got" = "$want" ]; then verdict=agree; else verdict=DIFFER; fi
      how=$(echo "$r" | grep -o '^how=.*' | cut -c5-)
      rows=$(echo "$how" | tr ',' '\n' | grep -c .)
      exact=$(echo "$how" | tr ',' '\n' | grep -c '[eE]')
      asked=$(echo "$how" | tr ',' '\n' | grep -o '[eE][0-9]*' | awk '{n = substr($0, 2); s += (n == "" ? 1 : n)} END {print s + 0}')
      echo "$name k=$k $verdict exact_rows=$exact/$rows exact_asked=$asked $(echo "$r" | grep -o 'stages_ms=[^ ]*\|total_ms=[0-9.]*\|peak=[0-9]*\|maxrss_kb=[0-9]*\|panicked.*' | cut -c1-120 | tr '\n' ' ')oracle_$(echo "$o" | grep -o 'envs=[0-9]*')"
      # A larger budget only adds environments.
      [ $verdict = FAILED ] && break
    done
  done
done | tee "$out/results.txt"
cat /proc/loadavg > "$out/loadavg-end"
