#!/bin/bash
# round.sh NAME PLAN [CAP]: runs each family of PLAN in its own process, backward steps from
# HYBRID_ASK, into results/NAME/{gr,ft,gro}.tsv.
n=$1; plan=$2; cap=${3:-100}
mkdir -p results/$n
i=0
for fam in 'gr 8 - ' 'ft 2 - ' 'gr 8 odd '; do
    i=$((i+1))
    grep "^$fam" "$plan" > results/$n/plan$i
    timeout 285 python3 pilot/rec_bench.py results/$n/part$i.tsv results/$n/plan$i $cap > results/$n/log$i 2>&1 &
done
wait
cat results/$n/log*
