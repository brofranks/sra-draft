#!/bin/bash
# lines.sh NAME PLAN [CAP]: runs every line of PLAN in its own process (steps of the
# backward engine from HYBRID_ASK) into results/NAME/partN.tsv.
n=$1; plan=$2; cap=${3:-60}
mkdir -p results/$n
i=0
grep -v '^#' "$plan" | grep . | while read -r line; do
    i=$((i+1))
    echo "$line" > results/$n/plan$i
    timeout 285 python3 pilot/rec_bench.py results/$n/part$i.tsv results/$n/plan$i $cap > results/$n/log$i 2>&1 &
done
wait
sleep 1
while pgrep -f "rec_bench.py results/$n/" > /dev/null; do sleep 2; done
cat results/$n/log*
