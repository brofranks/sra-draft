#!/bin/bash
# Sweeps the synthetic families (rec.py syn) in depth at key width 4 and in key width at
# depth 8, running the backward engine (steps from HYBRID_ASK, default pin,care,need,wide)
# and the forward engine on each spec, budget none, 60 seconds each.
# Usage: syn-sweep.sh OUTDIR > OUT.tsv
d=$1
mkdir -p "$d"
B=engine/target/release/examples
export HYBRID_ASK=${HYBRID_ASK:-pin,care,need,wide}
printf 'family\tdepth\twidth\tengine\tquery\tcount\thash\tms\tstats\n'
run() {
    local k=$1 n=$2 w=$3 f="$d/$1-$2-$3.spec"
    python3 pilot/rec.py syn "$n" 1 "$f" "$k" "$w"
    for e in ask fwd; do
        if [ $e = ask ]; then cmd=("$B/ask" "$f" none); else cmd=("$B/rec" "$f" project none); fi
        out=$(timeout 60 "${cmd[@]}") || echo -e "$k\t$n\t$w\t$e\t-\t-\t-\ttimeout\t-"
        grep -v '^#' <<<"$out" | awk -F'\t' -v p="$k\t$n\t$w\t$e" '{print p"\t"$1"\t"$5"\t"$6"\t"$7"\t"$8}'
    done
}
for k in id inc reset diamond fanin corr; do
    for n in 2 4 8 16 32 64; do run $k $n 4; done
    for w in 3 6 8 12 16; do run $k 8 $w; done
done
