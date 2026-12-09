#!/bin/sh
# Checks what a warm table may be reused for. Usage: contract.sh OUTDIR
#   lists proved for the old network are refused after an edit; lists proved again rebuild
#   the table when they changed and keep it when they did not, and the answers equal a
#   table without lists; an edit that moves an edge's source is refused.
K=bits,min,mid,need,prod,reach,bucket
B=engine/target/release/examples/ask
C=pilot/contract
d=$1
mkdir -p "$d"
run() { n=$1; shift; env HYBRID_ASK=$K "$@" > "$d/$n.out" 2> "$d/$n.err"; echo $?; }
say() { if [ "$2" = 1 ]; then echo "$1: OK"; else echo "$1: FAIL"; fi; }
answers() { grep -v '^#' "$1" | grep "	$2	" | cut -f1,4,5,6; }
python3 pilot/candidates.py pilot/specs/loop.spec none "$d/loop.keys" > "$d/cand.txt" 2>&1
python3 pilot/pairs.py pilot/specs/loop.spec none "$d/loop.keys" "$d/loop.pairs" >> "$d/cand.txt" 2>&1
python3 pilot/candidates.py $C/loop-next.spec none "$d/next.keys" --from "$d/loop.keys" >> "$d/cand.txt" 2>&1
python3 pilot/pairs.py $C/loop-next.spec none "$d/next.keys" "$d/next.pairs" --from "$d/loop.pairs" >> "$d/cand.txt" 2>&1
python3 pilot/candidates.py pilot/specs/loop.spec none "$d/same.keys" --from "$d/loop.keys" >> "$d/cand.txt" 2>&1
c=$(run free $B $C/loop-next.spec none)
c=$(run stale-keys HYBRID_KEYS=$d/loop.keys HYBRID_NEXT=$C/loop-next.spec $B pilot/specs/loop.spec none)
say "old key lists refused" $([ "$c" != 0 ] && grep -c 'proved again' "$d/stale-keys.err")
c=$(run stale-pairs HYBRID_KEYS=$d/loop.keys HYBRID_PAIRS=$d/loop.pairs HYBRID_NEXT_KEYS=$d/next.keys HYBRID_NEXT=$C/loop-next.spec $B pilot/specs/loop.spec none)
say "pair lists dropped with the old network" $([ "$c" = 0 ] && grep -c '^# edit.*table=lists' "$d/stale-pairs.out")
c=$(run proved HYBRID_KEYS=$d/loop.keys HYBRID_PAIRS=$d/loop.pairs HYBRID_NEXT_KEYS=$d/next.keys HYBRID_NEXT_PAIRS=$d/next.pairs HYBRID_NEXT=$C/loop-next.spec $B pilot/specs/loop.spec none)
say "new lists rebuild the table" $([ "$c" = 0 ] && grep -c '^# edit.*table=lists' "$d/proved.out")
answers "$d/proved.out" warm > "$d/proved.txt"; answers "$d/free.out" ask > "$d/free.txt"
say "answers under new lists equal answers without lists" $(cmp -s "$d/proved.txt" "$d/free.txt" && [ -s "$d/free.txt" ] && echo 1)
c=$(run same HYBRID_KEYS=$d/loop.keys HYBRID_NEXT_KEYS=$d/same.keys HYBRID_NEXT=pilot/specs/loop.spec $B pilot/specs/loop.spec none)
say "unchanged lists keep the table" $([ "$c" = 0 ] && grep -c '^# edit.*table=kept' "$d/same.out")
c=$(run rewire HYBRID_NEXT=$C/rewire-next.spec $B $C/rewire.spec none)
say "moved edge source refused" $([ "$c" != 0 ] && grep -c 'endpoints' "$d/rewire.err")
