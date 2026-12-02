#!/usr/bin/env bash
# Answers of the lifted engines against a stored all-queries result file.
# Usage: sym-check.sh <results.txt> <spec> <budget> <line-pattern> <engine>..
# Prints each engine's time, BDD nodes, searched count, and whether its answer string equals the
# first stored line containing <line-pattern> (T on timeout, 120 s). PILOT overrides the binary.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
bin=${PILOT:-$here/engine/target/release/examples/pilot}
results=$1 spec=$2 k=$3 pattern=$4
shift 4
want=$(grep -F -- "$pattern" "$results" | grep -o "answers=[01]*" | head -n 1)
for e in "$@"; do
  out=$(timeout 120 "$bin" "file:$spec" 0 0 0 "$e" "$k" 2>&1)
  got=$(echo "$out" | grep -o 'answers=[01]*')
  verdict=T
  if [ -n "$got" ]; then
    verdict=DISAGREE
    if [ "$got" = "$want" ]; then verdict=agree; fi
  fi
  stats=$(echo "$out" | grep -o 'total_ms=[0-9.]*\|nodes=[0-9]*\|searched=[0-9]*\|diverging=[^ ]*' | paste -sd' ')
  echo "$(basename "$spec") k=$k $e: $stats $verdict"
done
