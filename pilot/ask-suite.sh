#!/bin/sh
# Generates the small specs and cross-checks the backward engine on them, one process per
# spec in parallel, each under a 280-second limit. Usage: ask-suite.sh OUTDIR [ask-check flags]
set -e
d=$1; shift
mkdir -p "$d"
g() { python3 pilot/rec.py "$@"; }
g gr 5 2 "$d/gr5.spec"; g gr 6 2 "$d/gr6.spec"; g gr 8 2 "$d/gr8.spec"
g gr 7 2 "$d/gr7o.spec" odd; g gr 8 2 "$d/gr8o.spec" odd
g ft 2 2 "$d/ft2.spec"; g ft 4 2 "$d/ft4f.spec" fixed
g adv 2 2 "$d/adv2.spec"; g mesh 3 2 "$d/mesh3.spec"
g apart 2 2 "$d/apart2o.spec" odd; g chain 3 2 "$d/chain3.spec"; g chain 2 2 "$d/chain2o.spec" odd
g clique 4 2 "$d/clique4.spec"; g backup 4 2 "$d/backup4.spec"
for k in id inc reset diamond fanin corr; do g syn 2 1 "$d/syn-$k.spec" $k 3; done
cp pilot/specs/*.spec "$d/"
for f in "$d"/*.spec; do
    timeout 280 python3 pilot/ask-check.py "$@" "$f" > "$f.check" 2>&1 &
done
wait
for f in "$d"/*.spec; do echo "$(basename "$f"): $(grep -v '^checked' "$f.check" | tr '\n' ' ')"; done
