#!/usr/bin/env bash
# Compares sym-all answers on the re-translated panels with the stored host answers
# (results/from-ec2-20261128T033150Z/remote/tr2), at budgets none, 0, 1, and reports
# witnesses checked and total time. Usage: regress2.sh <panel sizes...> (default 11 18 64).
cd /repos/workspaces/symbolic-relational-algebra/hybrid-search
T=results/from-ec2-20261128T033150Z/remote/tr2
P=engine/target/release/examples/pilot
bad=0
for n in ${@:-11 18 64}; do
  for m in bte-all bte hijack-as-is hijack-hardened bte-var hijack-as-is-var hijack-hardened-var; do
    f=$T/specs/a$n-$m.spec
    [ -f "$f" ] || continue
    for k in "" 0 1; do
      ref=$(grep -o 'answers=[01]*' $T/eng-new-a$n-$m-k$k.out)
      [ -z "$ref" ] && { echo "a$n $m k=$k: no reference (timed out on the host)"; continue; }
      r=$( (ulimit -v 10000000; timeout 300 $P file:$f 0 0 0 sym-all $k) 2>&1)
      got=$(echo "$r" | grep -o 'answers=[01]*')
      st=$(echo "$r" | grep -o 'total_ms=[0-9.]*\|witnesses_ok=[0-9]*\|unsettled=[0-9]*' | tr '\n' ' ')
      if [ "$got" = "$ref" ]; then echo "a$n $m k=$k: equal $st"; else echo "a$n $m k=$k: DIFFERENT $st $(echo "$r" | grep -m1 -o 'panicked.*' | cut -c1-160)"; bad=1; fi
    done
  done
done
exit $bad
