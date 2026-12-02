#!/usr/bin/env bash
# Host-side memory guard for spot runs: kills the largest benchmark process (pilot, python, or
# smt) once its resident memory exceeds 52 GB, so one runaway engine cannot take down the host
# and every other job with it. Run it on the host in its own tmux session:
#
#   tmux new -d -s memguard 'bash /repos/.hybrid/memguard.sh'
#
# after copying it to /repos/.hybrid/. Kills are logged under results/remote/memguard.log.
while true; do
  ps -eo pid=,rss=,comm= --sort=-rss | awk '$3 ~ /pilot|python|smt/ && $2 > 52*1024*1024 {print $1; exit}' | while read -r p; do
    echo "$(date -u +%FT%TZ) killing $p" >> /repos/workspaces/symbolic-relational-algebra/hybrid-search/results/remote/memguard.log
    kill -9 "$p"
  done
  sleep 5
done
