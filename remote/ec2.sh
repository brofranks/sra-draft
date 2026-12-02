#!/usr/bin/env bash
# Local side of running hybrid-search on an EC2 spot host (profile agent-hybrid, reached over
# tailcat after `spotctl ssh`). Follows design/ec2-spot-benchmarking-workflow-2026-09-16.md.
#
#   ec2.sh push              sync sources up (same absolute paths on both sides)
#   ec2.sh provision         (re)create the container, the Python venv, and the release build
#   ec2.sh run <name> <cmd>  run <cmd> in the container under tmux session <name>, detached;
#                            its log and exit status land in results/remote/<name>.{log,status}
#   ec2.sh probe <name>      one round trip: DONE <status>, RUNNING, or NORUNNER
#   ec2.sh stop <name>       stop job <name>: its script and children inside the container, then
#                            its tmux session (killing only the session leaves the script running
#                            in the container, since docker exec does not forward the hangup)
#   ec2.sh pull              copy results/ back into results/from-ec2-<utc>/
#   ec2.sh ssh <cmd>         run a command on the host
#
# HYBRID_EC2_HOST selects the host (default ec2spot-agent-hybrid). Nothing is deleted on either
# side; results written on the host stay there until pulled.
# HS selects the absolute source and build path beneath /repos on both sides.
set -euo pipefail

HOST=${HYBRID_EC2_HOST:-ec2spot-agent-hybrid}
HS=${HS:-/repos/workspaces/symbolic-relational-algebra/hybrid-search}
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
IMAGE=sra-ec2-smoke:2026-09-14
NAME=hybrid

# The mounted key is world-readable and read-only, which ssh refuses; copy it to a private
# temporary file for the lifetime of this invocation only.
KEYDIR=$(mktemp -d)
trap 'rm -rf "$KEYDIR"' EXIT
install -m 600 /run/secrets/ec2spot "$KEYDIR/key"
SSH=(ssh -i "$KEYDIR/key" -o IdentitiesOnly=yes -o BatchMode=yes -o ConnectTimeout=20)

action=${1:?"usage: ec2.sh push|provision|run|probe|pull|ssh ..."}
shift || true

case $action in
ssh)
    exec "${SSH[@]}" "$HOST" "$@"
    ;;
push)
    # Sources only: build output, the local aarch64 venv, and local results never cross.
    # --update keeps files that are newer on the host, such as specs translated there.
    rsync -aRu --no-owner --no-group -e "${SSH[*]}" \
        --exclude='.git' --exclude='target*/' --exclude='.venv/' --exclude='results/' --exclude='__pycache__/' \
        "/repos/./${HS#/repos/}" \
        /repos/./symbolic-bgp/main/src \
        /repos/./symbolic-bgp/main/benchmarks/internet2_as_path \
        /repos/./workspaces/symrib/experiments/change-zone/artifacts/cohorts/native-re1-current-20260724-r2/inputs/baseline \
        "$HOST:/repos/"
    ;;
provision)
    "${SSH[@]}" "$HOST" bash -s <<EOF
set -euo pipefail
mkdir -p /repos/.hybrid $HS/results/remote
docker ps -aq -f "name=^$NAME\\\$" | xargs -r docker rm -f >/dev/null
docker run -d --name $NAME -v /repos:/repos --user 1000:1000 --security-opt label=disable \\
    -w $HS -e CARGO_HOME=/repos/.sra-ec2-cache/cargo -e RUSTUP_HOME=/repos/.sra-ec2-cache/rustup \\
    -e PATH=/repos/.sra-ec2-cache/cargo/bin:/usr/local/bin:/usr/bin:/bin \\
    -e CARGO_TARGET_DIR=$HS/engine/target \\
    -e PYTHONPATH=/repos/symbolic-bgp/main/src \\
    --entrypoint sleep $IMAGE infinity >/dev/null
docker exec $NAME bash -c '
set -euo pipefail
[ -x /repos/.hybrid/venv/bin/python3 ] || python3 -m venv /repos/.hybrid/venv
/repos/.hybrid/venv/bin/pip install -q z3-solver==4.16.0.0 automata-lib==9.2.0 cached_method==0.1.0 frozendict==2.5.1 networkx==3.7 typing_extensions==4.16.0
cd engine && cargo build --release --examples 2>&1 | tail -1
rustc -V; /repos/.hybrid/venv/bin/python3 -V; nproc; free -g | sed -n "1,2p"'
EOF
    ;;
run)
    # The command travels as a script on stdin, so it is quoted by no shell on the way.
    name=${1:?run needs a name}
    shift
    R=$HS/results/remote
    printf '%s\n' "$*" | "${SSH[@]}" "$HOST" "mkdir -p $R && cat > $R/$name.sh"
    "${SSH[@]}" "$HOST" "tmux kill-session -t $name 2>/dev/null; rm -f $R/$name.status; \
        tmux new -d -s $name 'docker exec -w $HS $NAME bash $R/$name.sh > $R/$name.log 2>&1; echo \$? > $R/$name.status'"
    echo "started $name on $HOST"
    ;;
stop)
    # Kill every process in the job script's session inside the container: `timeout` gives its
    # command a process group of its own but keeps the session, so the session is the whole
    # job. The script is found by pgrep run directly through docker exec, never inside a shell
    # whose own command line would contain the pattern.
    name=${1:?stop needs a name}
    "${SSH[@]}" "$HOST" "for p in \$(docker exec $NAME pgrep -f results/remote/$name.sh); do \
        sid=\$(docker exec $NAME ps -o sid= -p \$p | tr -d ' '); \
        [ -n \"\$sid\" ] && docker exec $NAME pkill -TERM -s \$sid; done; \
        tmux kill-session -t $name 2>/dev/null; true"
    ;;
probe)
    # The answer is printed, so a dead connection (no output) is distinct from "not done".
    name=${1:?probe needs a name}
    "${SSH[@]}" "$HOST" "if [ -f $HS/results/remote/$name.status ]; then echo DONE \$(cat $HS/results/remote/$name.status); \
        elif tmux has-session -t $name 2>/dev/null; then echo RUNNING; else echo NORUNNER; fi" 2>/dev/null | tr -d '\r' | tail -1
    ;;
pull)
    mkdir -p "$HS/results/from-ec2-$STAMP"
    rsync -a --no-owner --no-group -e "${SSH[*]}" "$HOST:$HS/results/" "$HS/results/from-ec2-$STAMP/"
    echo "pulled into results/from-ec2-$STAMP"
    ;;
*)
    echo "unknown action: $action" >&2
    exit 2
    ;;
esac
