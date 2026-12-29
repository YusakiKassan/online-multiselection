#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || -e "$1" || -L "$1" ]]; then
    echo 'Supply a new output CSV path.' >&2
    exit 2
fi
root=$(cd -- "$(dirname -- "$0")" && pwd)
cpu=${CPU:-$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -DNDEBUG -march=native "$root/forest/bench.cpp" -o "$work/bench"
taskset -c "$cpu" "$work/bench" > "$work/new.csv"
python3 -B "$root/analyze.py" --forest "$work/new.csv"
taskset -c "$cpu" "$work/bench" stress
set -C
cat "$work/new.csv" > "$1"
