#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi

# Dag alone imports only the first part of the project.
lake build Dag.Stage3
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
