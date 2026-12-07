#!/usr/bin/env bash
# Build the Qubic proof: regenerate the certificate modules from data/qubic-certs.tar.gz, then
# build at most $JOBS certificate modules at a time (each takes up to ~2.5 GB and ~1 min).
# Usage: scripts/build-qubic.sh        (JOBS=3 by default)
set -euo pipefail
if ((BASH_VERSINFO[0] < 4)); then echo "needs bash >= 4" >&2; exit 2; fi
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
jobs=${JOBS:-3}
cd "$here"
scripts/qubic-certs2lean.py
lake build PositionalGames Results.Qubic.Group
mapfile -t mods < <(ls Results/Qubic/Gen/*Child*.lean | sed -e 's/\.lean$//' -e 's#/#.#g')
for ((i = 0; i < ${#mods[@]}; i += jobs)); do
  lake build "${mods[@]:i:jobs}"
done
lake build ResultsQubic
