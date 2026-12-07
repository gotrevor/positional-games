#!/usr/bin/env bash
# Check every exported child certificate of a split run whose root is X at cell 1 (or $2).
# Usage: tools/check_children.sh LOGFILE [X_CELL]
set -euo pipefail
log=$1; xcell=${2:-1}
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
grep ' exported ' "$log" | while read -r _ i _ n _ _ path; do
  o=$(grep "^child $i XWIN" "$log" | sed -E 's/.* o=0x([0-9a-f]+).*/\1/')
  ocell=$(python3 -c "print((int('$o',16)).bit_length()-1)")
  printf 'child %s (X %s, O %s): ' "$i" "$xcell" "$ocell"
  "$here/check_cert" "$path" "$xcell,$ocell" | tail -1
done
