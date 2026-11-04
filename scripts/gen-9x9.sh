#!/usr/bin/env bash
# Fetch the published 9 × 9 certificate (release 9x9-certs of gotrevor/snaky-15x15), check
# its hash and SHA256SUMS, and encode it as Results/Data9x9.lean (~264 MB, gitignored).
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
want=1b9a126cf2e5d93423302d214818ae83afb5e2efc9d9da2cb33d9ad93a1bbe29
work="$here/.lake/cert9x9"
mkdir -p "$work"
tar="$work/snaky-9x9-certs.tar"
if [ ! -f "$tar" ]; then
  gh release download 9x9-certs -R gotrevor/snaky-15x15 -p snaky-9x9-certs.tar -D "$work"
fi
got=$(shasum -a 256 "$tar" | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "hash mismatch: $got" >&2; exit 1; }
tar -xf "$tar" -C "$work"
root=$(find "$work" -name snaky-9x9.json | head -1)
(cd "$(dirname "$root")" && shasum -a 256 -c SHA256SUMS >/dev/null)
python3 -I "$here/scripts/encode.py" "$root" "$here/Results/Data9x9.lean" Snaky.Data9x9
