#!/usr/bin/env bash
# Compress every exported child of a split run into strategic/, writing index.tsv rows.
# Usage: tools/compress_all.sh LOGFILE TAG X_CELL      e.g. tools/compress_all.sh runs/open1.log open1 1
set -euo pipefail
log=$1; tag=$2; xcell=$3
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="$here/strategic"; mkdir -p "$out"; idx="$out/index.tsv"
[[ -f $idx ]] || printf 'tag\tchild\tx_cell\to_cell\tentries\n' > "$idx"
grep ' exported ' "$log" | while read -r _ i _ _ _ _ path; do
  o=$(grep "^child $i XWIN" "$log" | sed -E 's/.* o=0x([0-9a-f]+).*/\1/')
  ocell=$(python3 -c "print(int('$o',16).bit_length()-1)")
  f="$out/$tag-child-$(printf %02d "$i").txt"
  "$here/target/release/qubic" compress "$here/$path" "$xcell,$ocell" > "$f" 2>/dev/null
  n=$(wc -l < "$f" | tr -d ' ')
  grep -v -P "^$tag\t$i\t" "$idx" > "$idx.tmp" 2>/dev/null || grep -v "^$tag	$i	" "$idx" > "$idx.tmp" || true
  mv "$idx.tmp" "$idx"; printf '%s\t%s\t%s\t%s\t%s\n' "$tag" "$i" "$xcell" "$ocell" "$n" >> "$idx"
  echo "$tag child $i: $n entries"
done
