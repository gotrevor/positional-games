# qubic: solver and certificate replays

The solver that found the Qubic (4 × 4 × 4 tic-tac-toe) certificates checked in Lean by
`Qubic.x_wins_any_first_move`.  Write-up: [docs/notes/qubic.md](../../docs/notes/qubic.md).

- `src/`: depth-first proof-number search over positions canonicalized under the 192 symmetries
  (`sym.rs`), with immediate wins, forced blocks, continuous-threat search and O's pairing rule
  (`board.rs`) as static evaluation.
- `tools/check_cert.c`, `tools/check_cert.py`: independent replays of a certificate.
- `tools/compress_all.sh`: strategic certificates (`docs/strategic-format.md`) from a split run.
- `tests/`: pytest suite (`./qubic test`; `QUBIC_SLOW=1` for the long ones).

```
cargo build --release
./qubic info                          # 76 lines, group 192, orbits 16 + 48
./qubic solve 0,1,3,7                 # Allis's hard subtree <0,3;1,7>
./qubic solve 1 --split --threads 8   # the 4-line opening: X opens on cell 1
```

Cell numbering is Patashnik's: cell = 16 * layer + 4 * row + column.
