# Ports on against ports off: where the extra time goes (2026-12-09)

Profiles of `core/simp` and `core/grind` (lean-bench) with every port on and with
`SLEAN_RUST=none`, on the same slean build (`perf record -F 1999 -g`, then
`perf report --no-children -n --sort symbol`), and the `cargo xtask perf` runs of the import
slots change (spec 016 FR26).

- `{simp,grind}-{on,none}.tsv`: samples per symbol, one line each (`samples<TAB>symbol`). A
  symbol's delta between the two files is the time it gained or lost with ports on; ported
  functions appear only in `-on`, their compiled counterparts only in `-none`. Totals: simp
  32,142 on against 32,710 off (equal time; its +13% instructions run at a higher IPC), grind
  24,845 against 22,811 (+8.9%).
- `perf-slots-before.json`, `perf-slots-after.json`, `perf-ports-none.json`: `cargo xtask perf
  --filter typeclass-grh --filter core/simp --filter core/grind --mode elab --slean-only --runs 1`
  before the slots, after them (static marking), and with `SLEAN_RUST=none`.

perf/OPPORTUNITIES.md's rows for these symbols cite these tables.
