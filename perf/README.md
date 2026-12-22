# Performance

slean against the reference Lean v4.36.0 on the oracle's items, measured with `cargo xtask perf`: retired user-space instructions (`perf stat -e instructions:u`, summed over all threads) and wall time, one process at a time, the two sides alternating round after round, best of N rounds, with the reference toolchain's `lib/lean` read into the page cache before every measured process. A side is measured on an item only if the oracle accepts its result there (slean passes the item, the reference meets the item's own expectation); a dash means it was not measured, for the reason in the notes. Ratios are slean / Lean: below 1 is faster.

No results are committed: the Dec 8 runs this page showed were deleted with the other Phase 1 dumps (Dec 16). The next `cargo xtask perf` run writes `perf/results/<date>-<commit>.json` and rewrites this page, with the spec coverage and the unsafe code per crate.
