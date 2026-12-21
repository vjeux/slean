# Adversarial Soundness Corpus (spec 014 FR1, FR15, FR20, FR31, FR41, FR42)

Permanent, self-contained adversarial soundness and `.olean` compatibility corpus
exercising both the `lean` bridge path (`tests/soundness/lean/`) and the
standalone export path (`tests/soundness/ndjson/`).

Run with:

```sh
cargo xtask oracle soundness-corpus --slean <slean-toolchain-dir> --stock <stock-lean-dir>
```

Continuous adversarial differential fuzz generators:

```sh
cargo xtask oracle soundness-fuzz --slean <slean-toolchain-dir> --stock <stock-lean-dir>
```

## Optional `.lean` header directives

- `-- min-lean: X.Y.Z`: skip when the reference Lean version is older than `X.Y.Z`.
- `-- repeat: N`: run `slean` `N` times with fresh environments (for race/speculation repros).
- `-- check-output`: compare full stdout/stderr (beyond exit code and `#print axioms`) against stock.
- `-- skip-leanchecker`: skip official `leanchecker` `.olean` replay (for files that only run `#eval` meta probes).

## Attribution

`ndjson/conformance.tar.zst` contains the stock-aligned vectors from
`lean4-kernel-conformance` (Apache License 2.0; see `ndjson/LICENSE`).
