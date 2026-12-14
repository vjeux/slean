# Qualification tools

The release page tree and its evidence are separate. Run these commands from the book root. Build the tools with their checked-in Cargo locks; install dependencies before using `--offline`. The browser tools use the same matching Chrome for Testing and ChromeDriver binaries under `.book-qa/` as [frame capture](../frame-capture/README.md).

- `referee/qa-batch` runs a bounded number of real chapter checks. `candidate` captures the initial figures, `release` checks the completed files with normal, scriptless and opaque navigation, and `browser` checks reader interactions and captures the regular PNGs. A manifest change or a failed subprocess fails the batch. It does not publish or issue a visual verdict.
- `referee/storage-poses` captures every changed position of the Chapter 8 and 9 controls. Its `ink` binary also measures the label-to-connector clearance in Figure 7.12 and the label-to-box margin in Figure 9.6. `referee/scriptless` separately inspects the physical opening and glossary with JavaScript disabled **before** loading the page.
- `referee/kernel-ink` checks the actual painted glyphs in Figures 6.1 and 6.18 at both widths and themes. From the book root run `cargo run --locked --offline --manifest-path book-tools/qualification/referee/kernel-ink/Cargo.toml -- review`. The argument names a fresh output directory under `book-site-qa/`; the tool keeps the unaltered screenshots and reports any overlap or clearance under four pixels. It checks the page hashes before opening them.
- `referee/loupe` combines the four original screenshot modes of one subject for inspection. A group is not a substitute for inspection of fine detail at full size. `sign-views` requires the release fingerprint, the explicitly viewed subjects, observations, a passing browser report and matching original capture hashes.
- `referee/record` encodes an explicit editorial decision for an exact source snapshot. It does not decide whether a chapter passes. `figure-descriptors` extracts the author's caption and figure kind; an already reviewed presentation descriptor may be more specific. `referee/term-registry` applies an explicit reviewed set of glossary entries and does not silently drop earlier entries.
- `referee/lake-trace` runs the Chapter 9 comparison in fresh, dependency-free packages with stock Lean v4.36.0. It uses four valid proofs and both ordinary and wide imports. The reported hashes distinguish the import edge, the direct dependent and its root.
- [`examples/`](examples/) contains the stock compiler examples and the normal, typed storage examples. `BookName.lean` writes an ordinary `Nat.add` and should run in a fresh scratch directory. The compaction examples only load values they have saved themselves.

For example, build `book-tools/frame-capture` and `book-tools/browser-qa` first, then:

```text
cargo run --locked --offline --manifest-path book-tools/site/Cargo.toml -- candidate
cargo run --locked --offline --manifest-path book-tools/qualification/referee/qa-batch/Cargo.toml -- candidate 4
cargo run --locked --offline --manifest-path book-tools/site/Cargo.toml -- build
cargo run --locked --offline --manifest-path book-tools/site/Cargo.toml -- check
cargo run --locked --offline --manifest-path book-tools/qualification/referee/qa-batch/Cargo.toml -- release 4
cargo run --locked --offline --manifest-path book-tools/qualification/referee/qa-batch/Cargo.toml -- browser 4
```

Auxiliary views, changed poses and personal visual review are additional, required gates for publication. A build or an automated pass alone is not a publication receipt.
