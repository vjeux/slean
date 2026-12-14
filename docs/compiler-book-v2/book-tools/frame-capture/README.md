# Book frame capture

This Rust tool checks the rendered manuscript against the Markdown renderer’s independent source oracle. It captures the **initial diagram**, not screenshots or solutions to exercises. Interactive scenarios and visual review belong to `browser-qa`.

Run from the book root, after the site assembler has emitted its candidate or release manifest:

```
cargo run --offline --locked --manifest-path book-tools/frame-capture/Cargo.toml -- --root . --chapter 03-environment --candidate
cargo run --offline --locked --manifest-path book-tools/frame-capture/Cargo.toml -- --root . --chapter 03-environment --release
```

`--chapter` accepts the chapter ID or number (including `0`); there is no implicit whole-book mode. A chapter not in the manifest is an error, not something the tool waits for. `BOOK_CHROME_CACHE` defaults to `.book-qa` inside `--root` (the v2 book's own directory); it must contain matching `chrome-linux64/chrome`, `chromedriver-linux64/chromedriver`, and the runtime libraries in `libroot/usr/lib64`. The binaries and cache are read-only. The driver uses a private disposable browser profile and local loopback connection with Chromium's sandbox enabled; it does not install anything, launch an HTTP site, or contact citation URLs.

| Input/output | Candidate | Release |
|---|---|---|
| Manifest (override `--manifest`) | `book-tools/.build/candidate-manifest.json` | `book-tools/.build/manifest.json` |
| Browser site directory (override `--site`) | `book-tools/.build/candidate/` | `book-site/` |
| Source goldens | `book-tools/.build/fragments/<chapter-id>/<slug>.expected.json` | same |
| Figure declarations | `book-tools/figures/<chapter-id>/captions.json` (`format`, `max_controls`) | capture receipt + manifest `figure_sources` |
| Frames directory (override `--frames-out`) | **writes** `book-tools/figures/<chapter-id>/first-frames/` after successful capture of the whole chapter | **reads only** that directory |
| Evidence directory (override `--out`) | `book-tools/.build/evidence/candidate/<chapter-id>/` | `book-tools/.build/evidence/release/<chapter-id>/` |

For **Chapter 1**, candidate mode requires an explicit `--frames-out`. To test a candidate without changing accepted frames, use a new directory, e.g. `--frames-out book-tools/.build/test-frames/01-objects`; point the assembler at the real frames only when regeneration has been authorized. An override is the actual directory, not a parent under which the tool appends a chapter ID. Do not share a frames/evidence directory between concurrent runs.

### What a successful run means

- Before loading the site and again before saving, it checks the manifest stage, routes, file-inventory fingerprint, selected physical HTML SHA-256 and byte lengths, manuscript SHA-256, and oracle source/path. For renamed source directories, the approved chapter's `source_dir` is used. Chapter IDs, slugs and figure IDs are validated before use in paths.
- At 1440 and 390 CSS pixels in a real headless Chromium, it compares each authored block's exact `textContent` (including fence whitespace), structural path, per-figure association, code language, inline marks and link attributes including `data-citation`. It also checks table dimensions, list starts, horizontal rules, and nested formatting of link labels. Only diagram internals/reader UI and the reader's known code/table wrappers are excluded. `__BOOK_ROOT__` *in expected hrefs* becomes `../` on a physical nested folio and the empty prefix on the root alias and its in-document archive. Authored text and code are never token-substituted by the verifier.
- A candidate must mount every listed factory and produce a real, visible SVG, not an unenhanced fallback. Static figures need no model state. Interactive figures must expose nonempty JSON model state; the control allowance is per figure and **can be zero** for a direct-manipulation plate. The browser prefers reduced motion, freezes animation playback at the start, and waits for fonts and two animation frames. The exported data is inert HTML/SVG in the chapter's palette—not a rasterized screenshot, computed colors, or a forced `prefers-reduced-motion` rule.
- Each frame gets unique local IDs and ID references. The exporter removes interaction hooks, rejects active/unknown markup, nonlocal assets and dangling references, and collects dynamically injected component CSS into per-figure, per-viewport scopes. Author CSS already included by the assembler is not duplicated. Unrecognized drawing vocabularies fail with a diagnostic: extend the passive element/attribute policy deliberately and add a regression test. Keep animations in scoped CSS, with a `prefers-reduced-motion` rule; do not embed scripts, external images, or foreign objects in a still frame.
- Only after every candidate page/width passes does it stage `<id>-1440.html`, `<id>-390.html`, `fallback.css`, and `capture-receipt.json` and install the complete set. The receipt is `{schema:1,chapter_id,figure_source,files:{name:sha256,...}}`; `figure_source` is the candidate manifest's hash of the chapter's figure inputs. Unrelated files, symlink output paths, malformed paths, and missing source digests fail closed. A failing run is **not** a new approval: check the process status and report fingerprint, not the presence of an old receipt.
- Release verification checks the actual saved frame files against that receipt, checks the live reader at every selected physical page and root alias, and opens the root HTML in an opaque `srcdoc` to verify each selected in-document folio. With script execution actually disabled, CDP checks each folio's embedded wide and narrow markup against the saved frame (HTML5-normalized), the active SVG layout boxes, and the fact that the other variant is not painted. In both system color schemes it verifies the actual computed ink/paper, the DOM H1's position on the first screen, and the absence of page-wide overflow (code/tables can still scroll locally). Network requests and severe browser errors are checked each pass. `frame-capture.json` records route, viewport, checks, browser version and hashes. It does not constitute editorial or visual approval.

### Tests

```
cargo test --offline --locked --manifest-path book-tools/frame-capture/Cargo.toml
cargo test --offline --locked --manifest-path book-tools/frame-capture/Cargo.toml --test browser -- --ignored
```

The second command runs a **synthetic** two-page chapter in Chromium, including a citation with nested emphasis, an internal link, an exact fence, a state-free static figure, and an interactive one. It exercises capture and release, wide/mobile static geometry, the physical/root/opaque prefix distinction, and negative checks. It never writes Chapter 1's accepted frames or any manuscript. The synthetic fixture lives under this crate's `target/` and is removed on success; a failed assertion keeps it for diagnosis.
