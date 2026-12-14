# One approved chapter → static fragments

From the book root (replace `ID` with an actual approval record's stem):

```text
cargo run --locked --offline --manifest-path book-tools/markdown/Cargo.toml -- --manifest book-tools/approved/ID.json --out build/fragments/ID
```

Append `--check` to compare existing files byte-for-byte without regenerating. The directory can be absolute. Use a separate output directory per chapter: stale generated pages are an error, not silently deleted. To run the regression and subprocess tests:

```text
cargo test --locked --offline --manifest-path book-tools/markdown/Cargo.toml
```

## Approval boundary

The root is derived from the actual `book-tools/approved/<id>.json` path. The tool only **consumes** a `PASS` record. It requires ordinary source files under `chapters/<source_dir>/`, verifies each listed SHA-256 twice, and requires `review` and `sources_receipt` to point to files under `review/`. Unlisted files are never rendered. It does not issue approvals, re-adjudicate the review, inspect the receipt for citation validity, or fetch URLs; those are upstream gates. Validation of every page completes in memory before any generated file is written.

Tests run with temporary synthetic books inside this crate's `target/fixture-books`. A separate **inert** manifest reads the SHA-pinned historical Chapter 1 from `book-tools/baseline/01-objects` and compares to the historical goldens. Its historical preview sign-off is not a unified-book release approval: it is outside `approved/` and does not have a release citation receipt. Never copy that test fixture into `approved/`.

## Shell interface

For each manifest page, output is `<slug>.body.html`, `<slug>.toc.html`, and `<slug>.expected.json`. Body contains its own unique H1. TOC contains only H2/H3 navigation. `chapter.json` contains exactly `{chapter,id,pages:[{slug,title,sha256,figures:[{id,title}]}]}`. Pages follow manifest order, figures follow display order. `pages[].title` is the source-derived H1 text verified against HTML5 `textContent`, not a slug or a sidebar abbreviation. Use this exact text for pager/sidebar destinations; the shell is responsible for escaping it as text. Figure metadata titles exactly match the reader-visible `header.fig-title`. Numbers (including Chapter 0) are unique within a chapter.

In article HTML, `a[data-book-page]` has a logical route without extension, e.g. `01-objects/01-rustalloc`, and literal `href="__BOOK_ROOT__01-objects/01-rustalloc.html#section"`. Substitute the prefix **in the href only**, without rewriting visible labels or code. Sibling links and `../<chapter>/<page>.md|.html` normalize to canonical public IDs, including the compiler/execution, formats/storage and builds/workbench aliases. Same-page fragments stay native. Same-chapter page and fragment targets are verified. **The assembler must validate cross-chapter targets against the actual release set**; this single-manifest tool does not publish, discover, or approve other chapters. External HTTPS anchors keep their destination, title, emphasis and code, receive `target="_blank" rel="noopener"`, and get `data-citation="true"` within a Sources section and its subsections. Absolute local paths, escaped path separators, other schemes, traversal outside the book and raw HTML do not render.

## Opt-in callouts and listing labels

A top-level blockquote with one of three exact leading labels gains **only** `data-callout="invariant|tradeoff|edge"` on its native `<blockquote>`. The labels are `Core invariant`, `Key trade-off`, and `Edge case`, case-sensitive. Use `> **Core invariant:** An owner keeps the cell alive.`, `> **Key trade-off**: …`, `> **Edge case** …`, `> Edge case: …`, or put the plain label on its own line/paragraph. Plain prose starting “Edge case detection …” is not a label. Neither are labels in an inline code span/link, a list, a nested quote, or after the first paragraph. No label is inserted and none is removed. If styling a self-labeled quote, don't add a duplicate label to source text.

To flag existing prose without editing it, optionally add `book-tools/figures/<canonical-id>/callouts.json`. Shape: `{"index":[{"kind":"invariant","text_sha256":"<64 lowercase hex digits>"}]}`. Hash the UTF-8 `text` of the existing v3 golden block whose **path is exactly `p`** (the same as browser `textContent`). Do not hash Markdown delimiters, a trailing source-line LF, list markers, or a JSON-escaped string. Do retain actual soft/hard line breaks, punctuation, Unicode and inline-code spacing. At render time every declared hash must select exactly one top-level paragraph on the named manifest page. Only the existing `<p>` gains `data-callout`; missing/ambiguous targets, invalid kinds/hashes, duplicate rules and unknown pages fail before output writes.

`pre[data-code-label]` is metadata for a shell-owned badge, never text injected into `<pre><code>`. Context from the fence language or first nonblank comment line selects a literal label:

- `slean Rust` for an identified slean Rust source (e.g. `// crates/slean-rt-core/src/object.rs` or `// crates/lean-obj/src/obj.rs`), or the explicit `slean-rust` fence.
- `Stock Lean runtime` for C/C++ source paths in `src/runtime/` or `src/include/lean/`; `Stock Lean source` for identified upstream `.lean` paths; otherwise a `lean`/`lean4` example is simply `Lean source`.
- `Compiled IR` for `ir`, `lean-ir`, `lcnf`, or an explicit compiled-IR comment; `Compiled C` for `compiled-c`, `generated-c` or a C provenance comment; `Layout` for `layout`, `memory-layout`, or an explicit layout comment in a plain-text block.

An ambiguous Rust/C fence, untyped diagnostic or other plain block has **no** label. The frontend can style such a listing independently. Code bytes, the language class and nested quote/list markup are unaffected. Golden `annotations[]` records `{block_index,element,attribute,value}` in DOM order, separately from manuscript content; `block_index` is zero-based into `blocks` (the first paragraph for an annotated quote). HTML verification compares every such attribute, including its absence elsewhere.

## Figure-only editorial exception (v3)

The **reader** gets only `figure.plate#fig-N-M[data-figure="N.M"]` with these four children: `header.fig-title` (literal title only), empty `div.fig-stage[data-stage]`, empty `div.fig-controls[data-controls]`, and `figcaption.fig-caption` (one short, unlabeled sentence). No format badge, number prefix, readout, By hand exercise, details/summary, hidden spec or prose controls. Populate just the two slots.

An optional `book-tools/figures/<canonical-id>/captions.json` maps figure numbers to `{format,title,caption,max_controls,direct_manipulation?}`. Those reviewed strings are literal text, HTML-escaped, and override **only** the title and caption of that numbered figure. Unknown numbers are errors. `static` requires zero controls and no direct manipulation; `interactive` accepts one or two controls, or no external controls with `direct_manipulation:true`. There is no minimum/maximum number of interactive figures per chapter. The lifelike change/readability of the diagram and the controls the shell actually installs are browser/editorial gates, not evaluated by the Markdown tool.

The `**Figure N.M — Title**`, caption paragraph, and `<!-- figure-spec` comment dialect in STYLE.md is also recognized at the top level. The comment supplies `kind`, `shows`, `data` and `check` metadata; the entire literal source span and its original line numbers remain in the private figure spec, never in the public DOM. Fenced examples of this syntax are left untouched. Other raw HTML remains disallowed.

Without an override the Markdown must supply a nonempty title and **one** caption. The build rejects a multi-sentence caption; it never takes the first sentence, prunes tokens or silently invents a summary. The automated brevity backstop is 40 words. Decimal points and dotted identifiers within words do not split sentences. Both the legacy blockquoted list and labeled paragraphs can provide specification rows. Static specs need no fake controls/readouts. `Format:`, `Intervention:`, `By hand:` and annotations are retained in QA, not turned into reader paragraphs. Original prose **outside** the figure is never filtered by these labels.

`*.expected.json` is private QA input, not a reader asset: **do not bundle it in reader HTML**. `figure_specs[]` keeps each full source block verbatim in `source_markdown` (quote markers, Markdown markup, physical newlines), its `source_lines`, `original_title`, all `rows` in source order with labels/text/inline marks, `by_hand`, `private_links`, and `visible` (`title`, `caption`, `format`, control metadata, `origin`: `descriptor` or `manuscript`). The visible `blocks[]` contains only the two reader text nodes for each figure; remaining source lines are accounted for by this explicit, figure-only editorial exception.

## Independent rendering proof

`render.rs` uses pulldown-cmark (CommonMark with GFM tables, no smart punctuation). `oracle.rs` derives the v3 golden from the original source using a different parser (markdown-rs). `verify.rs` uses HTML5 parsing to compare the two. All manuscript blocks and inline marks, table shapes, ordered-list starts, fenced bytes, quotation nesting, figure rows and link labels/destinations/attributes are checked. Article-relative paths and 1-based source lines point back to the manuscript. Every meaningful source line needs coverage; reference-link definitions and thematic breaks are accounted for separately.

For the integrated browser check, query `block_selector` within the article only, ignoring dynamic content in the two slots. Compare `blocks[].text` to **textContent without trimming**, including the final newline of fenced code. Each optional `marks` entry has its inline tag/text; anchors add pre-shell `href` and optional `title`, `book_page` (`data-book-page`), `target`, `rel`, `citation` (`data-citation`). `source_links` independently records each original destination, its source lines, label, nested label marks, and pre-shell href in article order. Normalize **only** the book-root prefix back from the shell when comparing hrefs. These proofs do not substitute for browser routing, styling or interactive tests.
