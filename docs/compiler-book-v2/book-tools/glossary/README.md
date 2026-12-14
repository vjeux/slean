# Glossary source compiler

`book-glossary` reads the two author-owned files `ROOT/GLOSSARY.md` and `ROOT/GLOSSARY-B.md`. Either may arrive first. It never writes to them, chooses definitions, approves terms, or fetches linked resources. The site consumes its artifacts; linkification and tooltip matching are separate concerns.

```
cargo test --locked --offline --manifest-path book-tools/glossary/Cargo.toml
cargo run --locked --offline --manifest-path book-tools/glossary/Cargo.toml -- --root . --inspect
cargo run --locked --offline --manifest-path book-tools/glossary/Cargo.toml -- --root . --out /path/to/private/generated-glossary
cargo run --locked --offline --manifest-path book-tools/glossary/Cargo.toml -- --root . --verify /path/to/private/generated-glossary
```

## Source forms

The parser uses `markdown`'s CommonMark/GFM syntax tree and byte-source positions, not Markdown-as-HTML. Supported structures (examples below are **syntax examples**, not proposed book entries):

* A level 2–6 heading naming the term, followed by one or more definition paragraphs. A level-1 document title and its introductory paragraphs are ignored. A heading with no immediately following paragraph may group a list, table or lower-level headings. A paragraph after a level 2–6 heading is definition text, not a category description.
* A list item starting with a **bold term** (which may contain a code identifier), or an inline-code term, then `—`, `–`, `- ` or `:` and the definition. Further paragraphs belonging to that item continue its definition.
* A GFM table with named `Term` and `Definition` columns and an optional `Aliases` column (case-insensitive, any order). The header and separator are not entries; each body row is an entry.
* Explicit aliases only: a separate `Aliases: one, two` (or `Alias:`) paragraph within an entry, the same label inside parentheses at the end of the term field, or the table's alias column. Comma and semicolon separate aliases. Unlabelled parentheses remain part of the literal term. No inferred abbreviations, stemming, pluralization, or splitting of dotted names.

Normal text, inline code, emphasis/strong, breaks and ordinary link labels are supported. Markdown escapes/entities decode into plain text; no typography substitution. A wrapped prose line joins with a space; separate definition paragraphs are joined with `\n\n`. Inline code is decoded according to Markdown's code-span rules. An ordinary link contributes *only* its label. Source URLs never become glossary-page links; links with active/unsupported schemes, HTML nodes, images, ambiguous tables, non-prose blocks and malformed entries are rejected. An HTML tag written as inline code remains literal text. One-based inclusive spans cover the whole heading entry/list item/table row. The whole-file SHA covers original bytes, including line endings.

## Review boundary

`--inspect` emits a schema-1 JSON object with `sources` (file → SHA-256), `missing_sources`, and `terms` in author/source order. Each row has `source`, `line_start`, `line_end`, exact decoded `term`, `slug`, `definition`, ordered authored `aliases`, and its `sha256`. Identical entries across both sources appear separately for provenance. Two absent files allow an empty *inspection* only. A present empty source or unsupported block structure is reported, not silently skipped.

A **separate reviewer** selects source/slug/hash triples from the inspection and installs `ROOT/book-tools/glossary/approved.json`. The schema (metavariables, not a valid sign-off) is:

```
{"schema":1,"terms":[{"source":"GLOSSARY.md","slug":"<inspected slug>","sha256":"<inspected entry digest>"}]}
```

The entry hash is lowercase SHA-256 of compact UTF-8 JSON for `["book-glossary/entry/v1", term, slug, aliases, definition]`. The JSON field boundaries and alias order are part of the signature. Source identity is pinned independently, not substituted by a matching entry from the other file. Moving a definition within its input file or adding unrelated entries does not invalidate its pin. Changes to Markdown spelling that do not change any signed output field are tracked by the whole-file SHA; they do not change the semantic entry hash. Every pin must match. Missing reviewer registry, empty registry, repeated pin, unknown source, deleted entry, changed term/definition/alias, or changed slug fails the build. There is no automatic approve-all flag. New unapproved terms are omitted, never allowed to shadow approved terms or aliases.

Distinct source entries that collide on an anchor or a case-folded lookup label fail inspection. **Exactly identical** entries (including term spelling and aliases) from the two sources can share one published `<dt>`; the receipt keeps every approved origin. Repetition within a source is rejected. ASCII slugs lowercase names, join space/hyphen/dot-separated parts with `-`, preserve `_`, and encode other characters as `~hex~`. Thus `x?`, `x!`, and `x` have different IDs. The rendered term is never changed to match its slug.

## Build and verification

`--out DIR` validates everything before emitting four files into a dedicated real directory. A reusable directory must contain only the expected regular files with intact previous output hashes, or be empty. Output files are staged, atomically replaced individually, receipt last. `--verify DIR` independently regenerates from current source/registry and compares *all four files byte for byte*, rejecting foreign files and symlinks. An interrupted multi-file replacement is not considered verified.

* `glossary.json`: sorted and deduplicated plain JSON array of `{term,slug,definition,aliases}`. Treat values as text in the browser (`textContent`); the JSON is an external data document, **not** pre-escaped script markup.
* `body.html`: fragment with native `<h1>Glossary</h1>`, alphabetic index, accessible group headings, `<dl>`, and `<dt id="SLUG">` anchors. Authors' displayed text is HTML-escaped. All emitted links are local fragment links made by the compiler.
* `toc.html`: a compact index of the same nonempty groups. IDs of group headings use a reserved `glossary:group:` prefix outside the slug alphabet.
* `receipt.json`: schema 1, deduplicated `term_count`, observed `sources` file hashes, `registry_sha256` of the reviewer's literal registry bytes, `sha256s` of the three consumer files, and `terms` containing signed source rows, line spans and content, for every approved origin. Changed or new unapproved input may update this receipt without changing consumer data.
