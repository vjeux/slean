# FileMap construction and position lookup

*Chapter 2, deep dive 2. Status: the per-string memo is on; a column index for long lines is a proposal.*

Every diagnostic, hover and go-to-definition in Lean turns a byte offset into a line and a column. The table behind that conversion, the `FileMap`, is cheap to build once. This article is about what happens when it is built many times over the same text, and about the one lookup that stays linear on long lines.

## Line tables and column counts

A `FileMap` is the source text plus the byte offset at which each line starts, followed by one final entry at the end of the text ([the backbone](index.md#source-positions-sourceinfo-and-filemap)). That last entry is an end-of-file sentinel, not necessarily the start of a line. Building the table scans the text once. A lookup has two steps:

```lean
-- Lean 4 (stock): src/Lean/Data/Position.lean, FileMap.toPosition, abridged
      let rec toColumn (i : String.Pos.Raw) (c : Nat) : Nat :=
        if i == pos || i.atEnd str then c
        else toColumn (i.next str) (c+1)
      let rec loop (b e : Nat) :=
        …
          let m := (b + e) / 2;
          let posM := ps[m]!
          if pos == posM then { line := fmap.getLine m, column := 0 }
          else if pos > posM then loop m e
          else loop b m
```

`loop` binary-searches the line starts, so finding the line costs O(log lines). `toColumn` then walks from the line's start to the target one character at a time, so the column costs O(characters before the target on its line). On ordinary source, with lines under a hundred characters, both are negligible.

## Input contexts for embedded code

Lean's documentation comments can contain Lean code. In a Verso docstring, a role such as `{lean}` marks an inline code element that is parsed and elaborated like ordinary source, so that its identifiers can be checked and linked.

To parse such an element, the elaborator builds an *input context*, the parser's view of its input, over the whole file's text:

```lean
-- Lean 4 (stock): src/Lean/Parser/Extension.lean, mkInputContext, abridged
  let text := FileMap.ofString input
  let next := if normalizeLineEndings then
    …
    let endPos' := text.toPosition endPos
    let text := FileMap.ofString text.source.crlfToLf
    (text, text.ofPosition endPos')
  …
```

Each call scans the whole file twice: once to build the map, and once more after normalizing line endings, which also copies the text. One code element therefore costs time proportional to the file, and a file with n elements costs O(n × file size): quadratic in the file.

A file of 400 docstrings with three `{lean}` elements each, 78 KB in all, takes 19.35 G instructions in stock Lean v4.36.0.

## Line-table construction per code element

In stock Lean, the 400-docstring file has 1,200 code elements, and each one scans the 78 KB text twice and copies it once. That is about 1,200 × 3 × 78 KB ≈ 280 MB of byte traffic for a 78 KB input, before any parsing starts. The cost per element is the size of the whole file, not the size of the element, so doubling the number of docstrings quadruples this part of the work.

**Figure 2.6 — Line-table construction per code element**

Without a shared line table, each code element rebuilds the table over the whole file.

<!-- figure-spec
kind: interactive (control: one slider "docstrings in the file", 50..400)
shows: a bar per code element whose length is the bytes scanned to construct line tables for it; without the memo every bar spans the whole file twice (which itself grows with the slider), with the memo only the first element builds a table. A footnote line under the bars states that the per-call `\r\n` check is not drawn.
data: LF-only file, normalization on; 3 code elements per docstring; 195 bytes of file per docstring (78 KB / 400).
check: at 400 docstrings, without the memo the bars total about 1,200 × 2 × 78 KB ≈ 187 MB of line-table construction; with it, one table of 78 KB.
-->

## Line endings

Lean normalizes `\r\n` to `\n` before parsing, so that a file saved on Windows parses exactly like the same file saved elsewhere. `crlfToLf` preserves the logical line and column of every character, which is why `mkInputContext` converts its end position to a line and column before normalizing and back to a byte offset afterwards.

## Ways to avoid the rebuilt maps

- **Pass the map in.** The caller already has the file's `FileMap`, so the input context could take it as an argument. That is the clean fix, but it changes the signature and the input context Lean v4.36.0 builds, which other code can observe. slean keeps v4.36.0's interface.
- **Memoize by contents.** A cache keyed by the text's hash would still hash the whole file on every call, which is the linear cost the cache is meant to remove.
- **Memoize by identity.** Every call for one file receives the same string object. A cache keyed by that object's identity costs one comparison per call, provided the cache keeps the object alive so that its address cannot be reused by another string.

## A per-thread memo keyed by string identity

slean keeps the last map built, together with the string it was built from (`addr` is the string object's address):

```rust
// slean (Rust): crates/slean-parser/src/safe/extension.rs, abridged
    static LAST_FILE_MAP: std::cell::RefCell<Option<(LString, lean_types::lean::data::position::FileMap)>> =
        const { std::cell::RefCell::new(None) };
…
    let kept = LAST_FILE_MAP.with(|c| {
        c.borrow()
            .as_ref()
            .filter(|(s, _)| addr(s) == addr(input))
            .map(|(_, m)| m.clone())
    });
    if let Some(m) = kept {
        return m;
    }
```

The memo holds an owned reference to the string, so the string stays alive for as long as its map is cached. While it is alive, no other object can occupy its address, so an equal address means the same string ([Chapter 1](../01-objects/04-aba-ptrmap.md) explains why the reference is required).

> **Core invariant:** `FileMap.ofString` is a function of the string's contents, and the memo owns the string it is keyed by. A hit therefore returns exactly the map that would have been built.

The memo caches the map of the string as it was passed in, before normalization. When the text contains no `\r\n`, normalizing line endings returns the same contents, so that map is also the normalized one:

```rust
// slean (Rust): crates/slean-parser/src/safe/extension.rs, mk_input_context
        let text = if text.source().as_str().contains("\r\n") {
            slean_data::data::position::of_string(LString::new(&crlf_to_lf(text.source().as_str())))
        } else {
            text
        };
```

The test for `\r\n` still runs on every call, and on a file without one it reads to the end of the text each time. It allocates nothing and does no per-line work, so it is much cheaper than building a table, but it remains linear in the file per call. A file that does contain `\r\n` builds its normalized map on every call.

The memo is per thread and holds one entry, so it needs no lock; on the docstring-heavy file below, it removes the repeated line-table construction.

On the 400-docstring file, slean takes 11.46 G instructions without the memo and 9.27 G with it (−19.1%), against stock Lean's 19.35 G, with identical output. *User-mode instructions, measured on images-off builds, three alternating rounds.*

## The memo's memory cost

Holding the string has a price: each thread keeps the last text it built a map for, and the map's array of line starts, until a different string replaces them. For a 78 KB file with 2,000 lines, that is the 78 KB text plus 2,000 positions, retained even after the file's elaboration has finished.

The cost is bounded by one entry per thread and is paid only by threads that build input contexts. A cache with more entries would also catch repeats across files, at the price of retaining more of them; the repeats this memo targets are the many code elements of a single file.

> **Trade-off:** one retained string per thread, in exchange for removing a line-table construction over the whole file per embedded code element.

## Columns on long lines

The column lookup is still linear in the position on its line. slean already counts a line's characters in one pass over its bytes instead of stepping character by character:

```rust
// slean (Rust): crates/slean-data/src/data/position.rs
/// The characters of whole-character bytes `s`: the bytes that are not continuation bytes.
pub(crate) fn char_starts(s: &[u8]) -> u64 {
    s.iter().filter(|&&b| (b & 0xC0) != 0x80).count() as u64
}
```

A UTF-8 continuation byte has the bit pattern `10xxxxxx`, so counting the bytes that are not continuation bytes counts the characters. This is a constant-factor improvement: every lookup still scans from the line's start.

On a file whose whole content sits on one line, every position conversion scans the line. slean's performance backlog records that 1,500 `def` commands on one 34 KB line take 14.7 G instructions, against 7.8 G for the same commands on separate lines.

The language server adds a second conversion of the same kind. It reports columns in UTF-16 code units, and `codepointPosToUtf16PosFrom` also counts from the line's start, so a hover on a long line pays two linear scans: bytes to characters, then characters to UTF-16 units.

A proposed remedy, not yet implemented, is a checkpoint index per source string: the character count at regular byte offsets of each long line, so that a lookup scans only from the nearest checkpoint.

**Figure 2.7 — Column lookup cost on one long line**

The bytes scanned by one lookup, from the line's start and, in the proposed design, from the nearest checkpoint.

<!-- figure-spec
kind: interactive (control: one slider for the target position along a 34 KB line)
shows: the line as a long bar; the scanned span from the line start to the target highlighted; a second row, labeled "proposed: checkpoints every 1 KiB", showing the short scanned span from the nearest checkpoint.
data: line length 34 KB; checkpoint spacing 1 KiB (illustrative values for a proposed design).
check: at the end of the line the first row scans 34 KB and the second at most 1 KiB.
-->

## Rules for code that converts positions

- **Build a `FileMap` once per string**, and key any cache of maps by an owned reference to the string, never by a bare address.
- **Count columns in bytes and characters only once per line segment.** Where lookups on long lines are frequent, a checkpoint index removes the scan from the line's start.
- **Normalize line endings only when the text contains `\r\n`**; otherwise the normalized text is the original.

## Sources

- Lean 4 v4.36.0: [src/Lean/Data/Position.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Position.lean) (`FileMap.ofString`, `toPosition`), [src/Lean/Parser/Extension.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Parser/Extension.lean) (`mkInputContext`) and [src/Lean/Data/Lsp/Utf16.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Data/Lsp/Utf16.lean).
- slean: [crates/slean-parser/src/safe/extension.rs](https://github.com/vjeux/slean/blob/main/crates/slean-parser/src/safe/extension.rs) (`file_map_of_string`, `mk_input_context`), [crates/slean-data/src/data/position.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/position.rs) (`to_position`, `char_starts`) and [crates/slean-data/src/data/lsp_utf16.rs](https://github.com/vjeux/slean/blob/main/crates/slean-data/src/data/lsp_utf16.rs).
- Measurements: the docstring file, as reported in commit [25887fbd2](https://github.com/vjeux/slean/commit/25887fbd2); the long-line comparison and the checkpoint proposal, in slean's performance backlog, [perf/OPPORTUNITIES.md](https://github.com/vjeux/slean/blob/main/perf/OPPORTUNITIES.md).
- Verso, Lean's documentation system: [github.com/leanprover/verso](https://github.com/leanprover/verso).
- Verso, Lean's documentation system: [github.com/leanprover/verso](https://github.com/leanprover/verso).
