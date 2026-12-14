# Recorded reads

*Chapter 9, deep dive 1. Status: an opt-in measurement. `SLEAN_RECORD_LOG` makes slean record what every command reads and writes, and `slean-record-report` compares two recordings; the resident daemon's opt-in fast path uses the recordings. Reuse of recorded results across processes and machines is planned.*

## Verifying traces for commands

The backbone ended on a gap: after a one-line proof edit at command 62 of `Mathlib/Order/Basic.lean`, Lean's server elaborates 213 commands again, although the commands after the edit mostly read nothing it changed. To reuse them safely, a tool must know what each command read.

slean's answer is a verifying trace in the sense of *Build Systems à la Carte*. Each command runs in a *frame* that records every read of shared state together with a fingerprint of the value it saw. A recorded result stays valid while every recorded read would still see the same fingerprint. The input is a command and its environment; the output is the command's effects and a list of reads.

## Frames and reads

A frame records each read once, in the order it happened. A repeated read keeps its first fingerprint, as Lean's own type class cache does when it records the extensions a query read. Reads of state the frame wrote itself are not dependencies, and the tasks a command spawns record into its frame.

The reads come in a small number of kinds, most of them keyed by content fingerprints:

```rust
// slean (Rust): crates/slean-record/src/lib.rs, Read, abridged (doc comments omitted)
pub enum Read {
    Const { name: Fp, part: ConstPart },
    ConstSet { scope: Fp },
    Ext { ext: Fp },
    ExtKey { ext: Fp, key: Fp },
    Index { index: Fp, path: Fp, key: Fp },
    IndexAll { index: Fp, path: Fp },
    Option { name: Fp },
    Realized { for_const: Fp, name: Fp },
    TcCache { key: Fp },
    …
    Global { ref_id: u64 },
    Volatile,
}
```

`Const` reads a constant's existence, kind, interface or body; `Ext` reads a whole environment extension's state, and `ExtKey` one key of it; `Index` reads one step of a discrimination-tree lookup, such as the instances that match a query. The elided kinds cover the source text, positions, fresh-name counters, files and environment variables. `Global` names a mutable reference by a process-local id, and `Volatile` stands for time, randomness or processes and never matches, so a command that made such a read is not reused.

> **Core invariant:** a command may be reused only when re-elaborating it would give the same outputs: the constants it adds, with their types and values, and its messages.

## Choke points and keys

Recording aims at completeness through a few *choke points*. Lean's `Environment` has a private constructor, so constants are found through a handful of functions, and every extension read ends in `EnvExtension.getState`. A read with no finer hook still records a whole-extension `Ext` read: correct, only coarse. A read that bypasses every choke point would be a missing dependency, which the measurements below and the daemon's background full runs are there to find.

Precision comes from keys. A whole-extension read makes a command depend on every write to that extension, while a keyed read, such as a lookup of one declaration in a map extension, depends on writes to that key and on writes that are not key by key. The same applies to writes: an extension's *version* follows the content a command writes, so a write that leaves the contents as they were changes nothing.

## Constant reads

Fields of a constant are read by projection, which no hook can see, so the part recorded is decided at the lookup. slean's environment port records reads of constants the current file may have added; an imported constant cannot change while a file elaborates, so its reads are not recorded. For local constants, each lookup records a part:

| Lookup | Part recorded |
|---|---|
| `findConstVal?`, which type inference uses | `Interface` |
| `findAsync?`, for a theorem it finds | `Interface` |
| `findAsync?`, for another kind of constant it finds | `Body` |
| `findAsync?`, for a name it does not find | `Kind` |
| `find?`, which returns the whole constant | `Body`, theorems included |

*From slean's environment port, `crates/slean-env/src/environment.rs`.*

So a later proof that looks a local lemma up through the signature or asynchronous paths depends on its statement, and one that fetches the whole constant with `find?` depends on its proof as well. On the measured file, 43 commands looked a theorem up with `find?`, among them `@[to_dual]` translating a proof.

## Measured read sets

Recording every command of `Mathlib/Order/Basic.lean` with measurement hooks in Lean's own code gave this picture of its 275 commands:

| Measure | Value |
|---|---|
| distinct reads per command | median 126, 90th percentile 242, maximum 930 |
| extension reads, in all | 15,552 |
| existence checks, mostly name resolution trying each open namespace | 11,763 |
| `find?`, `findConstVal?` and `findAsync?` lookups | 5,495, 3,990 and 3,041 |
| constants read that are imported theorems, seen as axioms in the public import | 1,005 |

*From slean's incremental-compilation design, which records this measurement of the reference hooks.*

Two findings shaped what followed. Every command reads about ten extensions whole: the macro and command-elaborator tables, `declRangeExt`, the linters' state, and Mathlib's tactic-analysis framework. And a declaration whose name has a namespace prefix, such as `theorem Ne.lt_of_le`, is elaborated inside that namespace, whose push and pop write all of the roughly 100 scoped extensions without changing what any of them contains.

## Reuse by kind of keyed read

With whole-extension reads only, the proof edit at command 62 leaves all 212 later commands reported invalidated, the same 212 that Lean's server elaborates again after the edited command. Making reads precise was a matter of adding keyed hooks, each time to the accessor behind the most frequent first stale read. The table counts the commands whose recorded reads all kept their fingerprints between the two runs: the commands a reuse engine would reuse.

| Reads made precise | Commands reported reusable |
|---|---|
| whole extensions only | 62 |
| keyed lookups: elaborators by syntax kind, map and tag extensions, parametric attributes, reserved names | 62 |
| IR declarations, module uses, namespaces, reducibility status | 62 |
| write-once checks inside inserts, enum attributes, class and structure information | 67 |
| linters in a frame of their own; a scope's push and pop as bookkeeping | 107 |
| type class instances keyed by query | 112 |
| namespace activation as bookkeeping unless it has scoped entries; unification hints by query | 128 |
| persistent extensions versioned by content, not by writer | 156 |
| a local scope's end as bookkeeping; `open` keyed by namespace and entries | 195 |
| keyed cache lookups: auxiliary lemmas by type, matchers by value, equation theorems, the code generator's caches | 270 |

*From slean's incremental-compilation design: recordings of the same edit on the same file, with the measurement hooks in Lean's own code.*

> **Figure 9.4 — Commands reported reusable after the command-62 edit** *(interactive)*
>
> - **Concept:** each kind of read that becomes keyed removes a family of false dependencies.
> - **Initial state:** a stacked bar of the 275 commands of `Mathlib/Order/Basic.lean`: 62 grey ("reported reusable"), 1 rust ("edited") and 212 slate ("reported invalidated"). The bar shows counts only, not which commands.
> - **Control:** one slider over the ten rows of the table. Each step moves the boundary between grey and slate to the row's count and names, beside the bar, the kind of read it keyed; at the last row the bar reads 270 grey, 1 rust and 4 slate.
> - **Caption:** On this edit, keying reads turns "everything after the edit" into "almost nothing after the edit".
> - **By hand:** 62 + 1 + 212 = 275 commands. At the last row, 275 − 270 − 1 = 4 commands stay invalidated besides the edited one.

From the 128 row on, the counts were checked against outputs: every command a row reported reusable gave the same constants and messages in both runs, and so did every command it invalidated. So 274, every command but the edited one, is the ceiling for this edit. The last 4 recordings each hold a read the new run did not make, an IR declaration lookup that an earlier command's cache now answers, which this comparison cannot check.

## Versions by content

A versioning rule decides when a write invalidates a reader, and two rules fail. Versioning a write by the writing command's inputs makes every write downstream of any change look new, so every later reader looks stale. Versioning by the number of writes is worse: it reported all 274 other commands reusable in one recording, and it is unsound, since two writes can leave different contents behind the same count.

slean versions by content where it can see the content. An entry write moves an extension's version by the entry's fingerprint, a state write by the difference between the state before and after, and a net no-op write, such as a scope pushed and popped, moves nothing. A keyed write moves its key's version by the key's final value in the command.

Two kinds of write fall outside that rule. A write whose state before is out of reach, on an asynchronous branch, is versioned by the writing command's inputs instead, and invalidates its readers whenever those inputs change. And a write made outside any frame cannot be matched between processes at all. Third-party extensions needed nothing special: a Batteries map extension that no Lean patch could key stopped causing invalidations once extensions were versioned by their content.

## Candidate order in fingerprints

A discrimination-tree lookup returns its candidates in the order the environment presents them, and that order decides ties among instances and simp lemmas of equal priority. slean's index reads fingerprint each trie node with a Merkle hash over its ordered values and children, so a recorded lookup is reused only where the same candidates come out in the same order.

Order matters in practice: in one 794-file project, reversing the tie order among equal-priority instances or simp lemmas broke 86% of the files. Two files can share a lookup's result only when the relevant candidates, local entries included, are the same and come out in the same order.

## slean's own recording

The measurements above used hooks in Lean's own code, a set never linked into slean because any hook changes the code the compiler generates around it. slean's own recording comes from its Rust ports of the choke-point modules, which call the recorder directly. With no frame active, a read costs one thread-local load and a branch, and recording that is off leaves elaboration's results and heartbeats unchanged.

On the same edit, a different instrumentation run, slean's recording reports 142 of the 275 commands reusable, and recording the unedited file twice reports only 143. The cause is a known gap in the logger: the reads a command's tasks make after the command ends do not reach its recording, so the command's input fingerprint, and the versions it gives its opaque writes, vary from run to run.

The daemon of the next deep dive avoids the gap differently. It collects a command's frame until its tasks have ended, and its fast path compares states instead of versions.

> **Figure 9.5 — Checking a recording** *(static)*
>
> - **Concept:** a recording is valid while every read, checked in recording order, still sees its fingerprint; the first mismatch, or a read that now finds nothing, makes the command run again.
> - **Content:** a column of a later command's recorded reads, each with its key and fingerprint: an `Index` read of one step of the instance tree for a query, an `ExtKey` read of one declaration's entry in a map extension, a `Const` read of `Ne.lt_of_le`'s interface, an `Option` read. Beside each, the current fingerprint, all equal and drawn in grey. A second version of the column, where the `ExtKey` read's current fingerprint is absent, drawn in rust with "no value now", and the reads below it greyed out.
> - **Caption:** Reads are checked in recording order, and the check stops at the first read whose fingerprint differs or is missing.
> - **By hand:** a command with the median 126 reads, all unchanged, needs 126 comparisons to be reused; if its 2nd read finds nothing, the check stops after 2 and the command runs again.

## Limits of recorded reads

- **Measurement, not yet reuse.** The recordings decide reuse only in the daemon's opt-in fast path; persistent, shared reuse across processes and machines is planned.
- **Task reads after a command ends are missing from the logger.** Until a command is versioned once its tasks end, slean's own recordings vary between runs, and its count on the measured edit is 142, against the ceiling of 274.
- **Positions must stay relative.** Messages, info trees and declaration ranges store absolute positions, which a length-changing edit moves; reuse needs them stored relative to the command start, or recorded as position reads.
- **Completeness is checked, not proven.** A read that bypasses every choke point is a silent dependency; the comparison against outputs and the daemon's background full runs are what find one.

## Sources

- slean:
  - [INCREMENTAL.md](https://github.com/vjeux/slean/blob/main/INCREMENTAL.md): queries, frames and verifying traces; the read kinds and choke points; the measured read sets and the table of reuse per keyed read; order in fingerprints; slean's own recording.
  - [specs/030-incremental-build/spec.md](https://github.com/vjeux/slean/blob/main/specs/030-incremental-build/spec.md): recording requirements, versions by content and by inputs, keyed reads, and the task-reads gap with its 142 and 143 counts.
  - [crates/slean-record/src/lib.rs](https://github.com/vjeux/slean/blob/main/crates/slean-record/src/lib.rs): `Read`, `Recording`, frames, fingerprints and `first_mismatch`.
  - [crates/slean-env/src/environment.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/environment.rs): the environment port's constant reads and the part each lookup records.
- Lean 4 v4.36.0:
  - [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean): `find?`, `findConstVal?`, extension states and their accessors.
  - [src/Lean/Language/Lean.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Language/Lean.lean): the language server's reuse up to the first changed command.
- Papers:
  - Andrey Mokhov, Neil Mitchell and Simon Peyton Jones, [*Build systems à la carte*](https://api.crossref.org/works/10.1145/3236774), ICFP 2018; DOI 10.1145/3236774, linked to its Crossref bibliographic record: verifying traces.
