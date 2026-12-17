# Spec and crate consolidation (prepared Dec 16–17 2026)

vjeux, Dec 16 22:33 PT (relayed by the coordinator): consolidate `specs/` (39 → ~20 specs that state
the current state of the world, with no Phase-1 crate names and no dead requirements), collapse
`crates/` (~50 → ~20, split physically into `engines/` and `ports/`). (slean-lean's flatten onto upstream
`src/Lean/` is deferred until after the multi-version branching, coordinator Dec 17 07:31: branch
`wip/slean-lean-flatten`.) Everything here is prepared now and **executed in one pass after
`lean-abi-gen`, `src/gen/` and `lean-calls` are deleted**: the plans are data, and the tools
regenerate the result from whatever `main` holds at execution time.

| Step | Plan | Tool (dry run by default; `--apply` executes) | State (Dec 17 02:00 PT, main 45443d4a2) |
|---|---|---|---|
| 1. specs | `specs/*.toml` (one file per new spec), `specs/retired.toml` | `cargo xtask consolidate specs` | 39 → 23 specs (22 with `--include-pending`); **`spec-check` passes** on the result |
| 2. crates | `crates.toml` | `cargo xtask consolidate crates` | 51 → 29 crates, collapsed graph **acyclic**, one class each; after 1+2 **`cargo check --workspace --all-targets` passes** |
| 3. hygiene | – | `consolidate dead-code-allows`, `consolidate deps` | ready (dry runs) |

## Execution (after the overnight deletions land)

In a fresh worktree of `main` with this branch (`xtask/src/consolidate/`, its `plans/`, and the
xtask layout changes) on top (`CARGO_INCREMENTAL=0`, `-j 12` on a shared box):

1. `cargo xtask consolidate specs --include-pending` (dry run: errors name every plan entry that no
   longer matches `main`; fix the TOML, not the output), then `--apply`, then `cargo xtask spec-check`.
2. `cargo xtask consolidate crates` (the table, the acyclic order, the manual steps), then `--apply`,
   then `cargo check --workspace --all-targets` and `cargo xtask sync-engines`.
3. `cargo xtask consolidate dead-code-allows --apply`, then `cargo xtask dead-code --crate <c> --fix`
   for each crate it lists (rustc now reports what the blankets hid); `cargo xtask consolidate deps
   --apply` (dependencies no source names; versions moved to `[workspace.dependencies]`).
4. `cargo fmt --all`, the lander's checks (`cargo xtask submit`), commit per step.
5. Delete `xtask/src/consolidate/` with these plans (spec 006 FR11: the migration ends with its
   scaffolding), keeping `spec-map.tsv` and `crates-check.txt` in the commit message or an artifact.

## The spec plan: `specs/<NNN>-<slug>.toml`

One file per spec of the consolidated set, holding one `[spec]` table. A spec that is kept as it is
needs no file (its number, FRs and citations stay; only crate names are refreshed by the crate step).

```toml
[spec]
number = 14                 # the new spec's number: one of its sources' numbers (never a retired one)
slug = "kernel"             # directory specs/014-kernel
title = "The kernel"        # its `# ` heading
owner = "kernel"            # header Owner
status = "Active"           # Active | Draft
sources = [14, 13]          # old specs merged into it, in order: FRs, Verification rows, DECs and OQs
                            # are taken from each, minus the drops below
renumber = false            # false (default): the source whose number is the new spec's keeps its FR,
                            # DEC and OQ numbers and the other sources' entries are appended after the
                            # highest number it used (specs/README.md: numbers don't move). true: every
                            # entry renumbered from 1 (a spec rewritten from scratch, e.g. 016).
plans = "drop"              # optional: the sources' plan.md files are history (default: concatenated)
builds_on = [1, 2]          # optional: replaces the computed "Builds on" (old numbers, mapped)
intent = """
Markdown replacing the Intent section: what holds today, in plain words.
"""
terms = """optional: replaces the Terms section (otherwise the sources' Terms, concatenated)"""

# Dead requirements, decisions and questions: deleted.
[[spec.drop]]
id = "013 FR4"              # "NNN FR<n>", "NNN DEC-<n>" or "NNN OQ<n>"
why = "lean-calls trampolines (crate deleted)"
redirect = "014 FR7"        # optional (an old id): citations of the dropped entry cite this one;
                            # without it a citation becomes a bare `spec NNN` mention

# Text replacements inside kept entries (applied to the entry and its Verification rows, before
# renumbering, so `find` quotes the old text and old numbers).
[[spec.edit]]
id = "013 FR2"              # an FR, DEC or OQ of a source, or "NNN terms" / "NNN intent"
find = "slean-core"
replace = "slean-lean"

# New requirements, appended after the highest FR number (citable by that number before the run).
[[spec.add]]
title = "Exports are attributes"
text = "Every Rust function compiled Lean code calls MUST be marked `#[lean_export]` …"
verification = "`lean_export_rejects_unboxed_params`"   # backticked entries, as in a Verification cell
level = "unit"
review = false              # true: marked *(review)*; the verification may then be `review: …`

# New decisions, appended after the highest DEC number.
[[spec.add_decision]]
title = "One spec for the proc-macro ABI"
text = """The decision, why, the alternatives rejected, and the date."""
```

`specs/retired.toml` lists the specs deleted outright (039 now; 042 `pending` until
`worker_zygote.rs` and `fork_serve.rs` go).

What the tool does: writes each new `specs/NNN-slug/spec.md` (header, the RFC 2119 line, Intent,
Terms, Requirements, Verification plan, Decision log, Open questions, renumbered; references between
entries of one source, `FR7` or `DEC-3`, follow their entries), deletes the merged and retired
directories, rewrites every `spec NNN FR<n>` / `DEC-<n>` / `OQ<n>` citation (lists `FR2, FR5`,
`FR2/FR5` included; a list split across new specs names each), bare `spec NNN` mention and
`specs/NNN-slug` path in the repository (Rust, Markdown, TOML, TSV, YAML, JSON, Lean), fixes "Builds
on" headers, and writes `spec-map.tsv` (old → new for every FR, DEC and OQ that moved or went).

## The crate plan: `crates.toml`

`[[target]]` per new crate: `name`, `dir` (`engines/…` or `ports/…`), `class` (`engine`, `port`,
`tool`: sync-engines' lists), `root` (the crate whose manifest, `lib.rs` and paths it keeps),
`members` (merged crate → its module; `""` absorbs a facade's re-exports), `why`. Top-level:
`delete` (deleted before the run), `remove` (files deleted after the moves), `[[rewrite]]` (path
rewrites that change shape), `[[text]]` (text replacements in moved files).

The check refuses: a crate covered twice or not at all; a cycle in the collapsed graph (normal and
build edges; reported as the original edges that make it); a new crate mixing classes, or
proc-macro and other crates, or a staticlib with anything; a member that uses `unsafe` under a root
that forbids it (SAFETY.md). `crates-as-asked.toml` is the first list, kept to show its cycles
(`crates-as-asked-check.txt`): lean-obj ⇄ lean-obj-macros (lean-export-abi), slean-driver ⇄
slean-lake (slean-leanexport), and class mixes (port tools in the engine driver, slean-leanobj and
slean-olean-abi in engine crates).

`--apply`: moves each root's directory, each member's `src/` as `src/<module>/` (its `lib.rs` the
module's `mod.rs`; a proc-macro member's entry points hoisted into the root `lib.rs`); unites
manifests (dependencies and features united, path dependencies re-pointed, renamed keys kept when
code or proc-macro output uses them, two keys on one crate made one, features naming
now-non-optional dependencies fixed); rewrites Rust paths per crate (a dependency key on a merged
member: `k::x` → `new::m::x`, `crate::m::x` inside the new crate, the library's name from its
binaries and tests; a member's own `crate::`/`$crate::` → `crate::m::`; `#[macro_export]` macros and
proc-macros at the root; proc-macro output's absolute paths); fixes relative paths
(`include_str!`, `#[path]`, `CARGO_MANIFEST_DIR` joins); rewrites `crates/<name>/…` paths and `-p
<name>` everywhere, the workspace members and sync-engines' lists.

## Rules for the spec drafts

- **Current state only** (specs/README.md): a requirement that no longer holds, or that only
  describes Phase-1 machinery (lean-abi-gen, generated views and glue under `src/gen/`, lean-calls
  trampolines, `.ir` archives, stock-Lean bootstrap, C glue), is dropped, not reworded into history.
- **No Phase-1 crate names**: slean-core, slean-meta, slean-elab, slean-parser, slean-compiler,
  slean-build (now slean-lean, slean-lake, …). Names the crate step merges are rewritten by it.
- **Every kept Verification entry must still resolve** (a `#[test]` or doctest by name, an `xtask`
  subcommand, an oracle corpus, a CI step), after the overnight deletions.

## The wave's other items (vjeux, Dec 16 22:41 PT)

1. **`#[allow(dead_code)]` blankets** (194: 166 in slean-lean, 21 in slean-lake): `consolidate
   dead-code-allows --apply`, then `cargo xtask dead-code --crate <c> --fix` per crate.
2. **Workspace dependencies deduplicated**: the collapse unites members' lists; `consolidate deps
   --apply` deletes dependencies no source of the crate names (cargo's own `unused_dependencies`
   warning agrees) and moves the few version-pinned ones (`cxx`, `cxx-build`, `getrandom`) to
   `[workspace.dependencies]`.
3. **xtask commands** (102 today): the `lake-{slean,cdn,custom,archive,precompile}-check` become
   `lake-check [--only …]`, the `{core,abi,tactic,elab-decl}-selftest` become `selftest [--only …]`;
   the Phase-1 commands with no spec left after step 1 go (abi-gen, migrate-types-to-macro,
   migrate-ports-to-macro, merge-queue, ci-watch, port-context, remaining, link-check, originals,
   refscan, perf-ports, port-reach, port-sigs/decl-sigs if their callers went). `xtask abi-verify`
   reads the signatures from the self-built `stdlib/`'s `.store.slean` instead of lean-abi-gen's
   tables and stock `.ir`, and `xtask/src/stock_lean.rs` (its callers: `abi_gen.rs`, deleted
   overnight, and `stdlib.rs`'s stock-library copy, which `--library-from-source` replaces) is
   deleted. These are code changes for the wave, after steps 1–4.
