**ID**: `043-incremental-elab` · **Created**: 2026-12-18 · **Status**: Draft · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 031 (FR87–FR99), spec 017 (FR48)

# Early cut-off incremental elaboration of a file

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Editing one proof in a big file and building again (`lean -o`, `lake build`) elaborates again every command after the edit, although almost none of them can see a proof: Lean elaborates theorem bodies asynchronously precisely because later commands do not read them. Lean already reuses every command *before* an edit, in the language server and, across processes, with `--incr-save`/`--incr-load` (a snapshot of the whole elaboration saved at the end of a run and loaded by the next). slean's language server already records what every command reads (spec 031 FR88) and reports the later commands' diagnostics early when nothing they read changed (spec 031 FR99), but it still elaborates them again, because nothing could give back the state they leave.

This spec makes a run with `--incr-load` skip the commands after an edit when nothing they read changed, giving back the state they leave from the loaded snapshot, patched where the edit changed it. Its outputs (`.olean` parts, `.ilean`, `.ir`, messages, exit code) stay byte for byte those of a run without the snapshot. Phase 2 does the same across files in `lake build`: a module whose rebuild changed only proofs does not rebuild its importers.

Measured on one 176-core machine (Dec 18; slean toolchain at 7477d4c12, stock Lean v4.36.0, Mathlib v4.36.0 with Mathlib's cached `.olean` files; wall times; the `.olean` written equals the run's without the snapshot in every case):

| File | clean `lean -o` (slean / stock) | `--incr-load`, proof edited at the top / middle / bottom (slean) |
|---|---|---|
| Mathlib/Order/Basic.lean (1,090 lines) | 1.73 s / 2.84 s | 1.67 s / 1.27 s / 0.21 s |
| Mathlib/Data/Matrix/Basic.lean (1,155 lines) | 5.18 s / 8.93 s | 5.03 s (line 123) / 0.65 s (line 992) / 0.27 s (line 1150) |

The goal is the bottom column everywhere: an edit's cost is its own command's, wherever it is in the file.

The first version of FR1 (gate build of `wip/incremental-elab`, Dec 18, same machine and files; the proof cache off; outputs byte for byte the clean run's, or stock's own `--incr-load`'s where those differ, OQ3):

| File | clean `lean -o` | `--incr-load`, proof edited at the top / middle / bottom |
|---|---|---|
| Mathlib/Order/Basic.lean | 2.2 s | 0.29 s / 0.27 s / 0.24 s |
| Mathlib/Algebra/Field/Basic.lean | 1.3 s | 0.25 s / 0.26 s / 0.27 s |
| Mathlib/Data/Matrix/Basic.lean | 7.0 s | 0.34 s / 0.35 s / 0.34 s |

## Terms

- **Snapshot**: what `--incr-save=F` writes at the end of a run (Lean's `IncrSnapshot`: the whole snapshot tree, every command's state; slean adds the recordings, FR4) and `--incr-load=F` maps back in.
- **Edited commands**: spec 031 FR99's: from the command holding the edit's start to the first command starting at or after its end, in the text the snapshot was saved from.
- **Later commands**: the commands after the edited commands.
- **Shift**: what the edit moves the later commands by: bytes, and lines (an edit inside the edited commands never moves a later line's columns).
- **Changes**: what the edited commands, elaborated again, leave different from the snapshot: the constant parts they added (spec 031's interface and body: a theorem whose proof changed changes its body only), the extensions they wrote and, for an extension written key by key, the keys (spec 031 FR89), and the command state outside the environment (scopes, options, name generators, linter states).
- **Replayable**: a later command none of whose recorded reads (spec 031 FR88, its tasks' included) touches a change, by spec 031 FR99's rules, and whose recording read nothing the recordings do not track (the source outside the command, positions, files, globals, time, processes: spec 031 FR92).

## Requirements

- **FR1 — Later commands that read no change are not elaborated again.** A `lean` run with `--incr-load=F` on a text whose edit F's commands do not all hold MUST elaborate the edited commands again and MUST NOT elaborate a replayable later command again: its result comes from F (FR3). The first later command that is not replayable, and every command after it, MUST be elaborated as Lean elaborates them.
- **FR2 — Exact outputs.** Whatever FR1 skips, a run with `--incr-load` MUST write the files and print the messages stock Lean's `--incr-load` writes and prints on the same snapshot and text: every `.olean` part, the `.ilean`, the `.ir`, the C code with `-c`, the messages (text, severity, position, order) and the exit code, byte for byte. These are a run's without `--incr-load` on the same text but for what stock's own `--incr-load` changes (OQ3).
- **FR3 — The state after the later commands is the snapshot's, patched.** The state a run with skipped later commands ends with MUST be F's final state with the changes applied key by key: the constants the edited commands added (a theorem's new proof in place of its old one), the edited commands' entries in extensions written key by key (their declaration ranges), the modules the file uses (`extraModUses`, in the order a run without the snapshot adds them), and every later command's messages, declaration ranges and module documentation moved by the lines the edit added or removed. A change that cannot be applied key by key (an extension written as a whole that a later command also wrote), and an edit that moves positions the patch does not move (the later commands' bytes when a `.ilean` is written, their info trees holding the loaded text's positions; a later `sorry`, whose name holds its position), MUST make the later commands not replayable.
- **FR4 — Snapshots carry the recordings.** `--incr-save` MUST record every command's reads (spec 031 FR88), the reads of the tasks it spawns included, and the kernel's unfoldings of the file's own theorems as reads of their bodies, and MUST store them in the snapshot's own region, beside its root (no file of their own: DEC-5). A run that records MUST elaborate and check exactly as one that does not (spec 031 FR94). A run that skipped later commands MUST NOT save its snapshot: each skipped command's own state is the loaded run's (DEC-4).
- **FR5 — A proof body is read only by forcing it.** Every read of a theorem's proof by a later command MUST be recorded as a read of its body: `Environment.find?` and the kernel's unfolding of the theorem, the two ways Lean's asynchronous elaboration lets a command see a proof. Reads of a theorem's statement (`findConstVal?`, `findAsync?` with its signature) MUST be recorded as reads of its interface only.
- **FR6 — Edits that change what later commands see.** An edit to a macro, a notation, an attribute (`@[simp]`, `instance`, a `local` or `scoped` one), a definition's body, a theorem's statement, `variable`, `set_option`, `open`, `namespace` or `section`, and blank lines inserted above a declaration, MUST each give FR2's outputs; FR1 then elaborates again every later command that reads what changed.
- **FR7 — Saving does not slow the build down.** *(review)* `--incr-save` SHOULD NOT lengthen a run past the time to write its outputs: the snapshot is written after them, in a process of its own forked for it (spec 010 FR27), which the run does not wait for. Today it costs 60 % (Matrix/Basic 5.18 s → 8.23 s).
- **FR8 — Importers of a module whose proofs alone changed (phase 2).** *(review)* When `lake build` rebuilds a module whose changes are the bodies of theorems only, an importer that read none of those bodies (its own snapshot's recordings, FR4, at the module level) SHOULD keep its outputs without being rebuilt; its trace is brought up to date as a rebuild would leave it.
- **FR9 — Edits measured.** `cargo xtask incr-bench` MUST edit one proof at the top, middle and bottom of Mathlib's Order/Basic, Algebra/Field/Basic and Data/Matrix/Basic and of FR6's kinds, run `lean -o` without and with `--incr-load` of the unedited file's snapshot, report both wall times, and fail when FR2's outputs differ.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: xtask incr-bench (to come with the first prototype): with --incr-load, the edited command elaborated alone, the later commands' replay counted` | review |
| FR2 | `review: xtask incr-bench compares every output byte for byte against the run without --incr-load, for every edit` | review |
| FR3 | `review: unit tests of the patch (a theorem's body replaced; declaration ranges moved by lines and bytes; a whole-state change refusing the replay) with the first prototype` | review |
| FR4 | `review: the recordings stored and loaded back with the snapshot; recording on and off give the same .olean (spec 031 FR94)` | review |
| FR5 | `review: kernel unfoldings of local theorems recorded as body reads; a later decide or rfl that unfolds the edited theorem elaborated again` | review |
| FR6 | `review: xtask incr-bench's negative controls, each edit kind of FR6` | review |
| FR7 | `review: wall time of lean -o with and without --incr-save on the three files` | review |
| FR8 | `review: phase 2 design before it is built` | review |
| FR9 | `review: xtask incr-bench exists and runs in the nightly` | review |

## Decision log

### DEC-1 — Lean's snapshots and slean's recordings, not a new cache

vjeux asked (Dec 18, through the coordinator) for early cut-off incremental elaboration of the command after a one-proof edit, keyed per command by the import closure, the command's text, a fingerprint of the visible environment before it and its scopes and options. Lean already keeps every command's state in its snapshots, and `--incr-load` already reuses the commands before an edit and the tactic blocks before an edit inside a command (Language.Lean.process); slean already records what each command reads at the choke points (spec 031 FR88–FR91). The cut-off is built on both: a recording is that key with its components measured instead of assumed: the reads are what the command saw, so a fingerprint of the whole visible environment per command (every extension's state hashed, cost growing with the environment) is not needed, and proof bodies are left out because the recordings see when they are read (FR5), not by assumption. Rejected: a separate on-disk per-command cache of environment deltas, which would duplicate the snapshot and need a serializer for every extension's state (closures included). Dec 18, 2026.

### DEC-2 — The final state is patched, not each command replayed

A replayable later command leaves in the snapshot exactly the state it would leave now, except at what the edited commands changed (which it did not read) and at its own positions. So the run's final state is the snapshot's final state patched by the changes (FR3), with no command run or replayed one by one; a later command that is not replayable ends the cut-off (FR1). Re-elaborating only the commands that read a change (spec 031 DEC-8's rejected option) needs the state each skipped command leaves, which the patch gives at any point; it is left for after the first version. Dec 18, 2026.

### DEC-3 — Proofs are seen only by forcing them

Lean elaborates theorem bodies in tasks and lets later commands run before them (Elab.async); a command that needs a proof forces it through `Environment.find?`, and the kernel unfolds a theorem's value only when a definitional check needs it (proof irrelevance answers first for propositions). Recording both (FR5) is what makes a proof edit invisible to the later commands that do neither, the case of almost every command after a proof (spec 031 FR95). Dec 18, 2026.

### DEC-4 — No snapshot is saved after a cut-off

Only the final state is patched (DEC-2): the state each skipped command leaves in the snapshot is the loaded run's, with the edited theorem's old proof and the old positions. A later run that reused the commands up to one of them and elaborated from there would end with those. So a run that skipped commands keeps the snapshot already on disk, consistent with its own text, and the next run computes its edit against that text. Patching every skipped command's state would lift this; the cost is one patch per command. Dec 18, 2026.

### DEC-5 — No files beside the build's own

vjeux approved (Dec 18, 11:10 PT, through the coordinator) collapsing slean's files on disk into four kinds, with no new sidecar file for this spec. The recordings go in the snapshot's region, as a second field of its root (`(IncrSnapshot, (tag, bytes))`), not in a file beside the snapshot. For Lake (FR8), a module's snapshot and recordings are to be an optional section of its `.slean` (`SLEANPK\x01`), its tag agreed with the pack format's owner. Dec 18, 2026.

## Open questions

- **OQ1 — Which outputs carry positions?** Messages, `declRangeExt` and `moduleDocExt` move with the lines an edit adds or removes; a `sorry`'s name holds its position (the cut-off declines); info trees, read for the `.ilean`, are not moved (it declines when bytes move and a `.ilean` is written). spec 031 OQ1 asks which others do; FR9's byte comparison has found none on the three files' 32 edits.
- **OQ3 — Stock's own `--incr-load` is not a clean run's on every edit.** An edit that adds a linter warning to the edited command (a `skip` with no goal left) makes stock Lean's `--incr-load` write a `.olean.server` (its lint log) and `.olean.private` that differ from its clean run's, by 162 bytes and 1 on Algebra/Field/Basic; slean's, with or without the cut-off, are stock's `--incr-load` outputs byte for byte. So does the `.ilean` of any run with `--incr-load`, stock's as slean's: its references' usages lose the name of the declaration holding them (`[1133, 21, 1133, 31]` where a clean run writes `[1133, 21, 1133, 31, "Matrix.sum_mulVec"]`, Data/Matrix/Basic). FR2's reference is therefore stock's `--incr-load`; a Lake build that loads snapshots (FR8's phase) must fix the `.ilean` or not write it from a loaded run.
- **OQ2 — The proof cache's cost.** spec 017 FR48's proof cache made these files slower (Field/Basic 1.47 s with it, 1.01 s without; Matrix/Basic 5.92 s, 5.19 s); whether the cut-off makes it unnecessary for edits, or it should stay for the edited command, is measured with FR9.
