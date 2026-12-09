**ID**: `030-incremental-build` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: build · **Builds on**: spec 001

# Incremental elaboration: recording and reuse

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

After an edit, slean re-elaborates only the commands the edit can affect. Each command runs in a recording frame that notes what shared state it read (constants, extension states, keys of map-like extensions) with fingerprints, and what it wrote; a later elaboration reuses a command whose recorded reads all still see the same fingerprints. For someone editing a proof, only that proof reruns. Reuse must never change a result: a reused command's outputs are the ones re-elaborating it would give. The design is INCREMENTAL.md (sections 2 to 7 and 11); `SLEAN_RECORD_LOG` and `slean-record-report` measure it.

## Terms

- **Frame**: the recording of one command (lean-patches/0070's `sleanRecordCommandBegin`/`End`): its reads, its writes, the constants it added.
- **Version**: the fingerprint an extension's state (or one key of it) has after a command, derived from the content written.
- **Keyed read**: a lookup of one key of a map-like extension (`MapDeclarationExtension.find?`, the compiler's phase extensions), recorded as that key.
- **Epoch**: an extension's version under writes that are not key by key.

## Requirements

- **FR1 — Reuse is sound.** A command MUST be reused only when re-elaborating it gives the same outputs: the constants it adds, with their types and values, and its messages.
- **FR2 — Reads are recorded once, in order, at their choke points.** A read inside a frame MUST be recorded with the fingerprint it saw, the first one when repeated, and a frame's reads of state it wrote itself MUST NOT be recorded. Nested frames and the tasks a command spawns MUST record into their own frame.
- **FR3 — Keyed reads see their key.** A keyed read MUST depend on its key's value and on every write of the extension that is not key by key, and MUST NOT depend on writes of other keys.
- **FR4 — Versions follow content.** An extension's version MUST move by the content a command writes (entries, state differences) and MUST NOT move for a net no-op write (a scope pushed and popped). A key's version MUST move by the key's final value in the command.
- **FR5 — Added constants.** A constant a command adds MUST get a fingerprint derived from the command's inputs, and later reads of it MUST record that fingerprint.
- **FR6 — Volatile reads are never reused.** A command that made a volatile read (time, randomness, processes) MUST NOT be reused.
- **FR7 — Cut-off on unread changes.** A trace MUST stay valid when only state it did not read changed.
- **FR8 — Recording off changes nothing.** Without `SLEAN_RECORD_LOG`, the command frames MUST leave elaboration's results and heartbeats unchanged.
- **FR9 — Precision on a proof edit.** On `Mathlib/Order/Basic.lean`'s `Ne.lt_of_le` proof edit, the recording SHOULD reuse every command but the edited one.
- **FR10 — Keys are the database's name fingerprints.** A keyed read or write MUST name its declaration by the database's fingerprint of the name (DATABASE.md), whether a raw port or a port on the safe API records it (`slean_record::keyed`), so that the reads and writes of one key meet.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO: output fingerprints (added constants, messages) in `SLEAN_RECORD_LOG`, compared by `slean-record-report` for every reused command; TODO: the edit-replay oracle of INCREMENTAL.md 10 | integration, corpus |
| FR2 | `records_in_order_without_duplicates_or_own_writes`; `extension_reads_see_versions_and_own_writes_are_not_reads`; `nested_frames_record_separately`; `tasks_record_into_the_spawning_frame`; `active_only_inside_a_frame` | unit |
| FR3 | `keyed_reads_see_only_their_key` | unit |
| FR4 | `entry_writes_version_by_content`; `state_diffs_see_only_what_changed`; `entry_fingerprints_are_structural`; `key_versions_follow_the_final_value`; `typed_state_writes_version_by_content`; `typed_entry_writes_version_by_content`; `tree_map_rotation_diffs_reference_moved_subtrees`; `list_push_diffs_reference_the_old_list`; `typed_entries_with_closures_version_by_contents`; `typed_thunk_states_version_by_value` | unit |
| FR5 | `added_constants_get_fingerprints_from_their_command`; `local_constants_are_read_with_their_fingerprints` | unit |
| FR6 | `volatile_results_are_not_cached` | unit |
| FR7 | `verifying_traces_cut_off_on_unread_changes` | unit |
| FR8 | `oracle heartbeats`; `oracle lean-tests`; `lazy_keys_compute_nothing_outside_a_recording` (crates/slean-record/tests/keyed_states.rs: no extension fingerprint, a blake3 hash, is computed outside a recording) | integration, unit |
| FR9 | TODO: an oracle corpus that records the file before and after the edit and runs `slean-record-report` (by hand on main: 196 of 275 reused, and recording the unedited file twice reuses all 275; the other 78 depend on extraModUses read whole by recordExtraModUseCore's `contains`, which a lean-patch keying it by entry would make precise) | corpus |
| FR10 | `name_keys_are_the_databases`; `name_fps_match_the_database` | unit |

## Decision log

### DEC-1 — Versions by content, not by writer

An extension's version comes from what a command writes: added entries, state differences (net no-op writes dropped), with the before-states of `sync` and `async` extensions. Rejected: versioning a write by the writing command's inputs, which re-versions every later write after any upstream change and makes every later reader stale. Dec 8, 2026.

### DEC-2 — Keyed accessors record keys, in the ports

Precision comes from recording the key a lookup asks for rather than the whole extension (INCREMENTAL.md 11, agreed with olean/db): `record_ext_key` and `write_ext_key` in the Rust accessors, with the whole-state access underneath run `unrecorded`. Rejected: recording whole-extension reads and refining them afterwards, which cannot tell which key a reader needed. Dec 8, 2026.

### DEC-3 — Whole-write epochs keep keyed reads sound

A write that bypasses an extension's keyed accessors (a realization's replay, a `modifyState` on a map's state) must invalidate the keyed readers: each extension's epoch moves with every write that is not key by key, by content, and keyed reads include it. Rejected: assuming every write goes through the accessors, which is unsound. Dec 8, 2026.

### DEC-4 — A key moves by its final value

The compiler saves a declaration twice, the first time with fresh ids that depend on earlier commands; other commands only see the last value, so a key's version moves by it. Rejected: moving by every value written, which makes every later reader of a recompiled declaration stale. Dec 8, 2026.

## Open questions

- **OQ1 — Positions.** An edit that adds lines moves every later declaration range (`declRangeExt`, messages, info trees); INCREMENTAL.md 4 relocates them relative to the command. Which outputs carry absolute positions today?
- **OQ2 — Fresh ids in outputs.** Messages can print anonymous metavariable numbers that depend on earlier commands (INCREMENTAL.md 4, `FreshIdBase`); FR1's output check must compare them as Lean renders them.
