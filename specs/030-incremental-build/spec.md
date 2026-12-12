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
- **FR11 — The daemon is opt-in.** `slean <file>` MUST be served by the resident daemon (INCREMENTAL.md 12) only when `SLEAN_DAEMON` is `1`, `true`, `on` or `yes`, or when the first argument is `--daemon`, and MUST run as before otherwise. A served check MUST print on stdout and stderr what the daemon's frontend printed for it, in the client's working directory and with its options, and exit with its code.
- **FR12 — Served checks match cold runs.** A served check MUST print the same messages and exit with the same code as the same command line run cold, whatever the daemon checked before: other files, and earlier versions of the same file.
- **FR13 — What the daemon does not serve runs cold.** A command line other than a check of one file with `-D`, `-E`/`--error`, `--json`, `-R`/`--root` and `-q` (writing `.olean`, `.ilean` or C files, `--run`, `--stdin`, `--setup`, the `--incr-*` flags, `-j`, memory and time limits, profiling, abbreviated or clustered options), a check the daemon declines, a daemon that cannot be reached and a daemon that stops before printing anything MUST lead to a cold run with the original arguments, `--daemon` removed, with nothing printed before it.
- **FR14 — One daemon per binary, environment and import set.** A check MUST be served only by a daemon running the same slean binary (path, size, modification time, inode) with the same Lean-relevant environment (the variables Lean, Lake, slean and their libraries read: `LEAN*`, `LAKE*`, `ELAN*`, `SLEAN_*` but the daemon's own `SLEAN_DAEMON*` except `SLEAN_DAEMON_FAST`, `CI`, `PATH`, `HOME`, the toolchain and locale variables, and the names `SLEAN_DAEMON_ENV_KEY` lists; every variable with `SLEAN_DAEMON_ENV=all`), in the same working directory when `LEAN_PATH` or `LEAN_SRC_PATH` has a relative entry, and for a file importing the same modules: a process runs the initializers of the modules it imports once, and an extension an import registers is unknown to the environments imported before it (a daemon that served two import sets panicked in Mathlib), so each import set has its own daemon, and files importing only the prelude share the first. Clients starting it concurrently MUST share one daemon.
- **FR15 — Stale imports are never reused.** A kept snapshot MUST be reused only while every module file its imports read has the size, modification time, inode and device it had when it was kept, and a snapshot whose module files were modified while it was made MUST NOT be kept.
- **FR16 — Reuse up to the first change.** A check MUST start from the file's previous snapshot, from which Lean's language processor reuses the header and every command before the first change, or, for a file without one, from the most recent snapshot of a file with the same imports and options, cut to its header and given the new module's name (`--incr-header-save` then `--incr-load`, in memory). Kept snapshots MUST hold full command data (`internal.cmdlineSnapshots` off), as reuse needs.
- **FR17 — Bounded resources.** The daemon MUST exit after `SLEAN_DAEMON_IDLE` seconds without a request (default 900), when its socket is removed or replaced, when its binary changes (no client reaches it then), and after a check that leaves it over `SLEAN_DAEMON_MAX_RSS` megabytes resident (default a sixth of the machine's memory) or past `SLEAN_DAEMON_IMPORTS` imports (default 3; Lean never frees an imported environment), and MUST keep at most `SLEAN_DAEMON_FILES` snapshots (default 8), dropping the least recently used. A client starting a daemon MUST first stop the least recently used daemons of its binary and environment past `SLEAN_DAEMON_MAX` (default 3).
- **FR18 — Edits inside one command (opt-in).** With `SLEAN_DAEMON_FAST=1` (part of the daemon's key) the daemon MUST collect every command's recording, the reads of the tasks it spawns included (FR2), and MAY answer a check of a changed file without elaborating the commands after the edit when the edit stays inside one command that has commands after it and keeps every line break, the text up to the end of that command parses to the same commands, the command state after it equals the previous run's outside the environment (scopes, options, name generators, linter states), and no later command's recording read a constant part, the constant set, an extension (or an extension key) that the edited command changed, nor anything the recordings do not track (the source, positions, files, globals, time), where a whole read of `declRangeExt` does not see a change to the edited command's own declarations (its whole readers, the linters' `getNamesFrom` and `Position.getDeclsAfter`, look only at the declarations at or after their own command), and a moved name generator counts only when a later message shows a fresh name: it elaborates the text up to the end of the edited command alone (from the previous snapshot, FR16) and reports the later commands' messages from the previous run. It MUST then finish the full check in the background before serving the next one, compare that check's report with the fast answer, and turn the fast path off for the rest of its life when they differ. Fast answers MUST print what cold runs print (FR12).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO: output fingerprints (added constants, messages) in `SLEAN_RECORD_LOG`, compared by `slean-record-report` for every reused command; TODO: the edit-replay oracle of INCREMENTAL.md 10 | integration, corpus |
| FR2 | `records_in_order_without_duplicates_or_own_writes`; `extension_reads_see_versions_and_own_writes_are_not_reads`; `nested_frames_record_separately`; `tasks_record_into_the_spawning_frame`; `active_only_inside_a_frame`; `task_hooks_carry_the_spawning_frame`; `tasks_run_in_their_creators_context` (slean-rt-core's task manager carries a task's creator's frame); `cargo xtask daemon-check` with `SLEAN_DAEMON_FAST=1` (a read missing from a recording shows as a fast answer its full run contradicts) | unit, corpus |
| FR3 | `keyed_reads_see_only_their_key` | unit |
| FR4 | `entry_writes_version_by_content`; `state_diffs_see_only_what_changed`; `entry_fingerprints_are_structural`; `key_versions_follow_the_final_value`; `typed_state_writes_version_by_content`; `typed_entry_writes_version_by_content`; `tree_map_rotation_diffs_reference_moved_subtrees`; `list_push_diffs_reference_the_old_list`; `typed_entries_with_closures_version_by_contents`; `typed_thunk_states_version_by_value` | unit |
| FR5 | `added_constants_get_fingerprints_from_their_command`; `local_constants_are_read_with_their_fingerprints`; `input_fingerprints_ignore_the_order_of_reads` | unit |
| FR6 | `volatile_results_are_not_cached` | unit |
| FR7 | `verifying_traces_cut_off_on_unread_changes` | unit |
| FR8 | `oracle heartbeats`; `oracle lean-tests`; `lazy_keys_compute_nothing_outside_a_recording` (crates/slean-record/tests/keyed_states.rs: no extension fingerprint, a blake3 hash, is computed outside a recording) | integration, unit |
| FR9 | TODO: an oracle corpus that records the file before and after the edit and runs `slean-record-report` (by hand, Mathlib/Order/Basic with the Ne.lt_of_le edit: 196 of 275 reused before frames followed tasks, when the reads of a command's tasks went unrecorded; Dec 12, with frames following tasks and extraModUses keyed by use: 142, and recording the unedited file twice reuses 143: the reads a command's tasks make after the command ends are not in its recording yet, so its input fingerprint, and the versions it gives its opaque writes, vary between runs. TODO: version a command once its tasks end. The daemon's fast path, FR18, compares states instead of versions) | corpus |
| FR10 | `name_keys_are_the_databases`; `name_fps_match_the_database` | unit |
| FR11 | `routed_checks_relay_output_and_exit_codes`; `checks_run_in_the_clients_directory`; `frames_and_requests_round_trip` | integration, unit |
| FR12 | `cargo xtask daemon-check` (cold and served runs of a corpus with seeded edit sequences, compared byte for byte; Dec 12 on 200 of Lean's tests/elab files, 3 edits each: 800 versions, 0 differences after the parse-error rule of FR16) | corpus |
| FR13 | `served_command_lines_read_as_the_shell_reads_them`; `other_command_lines_run_cold`; `unserved_command_lines_run_cold_with_nothing_printed`; `a_daemon_that_dies_falls_back_or_reports` | unit, integration |
| FR14 | `keys_follow_the_lean_environment`; `relative_search_paths_key_the_working_directory`; `one_daemon_per_environment_even_when_started_concurrently`; `sockets_name_the_import_set`; `one_daemon_per_import_set`; `new_files_start_from_a_snapshot_with_the_same_header` (socket parts) | unit, integration |
| FR15 | `snapshots_of_changed_imports_are_never_reused` | unit |
| FR16 | `new_files_start_from_a_snapshot_with_the_same_header`; `cargo xtask daemon-check` | unit, corpus |
| FR17 | `the_cache_keeps_the_most_recently_used`; `daemons_stop_and_exit_when_idle`; `daemons_exit_over_budget_or_when_their_binary_changes`; `one_daemon_per_import_set` | unit, integration |
| FR18 | `edits_are_the_differing_middle`; `the_edited_command_holds_the_whole_edit`; `later_commands_conflict_only_on_what_changed`; `quotation_contexts_move_only_through_collisions`; `positional_extensions_hide_earlier_declarations_from_whole_reads`; `collected_commands_include_their_tasks_late_reads`; `cargo xtask daemon-check` with `SLEAN_DAEMON_FAST=1` | unit, corpus |

## Decision log

### DEC-1 — Versions by content, not by writer

An extension's version comes from what a command writes: added entries, state differences (net no-op writes dropped), with the before-states of `sync` and `async` extensions. Rejected: versioning a write by the writing command's inputs, which re-versions every later write after any upstream change and makes every later reader stale. Dec 8, 2026.

### DEC-2 — Keyed accessors record keys, in the ports

Precision comes from recording the key a lookup asks for rather than the whole extension (INCREMENTAL.md 11, agreed with olean/db): `record_ext_key` and `write_ext_key` in the Rust accessors, with the whole-state access underneath run `unrecorded`. Rejected: recording whole-extension reads and refining them afterwards, which cannot tell which key a reader needed. Dec 8, 2026.

### DEC-3 — Whole-write epochs keep keyed reads sound

A write that bypasses an extension's keyed accessors (a realization's replay, a `modifyState` on a map's state) must invalidate the keyed readers: each extension's epoch moves with every write that is not key by key, by content, and keyed reads include it. Rejected: assuming every write goes through the accessors, which is unsound. Dec 8, 2026.

### DEC-4 — A key moves by its final value

The compiler saves a declaration twice, the first time with fresh ids that depend on earlier commands; other commands only see the last value, so a key's version moves by it. Rejected: moving by every value written, which makes every later reader of a recompiled declaration stale. Dec 8, 2026.

### DEC-5 — The daemon runs Lean's language processor on the previous snapshot

The resident daemon (FR11-FR17, spec 002 DEC-9's `perf-daemon` track) serves a check the way the language server's file worker serves an edit: Lean's own language processor (`Language.Lean.process`, slean-elab's port) runs with the file's previous snapshot as `old?` and reuses the header and every command before the first change, so a served check prints what a cold run prints by construction (the same driver, `runFrontend`'s steps, and Lean's own reuse rules); declaration-level reuse after the edit (FR9) comes next, on top. One process serves all files of one binary and environment, one request at a time; the client's output streams are pipes on descriptors 1 and 2 while a check runs, relayed over the socket, so a client knows whether anything was printed when a daemon dies. Rejected: forking a pre-imported process per check (forking a process whose task manager has threads leaves the child's task manager without its workers), the `--incr-save`/`--incr-load` files alone (measured on Mathlib/Order/Basic: saving costs 2 s and the 71 MB snapshot, and loading still maps every import and runs every initializer), and a language-server client reconstructing the command line's output from diagnostics (positions in UTF-16, captions, ordering). Dec 11, 2026.

### DEC-6 — The fast path compares command states, not recorded versions

The fast path (FR18) decides that a later command keeps its result from what the edited command changed, found by comparing the command state it leaves with the previous run's (the scopes and name generators, and in the environment the extension states and the constants the command added, structurally, with the changed keys of extensions written key by key), against the read keys each later command recorded. The versions the recordings carry are not used: once the reads of a command's tasks are recorded (FR2), when they land relative to the command's end varies between runs, and with it the input fingerprints and the versions of opaque writes (FR9's note). The answer is checked by the full run in the background, which also gives the next check its snapshot. Rejected: validating the later commands' recordings against versions (FR7) before they are deterministic; elaborating only the commands that read a change (it needs the state the reused commands leave, replayed, which no port provides); and fixing up message positions for edits that move lines (later). Dec 12, 2026.
## Open questions

- **OQ1 — Positions.** An edit that adds lines moves every later declaration range (`declRangeExt`, messages, info trees); INCREMENTAL.md 4 relocates them relative to the command. Which outputs carry absolute positions today?
- **OQ2 — Fresh ids in outputs.** Messages can print anonymous metavariable numbers that depend on earlier commands (INCREMENTAL.md 4, `FreshIdBase`); FR1's output check must compare them as Lean renders them.
