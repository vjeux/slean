**ID**: `007-configuration` · **Created**: 2026-12-14 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-jit · **Builds on**: spec 003, spec 006, spec 011, spec 015, spec 017

# Configuration: slean's environment variables, caches and secret

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean grew one environment variable per experiment, one cache directory per subsystem and one secret per cache: by Dec 14 the binary read 122 `SLEAN_*` variables, eight crates each worked out the cache directory, and three files under `~/.config/slean` held keys. A user should find one short list of knobs, one cache directory and one secret, and a contributor should find one place that reads them (the `slean-base` crate), with a check that keeps it that way.

## Terms

- **Cache root**: the directory every cache slean writes lives in: `$XDG_CACHE_HOME/slean`, else `$HOME/.cache/slean`.
- **Secret**: 32 random bytes of the user's, in `$XDG_CONFIG_HOME/slean/key` (else `~/.config/slean/key`), readable by its owner only, outside the cache root.
- **Purpose**: what a key derived from the secret authenticates (import images, sealed shared libraries, the record of validated `.olean` files).

## Requirements

- **FR1 — One cache root.** *(review)* Every cache slean writes for its user (import images, regions, proof terms, CDN objects, plugin shims, the exact index, the record of validated `.olean` files, the lake path's files) MUST be a directory or file of the cache root, found through `slean_config::cache_root` / `cache_dir`; an empty `XDG_CACHE_HOME` or `HOME` MUST count as unset, and with neither set there MUST be no cache root (each cache then keeps nothing, or uses a directory of the user's own among the temporary files, FR11).
- **FR2 — One secret, one key per purpose.** Everything slean authenticates on disk with a per-user secret (import images, spec 011 FR11; sealed shared libraries, spec 003 FR14; the record of validated `.olean` files, spec 017 FR22) MUST use a key derived from the one secret for its own purpose (BLAKE3's key derivation, so that what one purpose authenticates never passes for another's). The secret MUST be made on first use whole (written to a file of its own, then linked into place: the first link wins, and no reader sees part of one) and owner-only, and a secret others can read or write, or one not 32 bytes long, MUST be refused.
- **FR3 — Ten variables for users.** The variables a user sets MUST be exactly slean-base's `USER_VARS`, each documented there: `SLEAN_PROOF_CACHE`, `SLEAN_CDN`, `SLEAN_PACK`, `SLEAN_JIT`, `SLEAN_REPL_SERVER`, and the four lists of FR4–FR6.
- **FR4 — One log variable.** A subsystem's diagnostics MUST be asked for with `SLEAN_LOG=<area>[=<file>][,…]` (`slean_config::log`): the area's lines on stderr, or appended to the file in one write each; `all` stands for every area not named. The areas MUST be listed in `LOG_AREAS`.
- **FR5 — One switch-off variable.** A subsystem on by default MUST be turned off with `SLEAN_OFF=<feature>[,…]` (`slean_config::off`), its feature listed in `OFF_FEATURES`.
- **FR6 — Tuning and debugging lists.** A number a user may tune (a threshold, a size, a thread count, a timeout) MUST be read with `SLEAN_TUNE=<key>=<value>[,…]` (`slean_config::tune`; the last value of a key wins, an unparsable one counts as unset), and a developer's check or trace with `SLEAN_DEBUG=<flag>[,…]` (`slean_config::debug`), each listed in `TUNE_KEYS` or `DEBUG_FLAGS`.
- **FR7 — Internal variables say so.** A variable slean sets for its own processes or tests MUST be named `SLEAN_INTERNAL_*` and listed in `INTERNAL_VARS`.
- **FR8 — The list is checked.** `cargo xtask env-check`, run by pre-push, MUST refuse a `SLEAN_*` variable named in a string literal of slean's crates (their `tests/` and `benches/` left out, and the tools that only pass variables to what they test) that FR3 and FR7 do not list and that is not among `LEGACY_VARS`, the variables of before the consolidation not yet moved under FR4–FR7, a list that MUST only shrink; and an area, feature, key or flag passed to slean-base as a literal that its list does not name.
- **FR9 — Every cache has a budget, and `slean gc`.** Each cache directory of FR1 MUST be kept under a budget as it is written, its least recently used entries removed first (a directory as a whole; never one modified in the last ten minutes, which a process may still be writing): proof terms (`proof-cache-max-gb`), CDN objects (`cdn-max-bytes`), library-search indexes (`exact-index-max-bytes`; 20 GiB when every process saves, an opt-in), plugin shims (`plugin-shims-max-bytes`) and module summaries (slean-olean's logs of what an import reads of each module file, `module-summaries-max-bytes`). Unless its own knob is set, each MUST default to its share of one total budget, `SLEAN_TUNE=cache-max-gb` (default 9.25 GiB): 12, 2, 20, 2 and 1 37ths (3, 0.5, 5, 0.5 and 0.25 GiB; the region cache's 51 100ths of 25 GiB, the unpacked compact databases' 4 49ths, spec 017 DEC-9, and Lake's snapshots' 8 45ths, spec 043 DEC-8, went with them), so that a user's cache root stays within the total however many projects they build. `slean gc` MUST bring every cache under its budget at once, remove the entries no version of slean reads (the relational database's `db/` and `hydrated/`, the region cache's `regions/`, the unpacked compact databases' `unpacked-db/`, Lake's snapshots of elaborations' `incr/`, the old `lean --version` answers, in the root and in `lean-version/`, which each workspace's plan holds since spec 031 FR111, other formats' validated-olean records, the secrets of before FR2), and print each cache's size before and after.
- **FR10 — Old names are refused everywhere.** The variables the consolidation renamed or removed (slean-base's `RETIRED`) MUST NOT appear anywhere in `crates/` (tests and tools included), `xtask/src` or `tests/`, in code or prose: a check or test that still sets one runs without it, silently (perf-jit found the Lake checks' "Lake's own build" runs building natively). `cargo xtask env-check` refuses each, naming the registry for its new form.
- **FR11 — What slean reads back is the user's own.** A file that slean writes to read it again, or to have a process it starts read it, MUST lie where nobody but the user can write: in the workspace, in a cache (FR1), or where no cache can be written in `<name>-<user id>` among the temporary files, a directory that slean makes with mode 700 and takes only when it is one of this user's, no link, and closed to everybody else (`slean_olean::archive::own_temp_dir`). What stock Lean does without a home, slean MUST do too: the libraries it needs to load a plugin and to link a program (spec 015 FR18, spec 035 FR10) then lie there, sealed under a key of that directory's own (FR2). A temporary file for one run alone MUST be made new, under a name of its own (Lean's `createTempFile`). With no such directory either, slean does without: it downloads nothing. (Dec 22: without a home, downloads went to `/tmp/slean/cdn`, where what had been unpacked was believed by its name; and the list of a module's native imports, whose initializers `lean` runs, went to a name in the temporary directory that anybody could work out: another user of the machine could put his own there first, or change it before `lean` read it. And a module that loads a plugin failed without a home, `error loading library, libleanshared.so`.)

## Verification plan

| Req | Verification | Level |
|-----|--------------|-------|
| FR1 | slean-base `the_cache_root_follows_xdg_then_home`; `review: no crate but slean-base reads XDG_CACHE_HOME for slean's own caches` | unit, review |
| FR2 | slean-base `one_secret_gives_each_purpose_its_own_key`, `a_secret_others_can_read_is_refused`, `concurrent_first_uses_agree_on_one_secret` | unit |
| FR3 | slean-base `the_registry_names_each_variable_once`; `slean_pack_turns_packs_off_with_0_off_or_false` (DEC-3: SLEAN_PACK set to 0, off or false) | unit |
| FR4 | slean-base `log_areas_go_to_stderr_or_their_file` | unit |
| FR5 | slean-base `the_registry_names_each_variable_once`; `xtask env-check` | unit, integration |
| FR6 | slean-base `tune_reads_the_last_value_of_a_key` | unit |
| FR7 | slean-base `the_registry_names_each_variable_once` | unit |
| FR8 | xtask `unlisted_names_are_refused`; `xtask env-check` (pre-push) | unit, integration |
| FR9 | slean-base `the_oldest_entries_go_first_down_to_nine_tenths`, `the_default_budgets_add_up_to_the_total`, `evict_lru_removes_whole_old_entries_only`, `stale_entries_are_the_dead_ones_only`; `xtask ide-smoke` (its gc steps: lean gc on a cache root over a 1 MiB budget brings plugin shims, module summaries and lean --version answers under theirs and removes five dead entries, unpacked-db among them) | unit |
| FR10 | xtask `retired_names_are_refused`; `xtask env-check` (pre-push) | unit, integration |
| FR11 | slean-olean `the_users_own_temporary_directory_is_no_one_elses`; `xtask lake-cdn-check` step 13 (without a home: downloaded into a directory of mode 700 among the temporary files; where one open to others stands in its place, holding a wrong file under the object's name, nothing is taken from it); `xtask lake-precompile-check` (its step "without a home": a package with a plugin and a program that need functions of Lean's which slean's library lacks, built and run as by stock Lean with no home and with one that cannot be made; step 8: a build with precompiled modules leaves nothing among the temporary files) | unit, integration |

## Decision log

### DEC-1 — One secret, a key derived per purpose

The three secrets of before (`image-key`, `seal.key`, `olean-validated.key`) became one, from which each purpose derives its key with BLAKE3's key derivation (its purpose string as the context). A user then has one file to protect, back up or delete, and still nothing one purpose authenticates passes for another's: the keys share no bytes an attacker could reuse across purposes. The records authenticated under the old secrets miss once after the change (images saved again, shims rebuilt, regions walked once), which costs less than carrying three secrets forever. The coordinator, Dec 14 (item 6 of the pre-launch cleanup, approved by vjeux): "one shared helper for cache root + one secret key".

### DEC-2 — Four lists instead of a variable per knob, and no aliases

`SLEAN_LOG`, `SLEAN_OFF`, `SLEAN_TUNE` and `SLEAN_DEBUG` hold what 122 variables did, so that a user reads one short list of documented knobs, and a new diagnostic, switch or number is an entry in slean-base's registry rather than a new variable. The old names are not kept as aliases (AGENTS.md: breaking changes are fine; nobody depends on slean yet); the callers in xtask, the oracle and the tests change in the same commits, and the coordinator broadcasts each rename table. Approved by the coordinator for vjeux, Dec 14: "8 documented user knobs + SLEAN_LOG, plus SLEAN_OFF / SLEAN_TUNE / SLEAN_DEBUG / SLEAN_INTERNAL_*, … zero legacy aliases, pre-push env-check enforcing the registry".

### DEC-3 — Rename `SLEAN_OLEAN=1` to `SLEAN_PACK=0`

vjeux, Dec 19, 2026: "Should we rename the env variable to be sleanpack=0 since it's no longer just olean" -> "Yes".

**Why.** Under spec 017 DEC-10, slean's pack format holds not just `.olean*`/`.ir*` but also `LakeTraces` and `Ilean` (with zero `.c` on disk by default), so disabling pack mode restores every loose stock Lean/Lake file (`.olean*`, `.ir*`, `.ilean`, `.c`, `.trace`, `.hash`, `.setup.json`). Every other user opt-out in FR3 (`SLEAN_CDN=0`, `SLEAN_PROOF_CACHE=0`) uses `=0` to disable a slean feature; `SLEAN_OLEAN=1` was inverted and misnamed. Replace `SLEAN_OLEAN` in `USER_VARS`, code, tests, docs, and specs with `SLEAN_PACK` (default on; `SLEAN_PACK=0` / `off` / `false` or `--olean` enables stock loose-file compatibility mode), deleting `SLEAN_OLEAN` with no compatibility alias (spec 006 DEC-8). Dec 19, 2026.
