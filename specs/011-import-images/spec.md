**ID**: `011-import-images` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 001, spec 010

# Import images

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Importing a large library (`import Mathlib`) builds an `Environment` from thousands of .olean files, and that takes seconds every time. slean's heap images (`slean-image`, wired in by lean-patches/0040) save the imported environment the first time and map it back on later identical imports. A hit costs milliseconds of mapping plus the modules' initializers. An image must never change what a file does: a hit has to produce the environment a fresh import would have built. A run whose environment could differ must miss.

## Terms

- **Key**: the digest an import is filed under: the imports, options, trust level, import flags, imported module names, the identity of every .olean region (file identity and mapping), the port switches set (FR14), the slean binary and the loaded libraries.
- **Hit, miss, reject**: a lookup that maps an image back; finds none; finds one but cannot use it.
- **Native library**: a shared library that can hold compiled modules: an ahead-of-time library (`slean build --aot`), a `loadDynlib` library or a plugin.

## Requirements

- **FR1 — Hits only for identical keys.** A lookup MUST hit only an image saved under the same key. A change to any key part MUST miss. That includes an .olean file rewritten in place with the same size and modification time.
- **FR2 — Keys ignore the loader's library order.** The key MUST NOT depend on the order in which the dynamic loader lists the loaded libraries.
- **FR3 — A save is found by the next identical lookup.** An image MUST be filed under the key its own lookup computed, with the libraries recorded at that lookup, even when the import loads more libraries before the save. Running the same command twice MUST hit on the second run, `import Mathlib` included.
- **FR4 — Native libraries.** When imported modules have an ahead-of-time library, it MUST be loaded before the key is computed, both at lookup and at save. That way the key names it and a later run can relocate the image's closures into it. On a hit, every imported module's native initializer MUST run, as `finalizeImport` runs them, whenever a native library was loaded. Otherwise only the modules with `[init]` work run theirs.
- **FR5 — Rejections are explained.** An image that is found but not used (damaged, saved for another key, or not relocatable in this process) MUST be logged in `SLEAN_IMAGE_LOG` as `reject <key> <pid> <reason>`, and the import MUST proceed as a miss.
- **FR6 — Faithful contents.** An image MUST map back the saved object graph exactly: sharing preserved, thunks left unevaluated, and relocation onto .olean regions mapped at other addresses. Objects that can't be saved (external objects) MUST make the save fail instead.
- **FR7 — Bounded cache.** When the image directory exceeds its budget, the least recently used images MUST be evicted first.
- **FR8 — Read-only processes.** With `SLEAN_IMAGES=load` a process MUST use images but MUST NOT write images or markers: slean's resident daemon (spec 030 FR17) runs so, since it may import one import set more than once, and a second import's snapshot also walks the first import's objects (Mathlib's Hindman.lean: 55 million objects, 1.4 GB in 36 s instead of 1.9 million, 80 MB in 1 s).
- **FR9 — Only a process's first import saves.** A save MUST be refused (logged in `SLEAN_IMAGE_LOG` as `reimport <key>`, leaving neither an image nor a marker) when the process already started an earlier import: a later import's environment reaches the earlier imports' objects, so its snapshot would walk them all (a re-import in one process walked 1.96 GB of objects against 86 MB for the same set in a fresh process).
- **FR10 — One saver per key.** At most one process MUST save a given key at a time: a saver takes the key's `<key>.saving` lock, created exclusively (`O_EXCL`), and the others skip saving at once (logged as `busy <key>`) without waiting; a lock older than 30 minutes (its saver died) is taken over. Concurrent `lean` processes of a parallel build importing one set would otherwise each compact and write the same image.
- **FR11 — Images are data.** *(spec 003 FR14)* An image MUST NOT be used unless it is authenticated, and it is refused otherwise (the import falls back to Lean's own). **At save**, the compacted graph MUST pass the full structural validation before it is sealed: every object inside the data section with a known tag, a consistent size and reference count 0; every pointer a scalar, an earlier object of the image (so the graph is acyclic) or a pointer into a dependency region at its base address; strings NUL-terminated UTF-8 with their cached length; a big number's digits inline; thunks with a value or a closure, finished tasks, promises with a task. An image whose closures point at anything but an exported Lean function MUST NOT be saved: the executable's (`l_…`), or one a loaded library exports (`l_…`, or `lp_…` for a Lake package's ahead-of-time compiled library, part of the key) under a name the process resolves to that very function; the image lists its closures' functions by name. The file is then sealed with an HMAC-SHA256 MAC over all its bytes (in 4 MiB parts), under a per-user key kept outside the image directory (`$SLEAN_IMAGE_KEY_FILE`, else `$XDG_CONFIG_HOME/slean/image-key`, else `~/.config/slean/image-key`, mode 0600). **At every load**, the file MUST be owned by the current user and writable by no one else (images are written mode 0600; they are mapped copy-on-write, where a later write to the file would show), the MAC MUST verify under that key (so every byte that loads is one the saver validated) unless the image's marker file `<key>.ok` holds HMAC(key, its identity: device, inode, size, modification and change times), which the saver writes for the file it wrote and a load writes after the MAC passes (a write to the image changes its change time, which no user can set, so the marker then no longer applies; loads touch the marker, not the image, and eviction reads the last use from it), and every closure the region's closure table lists MUST point at an address its listed name resolves to through the process's own symbol table.
- **FR12 — Saved when a key recurs across builds.** A key's image MUST be saved only at a sighting after its first that comes from another Lake build or from outside Lake: the first sighting writes `<key>.seen` holding its build (`lake <pid> <start time> <boot id>` of the parent Lake process, empty when the parent is not Lake), and a later sighting from the same build is logged `same-build <key>` and saves nothing. A cold build gives its import sets new keys, shared by many of its modules: a second module saving one would put its compaction on the build's critical path for an image no later build may use, while an import set that recurs in the next build is saved there. `SLEAN_IMAGES=always` saves at the first sighting.
- **FR13 — A key that cannot be an image is not compacted again.** A save that fails for a reason other than writing the file (the environment cannot be an image: an external object, closure code no image may name, a graph the save-time validation refuses) MUST leave `<key>.unsaveable`, holding the reason, and a later save of that key MUST NOT run (logged `unsaveable <key>`): its compaction would fail the same way at every import.
- **FR15 — Images are written off the import's critical path.** Unless `SLEAN_IMAGE_SYNC=1`, a save MUST run in a child process: the importing process forks one (`alloc::fork_with_allocator`, with the allocator's process-wide locks held across the fork), which forks the process that saves and exits at once, so that the importing process reaps it right away and goes on with its import while the image is written from a copy-on-write snapshot of its memory. The process that saves MUST release the save lock (`.saving`) once done, the importing process MUST NOT, and the save MUST be logged in the importing process's name. A save that cannot start in a child (the fork fails) MUST run in the importing process as before.
- **FR14 — Port switches are part of the key.** The key MUST include the port switches that are set (`SLEAN_RUST`, `SLEAN_RUST_CHECK`, `SLEAN_BUILTIN_CHECK`): an imported environment holds closures over the code they chose (a port's glue with its own captures, or the compiled original reading them), so an image saved under some switches MUST NOT be mapped under others (one saved with every port on and mapped with `-Lean.Elab.Tactic.Ext` crashed in its attribute closures). With none set the key is unchanged.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `import_cache_hits_only_identical_keys`; `digests_are_the_streams_over_what_was_written` | unit |
| FR2 | `import_keys_ignore_library_order` | unit |
| FR3 | `import_save_reuses_the_libraries_of_its_load`; `oracle lean-bench` (its images pass fails an item that saved and then did not hit, the Mathlib programs included) | unit, integration |
| FR4 | `xtask images-aot-check`; `native_libraries_make_hits_run_every_module_initializer` | integration, unit |
| FR5 | `import_cache_hits_only_identical_keys` (a damaged image's reject line names its reason) | unit |
| FR6 | `graph_round_trips_mapped_and_relocated`; `unevaluated_thunks_stay_unevaluated`; `census_counts_without_forcing`; `external_objects_cannot_be_saved` | unit |
| FR7 | `eviction_removes_least_recently_used_images` | unit |
| FR8 | `load_only_processes_write_no_images`; `daemons_read_images_without_writing_them` (slean-build) | unit, integration |
| FR9 | `only_the_first_import_of_a_process_saves` | unit |
| FR10 | `concurrent_saves_of_one_key_take_one_lock` | unit |
| FR11 | `tampered_images_are_refused`; `concurrent_first_saves_share_one_key`; `markers_certify_only_the_identity_they_name`; `eviction_reads_last_use_from_markers`; `images_of_unlisted_code_are_not_saved`; `a_changed_byte_breaks_the_mac`; `code_names_are_lean_functions_only`; `closures_point_only_at_listed_code`; `pointers_reach_only_objects`; `objects_are_well_formed`; `a_well_formed_graph_passes` | unit, integration |
| FR12 | `a_key_recurs_only_from_another_build`; `build_epoch_names_a_lake_parent_only` (the test runs itself through a link named after Lake, which runs it as the child) | unit |
| FR13 | `import_cache_hits_only_identical_keys` (an environment holding an external object: a failed save, then a skipped one) | unit |
| FR15 | `saves_run_in_a_child_that_releases_the_lock` (slean-image's unit tests: the save returns at once, another process saves and releases the lock) | unit |
| FR14 | `port_switches_are_part_of_the_key` | unit |

## Decision log

### DEC-1 — The key names the libraries, sorted, as recorded at lookup

The key holds the loaded libraries' identities, sorted, and a save reuses the list its lookup recorded. The dynamic loader lists libraries in an order that varies between runs, and an import loads more libraries between its lookup and its save, so a key computed at save time would never be found again. Rejected: leaving the libraries out of the key, which would hit images whose closures point into code that isn't loaded. Dec 8, 2026.

### DEC-2 — Ahead-of-time libraries load before the lookup; a hit then runs every initializer

An import's ahead-of-time libraries are loaded before its key is computed, because a saved image's closures point into them, and a later run can relocate those closures only into libraries that are loaded. Modules compiled into a dynamically loaded library get their native initializer only from `runModInit`, so when such a library is loaded, a hit runs every module's initializers, as `finalizeImport` does. Otherwise a hit runs only the modules with `[init]` work, as `--incr-load` does: running every initializer costs 64 ms on `import Mathlib`. Rejected: rejecting images when native libraries are loaded, which would leave the fastest configuration without images. Dec 8, 2026.
