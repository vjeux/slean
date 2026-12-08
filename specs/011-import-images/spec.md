**ID**: `011-import-images` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: runtime · **Builds on**: spec 001, spec 010

# Import images

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Importing a large library (`import Mathlib`) builds an `Environment` from thousands of .olean files, and that takes seconds every time. slean's heap images (`slean-image`, wired in by lean-patches/0040) save the imported environment the first time and map it back on later identical imports. A hit costs milliseconds of mapping plus the modules' initializers. An image must never change what a file does: a hit has to produce the environment a fresh import would have built. A run whose environment could differ must miss.

## Terms

- **Key**: the digest an import is filed under: the imports, options, trust level, import flags, imported module names, the identity of every .olean region (file identity and mapping), the slean binary and the loaded libraries.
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

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `import_cache_hits_only_identical_keys` | unit |
| FR2 | `import_keys_ignore_library_order` | unit |
| FR3 | `import_save_reuses_the_libraries_of_its_load`; `oracle lean-bench` (its images pass fails an item that saved and then did not hit, the Mathlib programs included) | unit, integration |
| FR4 | `xtask images-aot-check`; `native_libraries_make_hits_run_every_module_initializer` | integration, unit |
| FR5 | `import_cache_hits_only_identical_keys` (a damaged image's reject line names its reason) | unit |
| FR6 | `graph_round_trips_mapped_and_relocated`; `unevaluated_thunks_stay_unevaluated`; `census_counts_without_forcing`; `external_objects_cannot_be_saved` | unit |
| FR7 | `eviction_removes_least_recently_used_images` | unit |

## Decision log

### DEC-1 — The key names the libraries, sorted, as recorded at lookup

On Dec 8 every `import Mathlib` missed. The save key differed from the lookup key: the dynamic loader listed two system libraries in a different order between runs, and the import loaded more libraries between lookup and save. Keys now use the sorted library list, and a save reuses the list its lookup recorded (26cb839). Rejected: leaving libraries out of the key, which would hit an image whose closures point into code that isn't there. Dec 8, 2026.

### DEC-2 — Load ahead-of-time libraries before the lookup, and run every initializer on a hit

On Dec 8, with `SLEAN_AOT=1`, a saved image was rejected on every later run. The AOT library was loaded at the first native call, after the lookup, so the image's closures into it could not be relocated. Loading the import's AOT libraries before the key is computed fixed the reject, but the hit then crashed: lean-patches/0040 ran only the modules with `[init]` entries, as `--incr-load` does, and that assumes native code was initialized at startup. Modules in a dynamically loaded library get their initializer only from `runModInit`. A hit now runs every module's initializers when a native library was loaded. Running them always would cost 64 ms on `import Mathlib`, hence the condition (b39e59c). Dec 8, 2026.
