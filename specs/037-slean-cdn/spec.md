**ID**: `037-slean-cdn` · **Created**: 2026-12-13 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-db · **Builds on**: spec 018, spec 035

# slean-cdn: prebuilt `.slean` databases for download

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Building Mathlib's `.olean` files takes hours. Mathlib has its own cache (`lake exe cache get`, 468 MB in 9,118 files for v4.36.0), but most Reservoir packages have none. slean can store a whole closure of modules as one pointer-free `.slean` file, byte-identical when hydrated (spec 018's value store). Measured on Dec 13, that is about 3.4 times smaller than generic compression (Init: 28 MB against 96 MB for `tar` and `zstd -19 --long`). A first download of Mathlib is still only at parity with its cache: 395 MB as a delta on Lean core plus 62 MB of Lake files, against 468 MB. The store's wins are elsewhere. A new revision is a delta paying only for changed modules (FR8). A file imports only the modules it needs, hydrated lazily (spec 018). The toolchain's own Lean core ships as a store (spec 035 FR8). And each project is one verified artifact. This spec publishes such files for Lean core, tagged Mathlib releases and popular Reservoir packages, and lets slean fetch them: a user installs the slean toolchain with elan (spec 035), and slean downloads one verified file for the dependencies of their project instead of building them. Publishing is driven from our own machines, as releases are (spec 035 DEC-1).

## Terms

- **Object**: one `.slean` database file, as `slean-db pack` writes it (spec 018): the interface tier and the value store of a closure of modules, a module set closed under imports.
- **Digest**: the BLAKE3-256 digest of an object file, in lowercase hex.
- **Content id**: the 16-byte BLAKE3 digest olean/db's value store records (`values::stored_id`), in lowercase hex. It covers the value store only, not the whole file.
- **Index**: the JSON document that maps a project at a revision, in one channel, to an object.
- **Channel**: one Lean build and database format: the Lean version and its githash (`lean --githash`), the database format version (`slean_db::format::VERSION`) and the value store layout (`values::LAYOUT`).
- **Channel tag**: `<lean version>-f<format version>.<layout>`, `v4.36.0-f6.1` say.

## Requirements

- **FR1 — Content-addressed objects.** An object MUST be named `<digest>.slean`. A fetched object whose size or digest differs from its name and the index's MUST be rejected and deleted. Its hydrated modules MUST be cached under its value store's content id (spec 018), so that the same modules hit the same cache however they arrived.
- **FR2 — One index per channel.** Each channel MUST have one index, `index.json`, holding its schema version, the channel (Lean version and githash, format version, layout) and for each published project and revision (`lean`, `mathlib@v4.36.0`, …) the object's digest, size, content id, roots, the modules it holds (or the name of a `<digest>.modules` asset listing them), and the digest and size of its Lake files asset (DEC-4), and the Lake packages it holds, each at the git commit it was built from (DEC-5). A project's imports are covered by an object exactly when every imported module is among its modules, and a workspace can use an object exactly when its `lake-manifest.json` pins each of the object's packages at the same commit. A fetcher MUST ignore fields it does not know, and MUST refuse an index whose schema version, format version or layout it does not know, and use a channel only when its githash is the running toolchain's.
- **FR3 — Immutable hosting.** Objects and indexes MUST be GitHub Release assets of the CDN repository, one release per channel, under its channel tag, never marked as the latest release. An object asset, once uploaded, MUST NOT be replaced or deleted; publishing adds assets and replaces only `index.json`.
- **FR4 — Verified fetch.** Fetching MUST be opt-in: off when `SLEAN_CDN` is unset, empty or `0`; `1` names the official repository's channel release (DEC-6); any other value is a channel release's download URL (a mirror, `https://` or `file://`). Plain `http://` MUST be refused except to this machine (`localhost`, `127.0.0.0/8`, `::1`: a loopback mirror, as a benchmark serves one), and redirects MUST go to `https://` or `file://` only. `slean` MUST fetch the object of a project's dependencies named by the channel's index into `$XDG_CACHE_HOME/slean/cdn/`, verify it (FR1) before any use, reuse a verified object without downloading it again, and resume an interrupted download. It MUST NOT touch the network when the project's imports are already built or cached locally, so that a build with nothing to do stays offline. A fetched object is data: nothing in it MUST be executed or `dlopen`ed (spec 003 FR14).
- **FR5 — A missing CDN is never an error.** When the index or an object cannot be fetched or fails verification, slean MUST fall back to the `.olean` files Lake builds or downloads, as stock Lean does. It MUST say so only in the log `SLEAN_CDN_LOG` names, never on standard output or standard error, whose bytes stay stock Lean's (spec 031).
- **FR6 — Local publishing.** `cargo xtask cdn publish` MUST build the objects of the projects it is given with the release toolchain, upload the ones the channel's release lacks, then upload the new index, and refuse to replace an object. It MUST NOT run in GitHub Actions or need any service but GitHub.
- **FR7 — A small bootstrapper.** An installer of at most 50 MB SHOULD install the slean toolchain for the machine's platform: it downloads that platform's archive of the latest release (spec 035), checks it against the release's `SHA256SUMS`, unpacks it as elan does and registers it with elan. It MAY then fetch Lean core's object for that toolchain's channel, through FR4's fetch. It is its own Rust binary, without the Lean runtime or any compiled Lean.

- **FR8 — Revision deltas.** An object MAY be published as a delta against a base object of the same channel: its index entry names the base by digest and content id, and a fetcher holding the base applies the delta to it, checking the result as FR1 checks an object, and fetches the full object otherwise.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `fetched_objects_are_verified_and_reused` | unit |
| FR2 | `indexes_refuse_what_this_slean_cannot_read`; `objects_cover_imports_within_their_modules`; `indexes_are_fetched_and_checked`; `objects_are_found_by_the_revisions_a_workspace_pins` | unit |
| FR3 | `channels_are_tagged_by_lean_format_and_layout`; `cdn_publish_adds_objects_and_never_changes_a_project` | unit |
| FR4 | `fetched_objects_are_verified_and_reused`; `fetching_is_opt_in`; `only_loopback_mirrors_may_be_plain_http`; `interrupted_downloads_resume`; `lake_files_are_fetched_and_checked_as_objects_are`; `lake_files_are_every_file_but_the_stores`; `packages_are_named_as_lake_names_them`; cargo xtask cdn get, the reference consumer, by hand on Dec 13: a one-module project published to a local mirror, fetched into a fresh copy at another path, is replayed by lake build; and Mathlib v4.36.0 (cdn build: 780 MB object, proofs omitted, and 62 MB of Lake files), fetched into a fresh project requiring it with no cache, after which lake build builds only the project (292 jobs, 4.0 s); `xtask lake-cdn-check` (lake's own use, SLEAN_CDN naming a local mirror: a git dependency installed and only the project built, Lean's lake build -v then replaying the dependency, a second build fetching nothing); on macOS arm64 (Dec 13), slean_cdn::install (Rust zstd) through cargo xtask cdn get fills a fresh copy of a one-module project, replayed by lake build | unit, integration |
| FR5 | `notes_go_to_the_named_log_only`; `xtask lake-cdn-check` (without SLEAN_CDN, and with SLEAN_CDN naming a missing mirror, slean's lake build is Lean's, exit code, stdout and stderr, the miss noted in SLEAN_CDN_LOG) | unit, integration |
| FR6 | `cdn_publish_adds_objects_and_never_changes_a_project`; cargo xtask cdn build (refuses a toolchain without slean-release.json), by hand on Dec 13: a one-module project and Mathlib v4.36.0 built with the published v4.36.0-slean.1.0.0 | unit, integration |
| FR7 | `the_bootstrapper_installs_a_checked_release_for_elan`, `names_follow_releases_and_elan` (slean-install); by hand on Dec 13: v4.36.0-slean.1.0.0 installed from GitHub in 24 s, then listed and run by elan 4.5.0 (on macOS arm64: 152 s, network-bound, 1.5 MB binary, same elan checks), and the v4.36.0-slean.1.1.0 prototype (spec 035 FR8) installed from a local copy, its Lean core written before the first run (lean --version 0.11 s after) | unit, integration |
| FR8 | `indexes_refuse_what_this_slean_cannot_read` (a base round-trips, a malformed one is refused); by hand on Dec 13: cdn build --over the v4.36.0-slean.1.1.0 candidate's Lean core (installed by slean-install) gives Mathlib v4.36.0 as a 304 MB delta naming that core's content id; cdn get --over the same core fills a fresh project requiring Mathlib (137,044 files, 70 s, 10.1 GB peak against 16–20 GB for a whole closure), and lake build builds only the project (292 jobs, 7.5 s); cdn get refuses a base of another content id | unit, integration |

## Decision log

### DEC-1 — Content addressing: objects by digest, hydrated modules by content id

perf-db and olean/db, Dec 13: an object is named by what it holds, not by where it was built or downloaded. It never changes once published, and a fetcher checks it against its name alone. The name is the whole file's digest: the value store's content id covers only the store, and two files with one store (an interface tier built by another format version, say) must not share a name. The hydrated modules are cached under the content id, which olean/db's value store records in its first section (#33b) and `values::stored_id` reads without decoding the rest, so the same modules hit the same cache whether they were built locally, copied or fetched. The channel carries the Lean githash because every hydrated file's header does, and Lean refuses parts of another build (olean/db).

### DEC-2 — Downloads through the system's curl

perf-db, Dec 13: the fetch (FR4), the publisher and the bootstrapper download with the `curl` every Linux and macOS machine has (`-fL`, resuming with `-C -`), as `xtask release` drives `gh`. slean then carries no TLS stack of its own, whose pure-Rust options are young and whose others bring C. A machine without curl is a machine the CDN cannot reach, which FR5 covers. The verified fetch is one small library that slean and the bootstrapper share.

### DEC-3 — The bootstrapper is not the multi-call binary

perf-daemon, Dec 13: slean's multi-call binary is 618 MB stripped and 139 MB compressed, so it can never fit FR7's 50 MB. The bootstrapper is a separate small binary (an estimated 5–10 MB) owned with the release tooling, which installs the multi-call toolchain. Its checks: a build that fails over 50 MB, and an install from a local copy of a release, run through elan. Built (`crates/slean-install`, Dec 13), it is 1.7 MB (1.3 MB stripped) on Linux, with Rust zstd decoding (no `zstd` needed) and the Lean core hydration of spec 035 FR8; `xtask release verify` unpacks with its code.

### DEC-4 — Lake is served as `lake exe cache get` serves it

perf-db, Dec 13, with olean/db and perf-daemon: the value store holds a module's compacted regions (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`), not Lake's build state. Each object therefore comes with a second asset, `<digest>.lake.tar.zst`, holding every other file Lake wrote for each module (in `lib/lean`: `.trace`, `.olean.hash`, `.ilean`, `.ilean.hash`; in `ir`: `.c`, `.c.hash`, `.setup.json`, which Lake also checks: without them it rebuilds the module) as Lake wrote them when the publisher built the project. The fetcher hydrates the store into each package's `.lake/build/lib/lean/`, using the store's module-to-package map, and unpacks the Lake files beside them. Lake then finds what `lake exe cache get` would leave, and checks the traces against the user's sources, so a checkout at another revision rebuilds what differs. Packages are named as Lake names them (`lake-manifest.json`'s `name` and its packages', else the lakefile's), so that a project published as a workspace (Mathlib in its own checkout) lands as a dependency (`.lake/packages/mathlib`) of the workspace that fetches it. Checked on Dec 13: a fresh copy of a one-module project, at another path, with its module hydrated from the store (byte-identical) and its Lake files unpacked, is replayed by `lake build` without a rebuild. Treating store-held modules as built in slean's native lake was considered: it would make lake's output differ from stock Lean's, which the oracle compares, and leave the server without `.ilean` files.

### DEC-5 — Objects are found by the commits a workspace pins

perf-db, Dec 13: lake knows a workspace's dependencies from `lake-manifest.json`, each package's name and the git commit (`rev`) it is checked out at, whatever tag or branch asked for it. An index entry therefore lists its object's packages at the commits they were built from (`packages`, which `cdn build` reads from the published workspace's manifest and checkout), and a workspace takes the object whose every package it pins at the same commit, the one holding the most packages if several do. Project names (`mathlib@v4.36.0`) are for display: a tag can move, a commit cannot.

### DEC-6 — The CDN is `vjeux/slean-cdn`, and fetching is opt-in

vjeux, Dec 13 (relayed by the coordinator): "You can publish cdn and new release". The CDN is the public repository `vjeux/slean-cdn`, a release per channel. It is not `vjeux/slean`, so no CDN release can become the release elan resolves `vjeux/slean:stable` to. Its first channel, `v4.36.0-f6.2`, holds Mathlib v4.36.0 as a delta over the Lean core of `v4.36.0-slean.1.1.0`: 274.9 MB, plus 62.3 MB of Lake files. Fetching stays opt-in (`SLEAN_CDN`, FR4) until vjeux says otherwise: a build that touches the network by default is his call.

## Open questions

- **OQ2 — Range requests.** The value store's refs blocks never cross a segment, so a fetcher could download and decode one segment at a time with HTTP range requests, for a project that needs part of a closure.
