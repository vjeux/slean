# slean Release Process

This document defines the repeatable end-to-end process for cutting, verifying, and publishing a `slean` release (`v<lean-version>-slean.<major>.<minor>.<patch>`) across all supported Lean versions and platforms (see `specs/035-release-and-distribution/spec.md` and `specs/036-multi-version-compat/spec.md`).

**Versions (spec 035 DEC-18):** releases are continuous. Each train takes the next minor version (`1.8.0`, then `1.9.0`, `1.10.0`) and ships whatever is green on `main` when it is cut. There are no point releases (`1.7.1`): a fix rides the next train, and `cargo xtask release cut` refuses a patch version other than 0.

**Target SLA:** under 2 hours wall time from deciding to cut a release to all 5 Lean versions live on GitHub Releases, with zero release-day surprises.

---

## Stage 0 — Keep `main` Always Releasable (Continuous)

A release MUST NEVER be the moment broken stdlib builds, broken Windows compiles, or untriaged test regressions are discovered. The following gates run continuously between releases:

- **One check of everything (`cargo xtask full-check`, spec 004 FR82):** every check there is, once, on one commit, with a release build: Lean's tests, Mathlib, the soundness corpus and the fuzzers, Lake against stock Lake, every crate's tests, the sources, the other systems, and what long items cost. It runs on `main` all the time; before a commit gets there, the checks are right that its files can have broken (`cargo xtask land`, FR79). A release is made from a commit that all of it was right on.
- **Version branches:** `main` is merged into every active `lean-4.*` branch as it moves (a clean 2-parent merge, then the full check on that branch, which is of its Lean), so that a release has no merges to make.
- **Permanent CDN rule:** NEVER delete or overwrite `pgo-data-*` releases/tags on `vjeux/slean-cdn`.

---

## Stage 1 — Pre-Cut Checklist & Soft Freeze (~15 min)

Before triggering any release workflow:

1. **Hold large non-blocker refactors** on `main` until the release SHA is cut (land only release blockers and correctness/safety fixes).
2. **What has to hold at the commit that is cut:**
   - `cargo xtask full-check --release` is right on the commit that is cut, on each version's branch: the full check, and the checks that only a release waits for (memcheck, ThreadSanitizer, every call of `Init`, `Std` and `Lean`).
   - **What users built before is built again (spec 017 FR73):** the commit that is cut has `release X.Y.Z` as the last line of `engines/slean-base/rebuilds.txt` (`release cut` refuses another). A release after any `Soundness-Fix:` or `Correctness-Fix:` has another number than the last one, and so reads another CDN channel, as it does after a bump of `cdn::REVISION`.
   - **An upgrade needs no cleaning (spec 031 FR134):** on each version's branch, with its toolchain and the release before unpacked in `$OLDER`, `cargo xtask lake-upgrade --older "$OLDER" --lean-src <Lean's sources>` finds no difference between a project built by the release before and one built from nothing. What it does find is repaired, or the notes ask for it.
   - **Fill that channel FIRST (critical):** otherwise everybody who upgrades compiles all of Mathlib. The objects hold what **stock Lean** compiled: in a checkout of each project at its tag, run `lake exe cache get` and then `lake build` with stock Lean, which compiles the few modules that Mathlib's cache lacks. `cargo xtask cdn build` with a toolchain of the cut commit packs them under the release's number (about 3 minutes for Mathlib) and refuses a module that slean compiled, and an object that names a path of the machine. Then `cargo xtask cdn publish --repo vjeux/slean-cdn`, `cargo xtask lake-cdn-check`, and check on a machine without any cache that a new Mathlib project's `lake build` compiles none of Mathlib.
   - Record the **full 40-character commit SHA** (`git rev-parse origin/main`). Never pass a short SHA to `release.yml` (`actions/checkout@v7` rejects short SHAs).

---

## Stage 2 — Parallel Build & Verification Fan-Out (~90 min Wall)

Run all four tracks **in parallel** — never wait for one Lean version or track to finish before starting the next.

### Track A — Update Non-`main` Lean Version Branches

For each supported release branch (`lean-4.35.0`, `lean-4.37.0`, `lean-4.34.1`, `lean-4.33.1`, and future `lean-4.38.*`):

1. Merge the exact `main` cut SHA into the branch (keeping `stdlib/` byte-for-byte identical to that branch's pinned upstream Lean release per `spec 036 FR7`, and zero version conditionals per `DEC-4`).
2. Verify `cargo check --workspace --all-targets`, `cargo xtask abi-verify`, `cargo xtask spec-check`, `cargo xtask slean --library-from-source`, and `cargo xtask oracle lean-tests` against that branch's stock Lean tag.
3. Push the branch and record its **full 40-character SHA**.

### Track B — Every Platform's Archive, From One Linux Machine for Each Lean Version (`spec 035 FR42`)

A large x86-64 Linux machine with the release image (Ubuntu 22.04, `FR28`) makes all five archives of a Lean version, at the release's commit. Everything but Apple Silicon's profile and the checks happens there; `$TAG` is `v<lean>-slean.<X.Y.Z>`.

0. **Once for a release, and only if the key is new: the C and C++ of slean's crates for macOS.** `cargo xtask release c-libraries` prints the key; when `~/.cache/slean/release-deps/c-libraries-<key>` isn't there, a Mac of GitHub's makes it: `cargo xtask release elsewhere c-libraries --ref main --out DIR` (from the machine with `gh`'s login), and `DIR/c-libraries-<key>` goes to that place on each machine that builds.
1. **Linux's ordinary toolchain,** whose library every platform takes, then its trained build and its archive:
   ```bash
   # nothing that ships names a directory of this machine (`release build --platform` and `release verify` refuse it)
   export RUSTFLAGS="-Zthreads=8 -Zallow-features= --remap-path-prefix=$HOME/.cargo=/cargo --remap-path-prefix=$PWD=/slean"
   export CFLAGS="-ffile-prefix-map=$HOME/.cargo=/cargo -ffile-prefix-map=$PWD=/slean"; export CXXFLAGS="$CFLAGS"
   cargo xtask slean --library-from-source --every-platform
   cp -a target/slean-toolchain target/slean-ordinary; FROM="--library-from target/slean-ordinary"
   cargo xtask slean --pgo $FROM && cargo xtask release build --tag "$TAG" --toolchain target/slean-pgo-toolchain
   ```
2. **Beside it, side by side, the other four:**
   ```bash
   for P in windows darwin; do                                             # no profile
     cargo xtask slean --platform $P --lto $FROM
     cargo xtask release build --platform $P --tag "$TAG" --profile release --toolchain target/slean-$P-toolchain --out target/out/$P
   done
   for P in linux_aarch64 darwin_aarch64; do cargo xtask slean --platform $P --pgo-generate $FROM; done
   P=linux_aarch64                                                         # trained here, in an emulator
   cargo xtask release train target/slean-pgo-gen-$P-toolchain --elab-tests target/lean4/tests/elab --out target/counts-$P \
     --jobs 150 --run-with "$PWD/target/qemu-aarch64 -L $PWD/target/kit/$P"
   cargo xtask release profile target/counts-$P --out target/$P.profdata
   P=darwin_aarch64                                                        # trained on a Mac of GitHub's
   cargo xtask release pack-training target/slean-pgo-gen-$P-toolchain --platform $P --elab-tests target/lean4/tests/elab --out target/out/$P
   cargo xtask release elsewhere train --tag "$TAG" --from target/out/$P   # (from the machine with `gh`'s login)
   cargo xtask release profile target/out/$P/counts --out target/$P.profdata
   for P in linux_aarch64 darwin_aarch64; do
     cargo xtask slean --platform $P --pgo-use target/$P.profdata $FROM
     cargo xtask release build --platform $P --tag "$TAG" --toolchain target/slean-pgo-$P-toolchain --out target/out/$P
   done
   ```
3. **Each archive is checked on a machine of its platform,** and what was checked is what's attached: with the four platforms' files in one directory, `cargo xtask release elsewhere verify --tag "$TAG" --from DIR` (from the machine with `gh`'s login; `--platforms` for some of them). The verdicts lie beside the archives then, as `release publish --attach` and `--attach-late` want them. `release verify --emulated` is a look beforehand, by an emulator or in wine.

GitHub runs five Macs at a time. So for a release of several Lean versions: the C libraries first, then every version's training, then the checks. Until a release has been made that way from end to end, `release.yml` below is the way back for an archive whose check is red, one platform of one version at a time: GitHub builds it whole then, in 1.5 to 3 hours, and ten such builds would hold up the trainings and the checks.

`release.yml` is strictly read-only (`permissions: contents: read`): it builds PGO (`linux`, `linux_aarch64`, `darwin_aarch64`) and thin-LTO (`darwin`, `windows`) archives, runs `cargo xtask release verify` on every platform, and uploads verified artifacts without publishing.

Trigger all branches simultaneously via `gh workflow run`:

```bash
REL="1.7.0"
for spec in \
  "main:4.36.0" \
  "lean-4.35.0:4.35.0" \
  "lean-4.37.0:4.37.0" \
  "lean-4.34.1:4.34.1" \
  "lean-4.33.1:4.33.1"; do
  BRANCH="${spec%%:*}"
  VER="${spec##*:}"
  SHA="$(git rev-parse "origin/$BRANCH")"
  gh workflow run release.yml -R vjeux/slean --ref "$BRANCH" \
    -f tag="v${VER}-slean.${REL}" \
    -f lean_version="$VER" \
    -f commit="$SHA" \
    -f platforms='["linux","linux_aarch64","darwin_aarch64","darwin","windows"]'
done
```

- **Inspecting a failed job while the run is still active:** `gh run view <run-id> --log-failed` waits until the entire matrix completes. Always fetch an individual failed job immediately with:
  ```bash
  gh api "repos/vjeux/slean/actions/jobs/<job-id>/logs"
  ```
- **Wave 1 vs Wave 2 (`spec 035 FR1/FR6`):** Wave 1 (`linux`, `linux_aarch64`, `darwin_aarch64`, `windows`) publishes as soon as all four are green; Intel macOS (`darwin`) may attach late via `cargo xtask release publish --attach-late` if its runner lags.

### Track C — The Four Benchmarks, for the README and the Release Image

Every release is measured **before it's published** (`spec 035 FR40`). Start as soon as the Linux archives of `v4.35.0` and `v4.36.0` are built, beside their gate, and measure those archives: the report names each by its SHA-256. **A project that stock Lean builds and slean doesn't, or a module whose declarations aren't stock Lean's, holds the release** until it's repaired. On a quiet Linux x86_64 machine, whose load is recorded during the runs, with `SLEAN_CDN=0`, one run each: stock Lean of the same version, then slean. The four may run on machines of their own, side by side; each compares the two on one machine. A run that something disturbed is done again, and the report says which:

1. `vjeux/lean-bench` (`v4.36.0`, the whole suite, `--exclude cold-cache-restore`): the sum of all benchmarks, and the geometric mean
2. `AxiomMath/lean-openssl` at `a539d749c64c` (`v4.35.0`, `-j 40`, `226` modules)
3. `ImperialCollegeLondon/FLT` at `c507a322` (`v4.36.0`, `-j 16`, `261` modules)
4. `lsernau/grh-lean` at `72fead10` (`v4.35.0`, `-j 64`, `803` modules)

Write down for each: wall time, processor time, the peak `Pss_Anon` and `Pss` of the process tree, whether every module's output is stock Lean's, and what is slower than stock and by how much. Lead with these end-to-end totals, never with a phase or a single file.

### Track D — CDN Packs (`vjeux/slean-cdn`)

If the number, the pack format or the core changed, build and publish each channel's packs in parallel, from modules that stock Lean compiled (Stage 1, "Fill that channel FIRST"; `spec 035 FR18/FR22/FR23`).

---

## Stage 3 — Download, Final Verify & Publish (~15 min)

Publishing runs only from a maintainer machine via `cargo xtask release publish` (never from GitHub Actions, `spec 035 FR1/FR2`), and only from a gated commit (`spec 035 DEC-19`). `release publish --finalize` refuses a version unless, at its release commit:
- **the release gate passed (`FR34`) on the Linux archive that the release holds:** the verdict names it by its SHA-256. The gate runs on a large machine of ours, for an archive built there (step 1b), or on GitHub, where the linux job of the `release.yml` run starts `release-gate.yml` (run name `gate <tag> at <commit>`) on its verified archive. The verdict must hold every check: `cargo test` of `slean-kernel`, `slean-kernel-lean`, `slean-meta-arena`, `slean-olean` and `slean-pack`; stock Lean's `leanchecker` on the archive's core written as `.olean` files; `oracle soundness-corpus` against stock Lean; `errors-alone`; `own-files-check`; and `oracle lean-tests --strict` in four parts, every item passing or declined for a standing or documented reason.
- **every soundness fix of main is there (`FR35`):** each commit with a `Soundness-Fix: <id>` trailer, plus the fixes listed in `xtask/src/release_gate.rs`'s `SEEDED`, which landed before the trailer. Cherry-picks keep the trailer. A fix that does not apply to a version is marked on its branch by a commit with `Soundness-Fix-Inapplicable: <id> <why>`; one that applies and is left for the next release by a commit with `Soundness-Fix-Later: <id> <words>`, and the notes have these words. `release cut` refuses the same way before any build starts.
- **the notes claim only what the commit fixes (`FR36`):** see step 0.
GitHub runs the release workflows and nothing else (`FR37`): `release cut` dispatches `release.yml` per version, its linux job dispatches the gate, and no workflow starts on a push or a pull request. The sweep and the whole runs are the behaviour evidence a release stands on.

0. **Write the release notes (mandatory, `spec 035 FR31`), one file per Lean version.** Every release says what changed since the previous one, in Markdown. Write each version's notes from its own commits, not from `main`'s: a version branch does not carry every commit of `main`, and a release claims only the fixes its commit holds (1.9.0 first shipped `main`'s notes on all five versions and had to correct four of them). Before publishing, check every fix the notes name against that release's commit: its commit subject, or a line it adds.
   ```bash
   git log --oneline "v4.36.0-slean.${PREV}..<release commit>"            # main's version
   git log --oneline "v4.34.1-slean.${PREV}..<its release commit>"         # each other version, from its branch
   ```
   Group the user-visible changes (speed, memory, fixes, new commands, compatibility) as bullets: these become the release's "What's new". An issue the notes name (`#N`) must be fixed at the release's commit (`spec 035 FR36`): a soundness fix it holds (`FR35`), or an issue one of its commits names. Otherwise its line must say the issue is "not fixed in this release"; `release publish` refuses anything else. `release ship --notes FILE` and `release publish --draft --notes FILE` put them in the draft, `release publish --tag TAG --notes FILE` replaces them on a draft or a published release, and `--finalize` refuses to publish a draft without them.
1. Download verified artifacts for each version's green `release.yml` run:
   ```bash
   gh run download <run-id> -R vjeux/slean -D "target/release-downloads/v${VER}-slean.${REL}"
   ```
1b. Gate a Linux archive that was built here (`release cut --local-platforms linux`), in a clean checkout of its commit, with stock Lean of its version in `$STOCK`. The checks may run side by side:
   ```bash
   cargo xtask release gate --tests --tag "$TAG" --out target/slean-gate/tests
   for check in stock-leanchecker soundness-corpus errors-alone own-files lean-tests; do
     cargo xtask release gate "$ARCHIVE" --checks $check --stock "$STOCK" --out target/slean-gate/$check
   done
   cargo xtask release gate --merge target/slean-gate --tag "$TAG" --commit "$(git rev-parse HEAD)"
   ```
2. Publish each version with its own notes: `cargo xtask release ship --version ${REL} --leans ${VER} --notes notes-${VER}.md` (or `release publish --draft --notes notes-${VER}.md`, `--attach`, `--finalize`). A Linux archive built and gated here takes `--local DIR --gates target/slean-gate` too, and `--hold` attaches everything but leaves the draft for a last look:
   - Mark **only** `main`'s Lean version (`v4.36.0-slean.<X.Y.Z>`) as Latest (`spec 035 FR2`).
   - Tags are immutable: never overwrite or delete a published tag or archive.
   - Attach the bootstrapper (`slean-install-<platform>`) and combined `SHA256SUMS` alongside each platform's `.tar.zst`.
   - A `ship` that stopped halfway has published nothing, and it can't be started again, since its draft is there: go on with `release publish --attach` for each file that's missing, then `--finalize`. A file that was uploaded without its checksum in the notes is deleted from the draft first.
3. Install it as a user does, from the public pages, in a new home directory: every version with `elan`, and `slean-install` once without `--tag`. With each, build a small project that has a program and a proof by `native_decide`. GitHub answers some requests with 404 for the first two minutes.
   ```bash
   for VER in 4.33.1 4.34.1 4.35.0 4.36.0 4.37.0; do elan toolchain install "vjeux/slean:v${VER}-slean.${REL}"; done
   ```
4. **Publish the benchmarks (Track C).** `README.md` gets the four numbers and what is slower than stock, and names the new release in its install commands. `lean-bench`'s result files go to `vjeux/lean-bench` as `results/v4.36.0-slean.${REL}/`, as its `results/README.md` says. Lift the soft refactor freeze on `main`.
5. **Make the release image** (`spec 035 FR40`) from `assets/release-card/card.html`, which holds the last one. Change the version, the times, the speedups and the length of each bar (`--ratio`: slean's seconds / stock's), put the fastest row first, and make sure that the line at the bottom is true of this release. All four benchmarks are on it, also one that got slower. With the font Red Hat Text installed:
   ```bash
   chrome-headless-shell --window-size=800,450 --force-device-scale-factor=2 \
     --screenshot="slean-${REL}.png" "file://$PWD/assets/release-card/card.html"       # 1600x900
   chrome-headless-shell --window-size=800,450 --force-device-scale-factor=4 \
     --screenshot="slean-${REL}@2x.png" "file://$PWD/assets/release-card/card.html"    # 3200x1800
   ```
   Look at both pictures, then commit the changed card.
6. **A release is finished** when its pages are public with all five platforms and none says any more that something follows, installing it was tried from outside, the README has its numbers, the image is made, and the issues it fixes are answered. Until then it stays on the list of open work.
