# slean Release Process

How a `slean` release (`v<lean-version>-slean.<major>.<minor>.<patch>`) is cut, checked and published, for all supported Lean versions and platforms (see `specs/035-release-and-distribution/spec.md` and `specs/036-multi-version-compat/spec.md`).

**Versions (spec 035 DEC-18):** releases are continuous. Each train takes the next minor version (`1.8.0`, then `1.9.0`, `1.10.0`) and ships whatever is green on `main` when it is cut. There are no point releases (`1.7.1`): a fix rides the next train, and `cargo xtask release cut` refuses a patch version other than 0.

**How long it takes:** under two hours from the cut to all Lean versions on GitHub, if every track of Stage 2 begins at the cut. 1.13.0, the first one made as this page says, took four hours and twenty minutes: its archives were made and checked on every platform after two hours, and then it waited for checks that had been started too late (Track E). 1.22.0, the first with six versions, took two hours and three quarters, with a second cut in between: three versions' commits had to be made again (Stage 1, step 1).

---

## Stage 0 — Keep `main` Always Releasable (Continuous)

A release MUST NEVER be the moment broken stdlib builds, broken Windows compiles, or untriaged test regressions are discovered. The following gates run continuously between releases:

- **One check of everything (`cargo xtask full-check --cycle`, spec 004 FR82):** every check there is, once, on one commit, with a release build: Lean's tests, Mathlib, the soundness corpus and the fuzzers, Lake against stock Lake, every crate's tests, the sources, the other systems, and what long items cost. Before a commit gets on `main`, one short list of them is right on it (`cargo xtask land`, FR79); most run there all the time, and some before a release alone (`--release`). A release is made from a commit that all of it was right on.
- **Version branches:** `main` is merged into every active `lean-4.*` branch as it moves (a clean 2-parent merge, then the full check on that branch, which is of its Lean), so that a release has no merges to make.
- **Permanent CDN rule:** NEVER delete or overwrite `pgo-data-*` releases/tags on `vjeux/slean-cdn`.

---

## Stage 1 — The Cut

1. **Each version's commit is fixed,** and nothing gets on it afterwards. A commit that changes costs its version everything that has been made of it. Record the **full 40-character SHA** of each: `git rev-parse`. So a commit gets on a version's branch only once its reader has said yes, and with its last message: one that's amended there is another commit, and all that was begun of it is for nothing.
2. **What has to hold at these commits:**
   - **Everything that would keep a commit off its branch is known hours before the cut:** in a checkout of each version's head, `cargo xtask land --words FILE --branch lean-<version> --ask` says all of it at once and pushes nothing (spec 004 FR79). (1.25.0's landings met one after the other at their last step, an hour in all.)
   - The full check (Track E). For a release, `cargo xtask full-check --release --cycle` also runs the checks that no landing and no round on `main` asks: memcheck and ThreadSanitizer among them, the kernel's rules broken one by one, and some public projects.
   - **What users built before is built again (spec 017 FR73):** the commit that is cut has `release X.Y.Z` as the last line of `engines/slean-base/rebuilds.txt` (`release cut` and `release publish --draft` refuse another). A release after any `Soundness-Fix:` or `Correctness-Fix:` has another number than the last one, and so reads another CDN channel, as it does after a bump of `cdn::REVISION`.
   - **The versions of Lean are those that slean's programs know (spec 031 FR145):** each commit has all of them, and no other, in `LEANS` (`engines/slean-base/src/releases.rs`). By it `lake update` takes a project on to slean's release for a newer Lean, with this release's number: one that isn't made would leave that project without a toolchain, and one that isn't in the list would lose it to official Lean. A new version of Lean gets into the list on every branch before the first release for it; `release ask` refuses a release for a Lean that isn't there.
   - **An upgrade needs no cleaning (spec 031 FR134):** on each version's branch, with its toolchain and the release before unpacked in `$OLDER`, `cargo xtask lake-upgrade --older "$OLDER" --lean-src <Lean's sources>` finds no difference between a project built by the release before and one built from nothing. What it does find is repaired, or the notes ask for it.
   - **The checks that hold a number or a list of their own are right on each version's branch before its commit is fixed,** not after: `oracle lcnf --slean`, `oracle registers`, `oracle options`, `oracle depths`, `oracle meta-fuzz`, `oracle ports`, `crate-tests` and `lake-precompile-check`. What `main` changed moves them on each Lean version by another amount; one after the other they take less than an hour on one machine. In 1.22.0 they ran after the cut, and up to twelve of a version's checks count from a commit above the release's (Track E), nearly all for this.
   - **Before the cut, the public projects that link programs, precompile or have targets of their own are built with `main`, beside the last release:** what only `main` fails stops the cut.
     ```sh
     SLEAN_ORACLE_MAX_RSS_GB=60 cargo xtask corpus run --manifest LIST.json --sources CLONES --mathlib MATHLIB --reference STOCK \
       --slean TOOLCHAIN --everything --out-of-the-box --keep-trees --jobs 30 --timeout 3600 --out OUT
     ```
     A list has some 24 projects; two lists at once are enough for a machine of 170 processors and 200 GiB, and with the oracle's own limit of 16 GiB some of these builds end. Stock Lean's side is run beside slean's. `OUT/report.json` has a `verdict` for each: one where stock Lean ends well and slean doesn't, or one that's `lean-differs`, stops the cut.
   - They are on GitHub: `main` and `lean-<version>` hold them before a draft can name them.

---

## Stage 2 — Side by Side, From the Cut On

Five tracks, all of them started at once. None waits for a whole other one, and no Lean version waits for another: whatever is ready goes to its next step.

### Track A — Update Non-`main` Lean Version Branches

For each supported release branch (`lean-4.35.0`, `lean-4.37.0`, `lean-4.34.1`, `lean-4.33.1`, and future `lean-4.38.*`). `lean-4.37.1` is the exception: it is `lean-4.37.0`'s head and one commit with 4.37.1's values, and `cargo xtask same-but-release <lean-4.37.0's head>` says that nothing else differs (`spec 036 FR15`):

1. Merge the exact `main` cut SHA into the branch (keeping `stdlib/` byte-for-byte identical to that branch's pinned upstream Lean release per `spec 036 FR7`, and zero version conditionals per `DEC-4`).
2. Verify `cargo check --workspace --all-targets`, `cargo xtask abi-verify`, `cargo xtask spec-check`, `cargo xtask slean --library-from-source`, and `cargo xtask oracle lean-tests` against that branch's stock Lean tag.
3. Push the branch and record its **full 40-character SHA**.

### Track B — Every Platform's Archive, From One Linux Machine for Each Lean Version (`spec 035 FR42`)

A large x86-64 Linux machine with the release image (Ubuntu 22.04, `FR28`) makes all five archives of a Lean version, at the release's commit. Everything but Apple Silicon's profile and the checks happens there; `$TAG` is `v<lean>-slean.<X.Y.Z>`.

0. **Only where a key is new: the C and C++ of slean's crates for macOS.** `cargo xtask release c-libraries` prints a branch's key (`lean-4.37.0` has its own, with another CaDiCaL); when `~/.cache/slean/release-deps/c-libraries-<key>` isn't there, a Mac of GitHub's makes it in a few minutes: `cargo xtask release elsewhere c-libraries --ref BRANCH --out DIR` (from the machine with `gh`'s login), and `DIR/c-libraries-<key>` goes to that place on each machine that builds.
1. **All platforms side by side,** a machine for each Lean version:
   ```bash
   cargo xtask release every-platform --tag "$TAG"
   ```
   It makes Linux's ordinary toolchain first, whose library every platform takes, then Linux's trained build, ARM's Linux (trained here, in an emulator), Windows, the Intel Mac, and for Apple Silicon what a Mac needs to train it: about 30 minutes on 174 processors, twice that and more on fewer than 96, where it makes them one after the other. Each archive lies in `target/out/<platform>`, the logs and the time of each step in `target/out/logs`. Nothing that ships names a directory of this machine (`release build` and `release verify` refuse it).
2. **Apple Silicon's training,** on a Mac of GitHub's, and its archive:
   ```bash
   cargo xtask release elsewhere train --tag "$TAG" --from target/out/darwin_aarch64   # (from the machine with `gh`'s login)
   cargo xtask release every-platform --tag "$TAG" --only darwin_aarch64               # (once the counts are in target/out/darwin_aarch64/counts)
   ```
3. **Linux's own checks** on that machine, with nothing beside them, while the Mac trains: `release verify`, and the release gate (Stage 3, step 1b). Some of Lean's tests go by time.
4. **Each archive is checked on a machine of its platform,** and what was checked is what's attached: with the four platforms' files in one directory, `cargo xtask release elsewhere verify --tag "$TAG" --from DIR` (from the machine with `gh`'s login), or with `--platforms windows,linux_aarch64` for the ones that are ready. The verdicts lie beside the archives then, as `release publish --attach` and `--attach-late` want them. Where one platform's archive is wrong, the others' verdicts are there all the same. `release verify --emulated` is a look beforehand: at Windows' archive in wine, at ARM Linux's where the kernel starts an emulator for its programs.

GitHub runs five Macs at a time: the C libraries first, then every version's training, then the checks. Apple Silicon's archive is checked on two of them, with macOS 15 and with macOS 26 (12 minutes each, side by side), and has a verdict where both were right.

**Before the cut, `cargo xtask release every-platform --tag "$TAG" --rehearse`** says for `main` and for each version's branch whether all of that works: it makes every archive (Apple Silicon's without a profile) and checks Windows' in wine. A name of macOS's that is missing in `xtask/data/macos_names.txt`, and a fault that Windows alone has, show there and nowhere else.

**If one archive can't be made here,** GitHub builds that one whole, in 1.5 to 3 hours: `release.yml`, strictly read-only (`permissions: contents: read`), which runs `release verify` on it and publishes nothing.
```bash
gh workflow run release.yml -R vjeux/slean --ref "$BRANCH" -f tag="$TAG" -f lean_version="$VER" -f commit="$SHA" -f platforms='["windows"]'
gh api "repos/vjeux/slean/actions/jobs/<job-id>/logs"      # a failed job's log while the run goes on
```
It wants the full 40-character SHA. The release can be public without that platform, and `release publish --attach-late` adds it.

### Track C — The Four Benchmarks, for the README and the Release Image

Every release is measured **before it's published** (`spec 035 FR40`). Start as soon as the Linux archives of `v4.35.0` and `v4.36.0` are built, beside their gate, and measure those archives: the report names each by its SHA-256. **A project that stock Lean builds and slean doesn't, or a module whose declarations aren't stock Lean's, holds the release** until it's repaired. On a quiet Linux x86_64 machine, whose load is recorded during the runs, with `SLEAN_CDN=0`, one run each: stock Lean of the same version, then slean. The four may run on machines of their own, side by side; each compares the two on one machine. A run that something disturbed is done again, and the report says which:

1. `vjeux/lean-bench` (`v4.36.0`, the whole suite, `--exclude cold-cache-restore`): the sum of all benchmarks, and the geometric mean
2. `AxiomMath/lean-openssl` at `a539d749c64c` (`v4.35.0`, `-j 40`, `226` modules)
3. `ImperialCollegeLondon/FLT` at `c507a322` (`v4.36.0`, `-j 16`, `261` modules)
4. `lsernau/grh-lean` at `72fead10` (`v4.35.0`, `-j 64`, `803` modules)

Write down for each: wall time, processor time, the peak `Pss_Anon` and `Pss` of the process tree, whether every module's output is stock Lean's, and what is slower than stock and by how much. Lead with these end-to-end totals, never with a phase or a single file.

### Track D — Mathlib's Packs for the CDN (`vjeux/slean-cdn`, `spec 035 FR18/FR22/FR23`)

**Without them everybody who upgrades compiles all of Mathlib.** A release with any `Soundness-Fix:` or `Correctness-Fix:` reads a channel of its own, so nearly every release needs its packs, one for each Lean version. As soon as a version's Linux archive is there:

1. Mathlib at the version's tag, as **stock Lean** compiled it: `lake exe cache get`, then stock Lean's `lake build`, which compiles the few modules that Mathlib's cache lacks. The same directory serves every release of that Lean version.
2. `cargo xtask cdn build --workspace <mathlib4> --toolchain <the archive, unpacked> --project mathlib@v<lean> --out DIR` (two minutes), with the release's own xtask. It refuses a module that slean compiled, and an object that names a path of the machine.
3. `cargo xtask cdn publish --mirror DIR ...`, and a new project that requires Mathlib, built with `SLEAN_CDN=file://DIR/<channel>`: nothing of Mathlib may be compiled.
4. The files go into a draft on the CDN's repository, which becomes public right before the release does (Stage 3, step 2).

### Track E — The Full Check, on the Release's Own Commits (`spec 004 FR82`, `spec 035 FR34`)

`cargo xtask full-check --release --cycle` on each version's release commit, on as many machines as there are, from the cut on: it takes longer than the archives do. **`release publish --finalize` asks for its records,** `target/full-check/<commit>*.json`, and refuses a version of which one check wasn't right or didn't run. So:

- **`corpus run --tier release` and `oracle hard-files` need three things beside the archive** (`spec 040 FR128, FR113, FR131`): a `clang` on the path, since a project of 4.34.1 links its program with an option that gcc lacks and slean has no compiler of its own on Linux; the projects' sources (`release/repositories` in the corpus's work directory, made by `cargo xtask corpus mirror` on a machine with a network); and the hard files with their `.olean` files (`release/hard-files`). On Dec 30, 2026 every machine that had the last two was gone. So keep them, and stock Lean's results (`reference/`), where the release's records are kept.
- What counts is the record. A check run by hand has none, and a landing's checks (`--landing`) are a quarter of them.
- The records of several machines lie side by side in that directory, under any names that begin with the commit.
- **What random numbers have found since the last release, on any commit of `main` or a version's branch, has to be right in this one:** with the same numbers, on the release's programs, and with the very case compared that was wrong. `cargo xtask reds --commit <release commit>` names each that has no answer yet, with the line that runs it; `--finalize` asks the same and publishes nothing before there's none. It needs a copy of the cycle's store, no older than two hours: its `state.json`, then its `records/`, in `target/full-check/cycle/`. What no run can answer gets a line in `xtask/data/answered-by-hand.txt` once somebody has looked at it.
- **A check that's wrong by what it holds itself,** a number, a list, an expected output, while slean's answer is right, is corrected in a commit right above the release's and runs again there. It counts for the release where Git finds no file changed that an archive is built with; `--finalize` names the check, that commit and the files. That commit has to be on a branch of the repository's, `lean-<version>-slean.<X.Y>` for example, and then goes to `main` as any other.

---

## Stage 3 — Publish (~15 min)

Publishing runs only from a maintainer machine via `cargo xtask release publish` (never from GitHub Actions, `spec 035 FR1/FR2`), and only from a gated commit (`spec 035 DEC-19`). `release publish --finalize` refuses a version unless, at its release commit:
- **every check of the full check was right (`FR34`):** Track E.
- **the release gate passed (`FR34`) on the Linux archive that the release holds:** the verdict names it by its SHA-256. The gate runs on a large machine of ours, for an archive built there (step 1b), or on GitHub, where the linux job of the `release.yml` run starts `release-gate.yml` (run name `gate <tag> at <commit>`) on its verified archive. The verdict must hold every check: stock Lean's `leanchecker` on the archive's core written as `.olean` files; `oracle soundness-corpus` against stock Lean; `errors-alone`; `own-files-check`; `training`; `older-operations` and `older-modules`, what got slower since slean's release before (downloaded, or from the directory that `SLEAN_RELEASE_BEFORE` names; the second wants 160 processors, the oracle's Mathlib and nothing beside it, so GitHub's gate lacks it: a machine of ours runs it, and `release gate --merge` joins the verdicts); and `oracle lean-tests --strict` in four parts, every item passing or declined for a standing or documented reason.
- **every soundness fix of main is there (`FR35`):** each commit with a `Soundness-Fix: <id>` trailer, plus the fixes listed in `xtask/src/release_gate.rs`'s `SEEDED`, which landed before the trailer. Cherry-picks keep the trailer. A fix that does not apply to a version is marked on its branch by a commit with `Soundness-Fix-Inapplicable: <id> <why>`; one that applies and is left for the next release by a commit with `Soundness-Fix-Later: <id> <words>`, and the notes have these words. `release cut` refuses the same way before any build starts.
- **the notes claim only what the commit fixes (`FR36`):** see step 0.
GitHub runs the release workflows and nothing else (`FR37`): `release cut` dispatches `release.yml` per version, its linux job dispatches the gate, and no workflow starts on a push or a pull request. The sweep and the whole runs are the behaviour evidence a release stands on.

0. **Write the release notes (mandatory, `spec 035 FR31`), one file per Lean version.** Every release says what changed since the previous one, in Markdown. Write each version's notes from its own commits, not from `main`'s: a version branch does not carry every commit of `main`, and a release claims only the fixes its commit holds (1.9.0 first shipped `main`'s notes on all five versions and had to correct four of them). Before publishing, check every fix the notes name against that release's commit: its commit subject, or a line it adds.
   ```bash
   git log --oneline "v4.36.0-slean.${PREV}..<release commit>"            # main's version
   git log --oneline "v4.34.1-slean.${PREV}..<its release commit>"         # each other version, from its branch
   ```
   Group the user-visible changes (speed, memory, fixes, new commands, compatibility) as bullets: these become the release's "What's new". An issue the notes name (`#N`) must be fixed at the release's commit (`spec 035 FR36`): a soundness fix it holds (`FR35`), or an issue one of its commits names. Otherwise its line must say the issue is "not fixed in this release"; `release publish` refuses anything else. `release publish --draft --notes FILE` puts them in the draft, `release publish --tag TAG --notes FILE` replaces them on a draft or a published release, and `--finalize` refuses to publish a draft without them.
1. **A draft for each version, with its files.** Each version is published by the xtask of its own branch: the checks that it asks for are those of its Lean version.
   ```bash
   cargo xtask release publish --tag "$TAG" --draft --commit "$SHA" --notes "notes-${VER}.md"
   cargo xtask release publish --tag "$TAG" --attach DIR/slean-${VER}-slean.${REL}-linux.tar.zst        # and slean-install-linux, and so on for each platform
   ```
1b. Gate the Linux archive (Track B, step 3), in a clean checkout of its commit, with stock Lean of its version in `$STOCK`, on a machine that does nothing else. The checks may run side by side but for the three that take times, `training`, `older-operations` and `older-modules`: these come last, one after the other, with nothing beside them:
   ```bash
   for check in stock-leanchecker soundness-corpus errors-alone own-files lean-tests training older-operations older-modules; do
     cargo xtask release gate "$ARCHIVE" --checks $check --stock "$STOCK" --out target/slean-gate/$check
   done
   cargo xtask release gate --merge target/slean-gate --tag "$TAG" --commit "$(git rev-parse HEAD)"
   ```
2. **The CDN's packs become public, then each version,** `main`'s Lean version last:
   ```bash
   gh release edit <channel> -R vjeux/slean-cdn --draft=false --latest=false
   cargo xtask cdn-consumer-check --lean "$VER" --lake <its toolchain>/bin/lake      # a new project over the real CDN
   cargo xtask release publish --tag "$TAG" --finalize --platforms linux,linux_aarch64,windows,darwin_aarch64,darwin --gate gate.json --dry-run      # then without it
   ```
   - Mark **only** `main`'s Lean version (`v4.36.0-slean.<X.Y.Z>`) as Latest (`spec 035 FR2`).
   - Tags are immutable: never overwrite or delete a published tag or archive.
   - The bootstrapper (`slean-install-<platform>`) and the combined `SHA256SUMS` lie beside each platform's `.tar.zst`.
   - A step that stopped halfway goes on where it was: `--attach` for each file that's missing, then `--finalize`. A file that was uploaded without its checksum in the notes is deleted from the draft first.
   - A version whose checks aren't through yet follows on its own; the others don't wait for it.
3. Install it as a user does, from the public pages, in a new home directory: every version with `elan`, and `slean-install` once without `--tag`. With each, build a small project that has a program and a proof by `native_decide`. GitHub answers some requests with 404 for the first two minutes.
   ```bash
   for VER in 4.33.1 4.34.1 4.35.0 4.36.0 4.37.0 4.37.1; do elan toolchain install "vjeux/slean:v${VER}-slean.${REL}"; done
   ```
4. **Publish the benchmarks (Track C).** `README.md` gets the four numbers and what is slower than stock, and names the new release in its install commands. `lean-bench`'s result files go to `vjeux/lean-bench` as `results/v4.36.0-slean.${REL}/`, as its `results/README.md` says.
5. **Make the release image** (`spec 035 FR40`) from `assets/release-card/card.html`, which holds the last one. Change the version, the times, the speedups and the length of each bar (`--ratio`: slean's seconds / stock's), and put the fastest row first. All four benchmarks are on it, also one that got slower. Nothing on it says what every release does anyway. Draw it in a checkout, with the font Red Hat Text installed (the logo is `assets/logo.svg`; a picture that lacks a file says so, and nothing else):
   ```bash
   chrome-headless-shell --window-size=800,450 --force-device-scale-factor=2 \
     --screenshot="slean-${REL}.png" "file://$PWD/assets/release-card/card.html"       # 1600x900
   chrome-headless-shell --window-size=800,450 --force-device-scale-factor=4 \
     --screenshot="slean-${REL}@2x.png" "file://$PWD/assets/release-card/card.html"    # 3200x1800
   ```
   Look at both pictures beside the last release's, then commit the changed card.

   Change the website with it: in `site/index.html`, between its two comments, the version, the four rows, and below them how they were measured and the numbers of builds and projects; and the picture for previews with `magick "slean-${REL}.png" -strip +dither -colors 64 PNG8:site/assets/card.png`. Look at the page in a narrow and in a wide window, commit it, and publish the contents of `site/` to the branch `gh-pages`, from which GitHub serves https://vjeux.github.io/slean/:
   ```bash
   git fetch origin gh-pages
   git push origin "$(git commit-tree HEAD:site -p FETCH_HEAD -m "slean ${REL}")":refs/heads/gh-pages
   ```
   That's one commit on top of `gh-pages`. Wait until every file is served as it lies in `site/`, which takes a minute or two, and ask each of the page's links once.
6. **A release is finished** when its pages are public with all five platforms and none says any more that something follows, installing it was tried from outside, the README has its numbers, the image is made, and the issues it fixes are answered. Until then it stays on the list of open work.
