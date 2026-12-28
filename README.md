<p align="left">
  <img src="assets/logo.svg" alt="slean logo" width="120" />
</p>

# slean

**A faster, drop-in [Lean 4](https://github.com/leanprover/lean4) toolchain across every version — it just works.**

> **$100 Soundness Bug Bounty ($2,000 pool):** Find a standalone Lean file where the latest `slean` release lets you prove `False` (or hides a cheat axiom) when official Lean 4 rejects it — get **$100** per distinct root cause (up to 20 bugs). See **[BOUNTY.md](BOUNTY.md)** for the rules.

A pure-Rust drop-in replacement for `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, `leanir`, and `repl` across Lean `v4.33.1`, `v4.34.1`, `v4.35.0`, `v4.36.0`, `v4.37.0`, and `v4.37.1`.

Every compiler subsystem — parser, environment, elaborator, type-class search, `simp`, `grind`, `bv_decide`, LCNF/IR compiler, bytecode interpreter, Cranelift JIT/AOT, Lake, language server, REPL, and kernel — is implemented in Rust inside a single multi-call binary, built with zero stock-Lean bootstrap.

## Projects people talk about

We build the Lean projects that people mention online, whole, with stock Lean and with slean. **slean 1.24.0 is faster in all `59` builds, in the middle `2.15×`.** All of them together take `2h 42m` with slean and `6h 44m` with stock Lean.

<p align="center">
  <img src="assets/projects.png" alt="slean 1.24.0 and Lean 4 on 59 builds of 42 projects: slean is faster in all of them; all together 162 minutes with slean, 404 with Lean" width="800" />
</p>

<details>
<summary>The 59 builds, with links</summary>

slean's time first, then stock Lean's. Each project builds whole, without an error, on both sides. One run each on Linux `x86_64`, from nothing, with the dependencies ready, both sides with the same number of threads on the same kind of machine; the Lean version is the one that the project asks for, or the nearest that slean has.

- [`cajal-technologies/talos`](https://github.com/cajal-technologies/talos) `verifier` (`v4.36.0`, `25` modules): `40s` vs `7m 50s`, `11.81×`
- [`openai/PrimeGaps186`](https://github.com/openai/PrimeGaps186) (`v4.34.1`, asks for `v4.34.0-rc2`, `1` module): `2m 42s` vs `11m 43s`, `4.34×`
- [`higher-category-formalization/higher-topos-theory`](https://github.com/higher-category-formalization/higher-topos-theory) (`v4.36.0`, `8,901` modules): `13m 33s` vs `53m 26s`, `3.94×`
- [`RBarish-UTokyo/Durer-Counterexample-Lean4`](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4) (`v4.35.0`, asks for `v4.35.0-rc2`, `175` modules): `2m 06s` vs `7m 22s`, `3.51×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `eth` (`v4.33.1`, `1,050` modules): `1m 18s` vs `4m 35s`, `3.50×`
- [`Enrique-ZA/pure-integer-neural-networks`](https://github.com/Enrique-ZA/pure-integer-neural-networks) `LeanQLAT` (`v4.36.0`, `11` modules): `3.1s` vs `10s`, `3.35×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `zeta23` (`v4.33.1`, asks for `v4.33.0-rc2`, `316` modules): `1m 44s` vs `5m 44s`, `3.29×`
- [`higher-category-formalization/rzk-lean-core`](https://github.com/higher-category-formalization/rzk-lean-core) (`v4.35.0`, `198` modules): `31s` vs `1m 41s`, `3.22×`
- [`jcguu95/verified-sectorlisp`](https://github.com/jcguu95/verified-sectorlisp) (`v4.35.0`, asks for `v4.35.0-rc3`, `867` modules): `55s` vs `2m 49s`, `3.07×`
- [`teng10/lean-haar`](https://github.com/teng10/lean-haar) (`v4.35.0`, `85` modules): `1m 29s` vs `4m 23s`, `2.96×`
- [`higher-category-formalization/lean-formalizations`](https://github.com/higher-category-formalization/lean-formalizations) (`v4.35.0`, `1,298` modules): `4m 20s` vs `12m 48s`, `2.95×`
- [`calr3/ternary-goldbach`](https://github.com/calr3/ternary-goldbach) (`v4.35.0`, `4,405` modules): `27m 40s` vs `80m 17s`, `2.90×`
- [`adbrw/HS_proof`](https://github.com/adbrw/HS_proof) (`v4.35.0`, asks for `v4.35.0-rc3`, `379` modules): `1m 02s` vs `2m 59s`, `2.89×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `vp-vnp` (`v4.33.1`, `323` modules): `1m 43s` vs `4m 55s`, `2.88×`
- [`airoman/riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) `lean_mathlib4_project` (`v4.36.0`, `44` modules): `2m 29s` vs `7m 04s`, `2.84×`
- [`ityonemo/grh-lean`](https://github.com/ityonemo/grh-lean) `grh` (`v4.35.0`, `803` modules): `5m 48s` vs `15m 47s`, `2.72×`
- [`openai/math`](https://github.com/openai/math) `lean` (`v4.34.1`, `2,943` modules: the part `OAI.NumberTheory.DirichletL.Nonvanishing` with all that it needs): `14m 44s` vs `39m 25s`, `2.68×`
- [`teng10/brickwork2design`](https://github.com/teng10/brickwork2design) (`v4.35.0`, `92` modules): `1m 13s` vs `3m 14s`, `2.66×`
- [`eloquentsh/provenstream`](https://github.com/eloquentsh/provenstream) `examples/email-triage-and-reply` (`v4.35.0`, `23` modules): `14s` vs `38s`, `2.66×`
- [`openai/LongGapsBetweenPrimes`](https://github.com/openai/LongGapsBetweenPrimes) (`v4.33.1`, asks for `v4.33.0`, `1` module): `14s` vs `36s`, `2.65×`
- [`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT) (`v4.36.0`, `261` modules, at `c507a322`): `1m 09s` vs `2m 56s`, `2.55×`
- [`anthropics/rattle`](https://github.com/anthropics/rattle) `x86-model` (`v4.33.1`, `591` modules): `44s` vs `1m 53s`, `2.55×`
- [`benedict-armstrong/qedmarket-subproblems`](https://github.com/benedict-armstrong/qedmarket-subproblems) (`v4.34.1`, asks for `v4.34.0-rc2`, `4` modules): `9.1s` vs `23s`, `2.52×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `isp-hilbert-spaces` (`v4.34.1`, `14` modules): `26s` vs `1m 03s`, `2.44×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `3sum-apsp` (`v4.33.1`, `433` modules): `35s` vs `1m 24s`, `2.42×`
- [`jcguu95/verified-sectorlisp`](https://github.com/jcguu95/verified-sectorlisp) `sLispCompiler` (`v4.35.0`, asks for `v4.35.0-rc3`, `28` modules): `14s` vs `34s`, `2.35×`
- [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler) (`v4.34.1`, asks for `v4.34.0-rc2`, `2,659` modules): `4m 41s` vs `10m 47s`, `2.31×`
- [`ityonemo/grh-lean`](https://github.com/ityonemo/grh-lean) `grh-compact` (`v4.35.0`, `799` modules): `6m 06s` vs `14m 01s`, `2.30×`
- [`lifthrasiir/mathri`](https://github.com/lifthrasiir/mathri) (`v4.36.0`, `5,650` modules): `6m 58s` vs `15m 05s`, `2.17×`
- [`jcguu95/verified-sectorlisp`](https://github.com/jcguu95/verified-sectorlisp) `sLispInterpreter` (`v4.35.0`, asks for `v4.35.0-rc3`, `7` modules): `2.7s` vs `5.7s`, `2.15×`
- [`tamnd/math3-lean`](https://github.com/tamnd/math3-lean) (`v4.36.0`, `747` modules): `1m 39s` vs `3m 28s`, `2.09×`
- [`servil-software-factory/BLAKE3`](https://github.com/servil-software-factory/BLAKE3) `tools/verify/lean` (`v4.34.1`, `5` modules): `6.8s` vs `14s`, `2.08×`
- [`eloquentsh/provenstream`](https://github.com/eloquentsh/provenstream) `examples/action` (`v4.35.0`, `23` modules): `8.1s` vs `17s`, `2.08×`
- [`Corvidae-Coding-Projects/leanpds`](https://github.com/Corvidae-Coding-Projects/leanpds) (`v4.37.1`, `34` modules): `16s` vs `32s`, `2.02×`
- [`sauceeeeage/linearTransformer_turingCompleteness`](https://github.com/sauceeeeage/linearTransformer_turingCompleteness) (`v4.33.1`, asks for `v4.33.0`, `26` modules): `41s` vs `1m 24s`, `2.01×`
- [`digama0/lean4lean`](https://github.com/digama0/lean4lean) (`v4.36.0`, `126` modules): `47s` vs `1m 33s`, `1.99×`
- [`cleverlang/cleverlang`](https://github.com/cleverlang/cleverlang) (`v4.34.1`, asks for `v4.34.0`, `278` modules): `1m 35s` vs `3m 05s`, `1.96×`
- [`servil-software-factory/BLAKE3`](https://github.com/servil-software-factory/BLAKE3) `c2sp/BLAKE3` (`v4.34.1`, `2` modules): `2.9s` vs `5.4s`, `1.89×`
- [`cajal-technologies/talos`](https://github.com/cajal-technologies/talos) `interpreter` (`v4.36.0`, `82` modules): `4m 13s` vs `7m 58s`, `1.89×`
- [`Verilean/sparkle`](https://github.com/Verilean/sparkle) (`v4.36.0`, `55` modules): `29s` vs `55s`, `1.88×`
- [`eloquentsh/provenstream`](https://github.com/eloquentsh/provenstream) `examples/email` (`v4.35.0`, `23` modules): `6.7s` vs `13s`, `1.87×`
- [`heartpunk/formalized-papers`](https://github.com/heartpunk/formalized-papers) (`v4.36.0`, `314` modules): `5.5s` vs `10s`, `1.86×`
- [`cajal-technologies/talos`](https://github.com/cajal-technologies/talos) `codelib` (`v4.36.0`, `394` modules): `5m 29s` vs `10m 04s`, `1.83×`
- [`leanprover-community/NNG4`](https://github.com/leanprover-community/NNG4) (`v4.37.0`, `170` modules): `28s` vs `51s`, `1.82×`
- [`keithadler/lean-dbspmini`](https://github.com/keithadler/lean-dbspmini) (`v4.37.1`, `22` modules): `4.8s` vs `8.6s`, `1.80×`
- [`eloquentsh/provenstream`](https://github.com/eloquentsh/provenstream) (`v4.35.0`, `22` modules): `6.5s` vs `11s`, `1.76×`
- [`safx/lean-counter-example`](https://github.com/safx/lean-counter-example) (`v4.36.0`, `1` module): `2.3s` vs `4.0s`, `1.72×`
- [`leanprover/comparator`](https://github.com/leanprover/comparator) (`v4.35.0`, `6` modules): `2.7s` vs `4.7s`, `1.72×`
- [`Enrique-ZA/pure-integer-neural-networks`](https://github.com/Enrique-ZA/pure-integer-neural-networks) `LeanFiber` (`v4.36.0`, `14` modules): `3.3s` vs `5.4s`, `1.65×`
- [`jaalonso/Calculemus2`](https://github.com/jaalonso/Calculemus2) (`v4.35.0`, `329` modules): `10s` vs `16s`, `1.60×`
- [`brettkoonce/lean4-mlir`](https://github.com/brettkoonce/lean4-mlir) (`v4.37.1`, `56` modules): `1m 19s` vs `2m 04s`, `1.58×`
- [`AItoBit/physics-degree-in-lean4`](https://github.com/AItoBit/physics-degree-in-lean4) (`v4.37.1`, `248` modules): `1.6s` vs `2.5s`, `1.58×`
- [`Enrique-ZA/pure-integer-neural-networks`](https://github.com/Enrique-ZA/pure-integer-neural-networks) `LeanQCA` (`v4.36.0`, `12` modules): `3.5s` vs `5.4s`, `1.56×`
- [`leanprover/doppio`](https://github.com/leanprover/doppio) (`v4.37.0`, `10,844` modules): `24m 10s` vs `35m 53s`, `1.49×`
- [`Enrique-ZA/pure-integer-neural-networks`](https://github.com/Enrique-ZA/pure-integer-neural-networks) `Lean` (`v4.36.0`, `8` modules): `4.0s` vs `5.9s`, `1.47×`
- [`anthropics/formal-math`](https://github.com/anthropics/formal-math) `lattices` (`v4.34.1`, `4,327` modules): `5m 55s` vs `8m 31s`, `1.44×`
- [`leanprover/con-leche`](https://github.com/leanprover/con-leche) (`v4.37.0`, `611` modules): `1m 06s` vs `1m 34s`, `1.43×`
- [`msakai/topology-via-logic-lean`](https://github.com/msakai/topology-via-logic-lean) (`v4.37.1`, `62` modules): `29s` vs `38s`, `1.31×`
- [`pyca/verified-garbage`](https://github.com/pyca/verified-garbage) `lean` (`v4.37.0`, `18,318` modules): `6m 17s` vs `8m 02s`, `1.28×`

Most of `talos`' `verifier` is one file, `Verifier.Emit`: stock Lean makes its object file in `454s`, slean in `29s`. `doppio` and `verified-garbage` print times of their own, which are other ones in each build.

</details>

## Install

Pre-built toolchains for Linux (`x86_64`, `aarch64`), macOS (`darwin_aarch64`, `darwin`), and Windows (`x86_64`) are published on [GitHub Releases](https://github.com/vjeux/slean/releases). Every release tag names its exact Lean version (`v<lean>-slean.<major>.<minor>.<patch>`).

### With `elan` (recommended)

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.25.0
```

### Standalone bootstrapper (without `elan`)

Download `slean-install-<platform>` (~1.2 MB) from the [v4.36.0-slean.1.25.0 release](https://github.com/vjeux/slean/releases/tag/v4.36.0-slean.1.25.0) and run:

```bash
./slean-install-linux --tag v4.36.0-slean.1.25.0
```

It verifies the release archive against `SHA256SUMS` and installs the toolchain into your `elan` toolchain directory.

### Container images and shared toolchains

Run `lean --stdin < /dev/null` once after `elan toolchain install`: slean expands its library on the first run, and each user who can't write to the toolchain would do that again, for `2.2s` and `907 MB` in their own cache.

### Supported platforms

| Platform | elan target | Release build |
|---|---|---|
| Linux x86_64 | `linux` | PGO |
| Linux ARM64 | `linux_aarch64` | PGO |
| macOS Apple Silicon | `darwin_aarch64` | PGO |
| macOS Intel | `darwin` | LTO |
| Windows x86_64 | `windows` | LTO |

## Use on an existing Lean `v4.36.0` project

`slean` ships drop-in `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, and `leanir` binaries.

- **Run one command without touching your project:**
  ```bash
  elan run vjeux/slean:v4.36.0-slean.1.25.0 lake build
  ```
- **Set a local directory override (does not edit `lean-toolchain`):**
  ```bash
  elan override set vjeux/slean:v4.36.0-slean.1.25.0
  lake build
  ```
- **Or pin directly in `lean-toolchain`:**
  ```text
  vjeux/slean:v4.36.0-slean.1.25.0
  ```
- **Verify `slean` is active:**
  ```bash
  lean --slean-version
  ```

- **For a tool or script that lists or opens `.olean` files,** which slean doesn't leave by default (each module is one `.slean` file):
  ```bash
  lake build --olean
  ```
  This leaves the files that stock Lake leaves, for your package and its dependencies. Ask for them at each build, or set `SLEAN_PACK: 0` in the `env` of the CI job.

[DIFFERENCES.md](DIFFERENCES.md) lists every intentional difference from stock Lean 4.

## Built-in features

- **Built-in REPL (`lake env lean repl`):** 100% JSON-compatible with the [community Lean `repl`](https://github.com/leanprover-community/repl), plus proof-state snapshots, commands and tactics checked side by side when a request lists them, multi-client `--serve`, and pointer-free `.slean` pickles.
- **Compact `.slean` CDN (on by default; `SLEAN_CDN=0` turns it off):** downloads compact, pointer-free `.slean` package packs of Mathlib from [vjeux/slean-cdn](https://github.com/vjeux/slean-cdn) instead of `lake exe cache get`.
- **Module files are data:** nothing in one is run as machine code; the structure of `.olean` files is checked (pointer bounds, alignment, tags, big numbers), and `.slean` packs hold no pointers. A pure-Lean `precompileModules` library runs in the process that elaborates the file which needs it, interpreted at first and compiled just in time (Cranelift) once it's used often. slean builds and loads a shared library only where C code is involved, or where the lakefile has `lean` load one.

## Benchmarks

**slean 1.25.0** against stock Lean on Linux `x86_64` with `SLEAN_CDN=0`, each release from its archive, medians of one to three runs by turns on one machine (AMD EPYC 9D64, `174` to `176` CPUs, files on btrfs). The machines were shared with other work, which kept `1` to `15` CPUs busy, so go by the ratios.

- **[`AxiomMath/lean-openssl`](https://github.com/AxiomMath/lean-openssl)** (`v4.35.0`, `226` modules, `-j 40`, one run each): **`1m 15s` vs `5m 54s` (`4.74×` faster)**. The build's processes together take `16.0 GiB` of memory at most, stock Lean's `35.7 GiB`. slean 1.24.0 beside it: `1m 16s`, `18.2 GiB`.
- **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** (`v4.35.0`, `803` modules, `-j 64`, medians of 3, stock Lean once): **`5m 55s` vs `15m 18s` (`2.59×` faster)**, `28.0 GiB` vs `25.1 GiB`. slean 1.24.0: `5m 39s`, `32.3 GiB`.
- **[`vjeux/lean-bench`](https://github.com/vjeux/lean-bench)** (`v4.36.0`, `67` benchmarks, medians of three rounds with the order turned): **`4m 13s` vs `10m 01s` (`2.37×` faster sum / `1.88×` geomean)**, `2.03×` less CPU. slean 1.24.0: `4m 17s`. [Every benchmark](https://github.com/vjeux/lean-bench/tree/main/results/v4.36.0-slean.1.25.0).
- **[`ImperialCollegeLondon/FLT`](https://github.com/ImperialCollegeLondon/FLT)** (`v4.36.0`, `261` modules, `-j 16`, medians of 2 to 3): **`1m 16s` vs `2m 56s` (`2.31×` faster)**, `10.5 GiB` vs `7.0 GiB`. slean 1.24.0: `1m 19s`, `11.2 GiB`.
- **All of [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) from nothing** (`v4.36.0`, `9,117` modules with its packages, all `174` CPUs, medians of three): **`4m 52s` vs `8m 25s` (`1.73×` faster)**, `1.78×` less CPU, `25.4 GiB` vs `13.7 GiB`. slean 1.24.0: `5m 25s`, `37.7 GiB`.
- **A CI job from nothing,** with `v4.36.0`: download at `100 MB/s` (calculated: `279 MB` vs `594 MB`), unpack, and the first `lake build` of `40` small modules. With `LEAN_NUM_THREADS=2` `10.0s` vs `15.3s`, with `4` `8.0s` vs `13.0s`, with all threads `6.8s` vs `11.6s`. Of it `2.4` to `3.3s` are slean expanding its library, once. A job that takes its toolchain from a cache saved after the first start doesn't pay for that.
- **Projects that compile a program** (measured with slean 1.18.0): [`emberian/graphplay`](https://github.com/emberian/graphplay) `47.5s` vs `1m 42s` (`2.14×` faster), [`evengrey/canadian-tax-lean`](https://github.com/evengrey/canadian-tax-lean) `15.7s` vs `32.9s` (`2.10×`), [`knowsys/CertifyingDatalog`](https://github.com/knowsys/CertifyingDatalog) `14.3s` vs `23.9s` (`1.67×`).
- **Projects about law:** [`slj1618/lean_law`](https://github.com/slj1618/lean_law) (`v4.35.0`) `7.3s` vs `27.6s` (`3.8×` faster; slean 1.24.0 `7.3s`); [`gdavidss/direito-em-lean`](https://github.com/gdavidss/direito-em-lean) (`v4.36.0`) `1.92s` vs `6.7s` (`3.5×` faster; slean 1.24.0 `2.0s`); [`dtsbourg/fr-law-formal`](https://github.com/dtsbourg/fr-law-formal) (`v4.36.0`) `55.6s` vs `2m 47s` (`3.0×` faster; slean 1.24.0 `55.5s`). Medians of three.
- **Single files, and many small ones** (`v4.36.0`, medians of five, the last of three, by turns):
  - `omega` on [`core/Omega.lean`](https://github.com/vjeux/lean-bench/blob/1b6cab2/core/Omega.lean): `2.6s` vs `16.2s` (`6.2×` faster; slean 1.24.0 `2.6s`).
  - `grind` on the file of [#50](https://github.com/vjeux/slean/issues/50): `1.79s` vs `3.7s` (`2.0×` faster; slean 1.24.0 `1.83s`), with `562 MB` vs `593 MB`; with one thread `1.90s` vs `3.7s` (`1.9×` faster; slean 1.24.0 `2.0s`).
  - The `24` proofs by `decide` of [#37](https://github.com/vjeux/slean/issues/37)'s larger file: `0.78s` vs `7.4s` (`9.5×` faster; slean 1.24.0 `0.76s`); by `decide +kernel` `1.72s` vs `6.4s` (`3.7×` faster; slean 1.24.0 `1.76s`).
  - `20,000` theorems made by one command: `0.88s` vs `7.4s` (`8.4×` faster; slean 1.24.0 `0.82s`).
  - `300` small modules that import nothing of each other, by `lake build`: `2.6s` vs `3.1s` (`1.2×` faster; slean 1.24.0 `2.7s`); beside other work that keeps every CPU busy `9.1s` vs `7.8s` (`1.2×` as long; slean 1.24.0 `9.6s`).
  - An empty file: `0.13s` vs `0.15s`, with `0.34s` of CPU time vs `0.15s`. `import Lean`: `0.29s` vs `0.60s`, `1.4s` of CPU time vs `0.6s`.
- **`import Mathlib`** from stock Lean's `.olean` files (medians of nine, by turns). Lean `4.37` reads them faster than `4.36` did, so it depends on the version:

  | | stock Lean | slean 1.25.0 | slean 1.24.0 |
  |---|--:|--:|--:|
  | `v4.36.0`, later runs | `2.57s` | `1.97s` | `1.97s` |
  | `v4.36.0`, the very first, when slean checks each file | `2.57s` | `2.69s` | `2.69s` |
  | `v4.36.0`, with one thread | `2.56s` | `2.66s` | `2.73s` |
  | `v4.37.0`, later runs | `1.84s` | `2.16s` | `2.18s` |
  | `v4.37.0`, the very first, when slean checks each file | `1.83s` | `3.42s` | `3.50s` |
  | `v4.37.0`, with one thread | `1.84s` | `2.85s` | `2.91s` |

  With `3.7s` of CPU time vs `2.5s` on `v4.36.0` and `3.9s` vs `1.8s` on `v4.37.0`, the first time `11s`. From slean's own package (measured with slean 1.21.0): `1.35s` vs `2.3s`, with `4.8s` of CPU time. **Memory of its own** (measured with slean 1.23.0) where the files lie on ext4, XFS or btrfs: `1.4 GiB` from `.olean` files and `2.9 GiB` from slean's package vs `0.4 GiB`; on overlayfs, as in many containers, `2.1 GiB` and `6.9 GiB`.
- **Against slean 1.24.0,** each beside it on the same machine: Mathlib from nothing `5m 25s` to `4m 52s` with `17%` less CPU and `25.4 GiB` of memory where it was `37.7 GiB`, FLT `1m 19s` to `1m 16s`, [`nomystria-polskie-prawo-lean`](https://github.com/michalasobczak/nomystria-polskie-prawo-lean) with its `2,283` small modules `45.2s` to `42.3s` (stock Lean `45.0s`, with `2.1×` the CPU time), OpenSSL `1m 16s` to `1m 15s`, [the benchmark suite](https://github.com/vjeux/lean-bench/blob/main/results/v4.36.0-slean.1.25.0/README.md#against-1240) `256.5s` to `253.0s`.
- **Slower than slean 1.24.0:** grh-lean, by `5%`: `5m 55s` where it took `5m 39s` (`3` runs each by turns), with the same CPU time and `28.0 GiB` of memory where it was `32.3 GiB`. The small modules that run one after the other at the end of that build each take about half a second longer; we're looking for the reason. **Two of the suite's `67` are slower,** in 8 rounds with the order turned: `import-lean-first` by `5%`, `kernel-reduce` by `3%`. All are still faster than stock Lean. `import Lean` with eight threads or more takes `0.03s` longer, since its table of constants is made on one thread now; that's being repaired.
- **Slower than stock Lean:** `6` of lean-bench's `67`, by up to `16%` in the medians of three, and:
  - `import Mathlib` from stock Lean's `.olean` files on `v4.37.0`: see above. In an empty home, as lean-bench has it for each run, also on `v4.36.0`: `3.4s` vs `3.0s`, and `100` short proofs behind it `3.7s` vs `3.4s`.
  - Compiled programs: `cb-rbmap-checkpoint` takes `8%` longer, `cb-const-fold` `4%` and `cb-treemap` `4%` (medians of ten to forty runs by turns).
- **Slower than slean 1.12.0** (measured with 1.16.0, not again since): eight that we know of took `2%` to `14%` longer, among them those for `simp`, `grind`, structures and recursive functions.
- **How to run them:** the exact commits and commands are in [the report on 1.7.0](https://gist.github.com/vjeux/0243701854a690a087515732e89ea5a2).
- **Full toolchain benchmark suite:** runner, benchmark definitions, and comparison tooling live in [vjeux/lean-bench](https://github.com/vjeux/lean-bench).
- **Independent kernel verification:** live results for `slean` on the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Building from source

Requirements: Rust (stable; `rust-toolchain.toml` selects it), clang, and git (no stock Lean toolchain required).

```bash
git clone https://github.com/vjeux/slean && cd slean
cargo xtask slean --lto  # builds the multi-call binary and stdlib in target/slean-toolchain
elan toolchain link slean target/slean-toolchain
```

Without `--lto` the build is faster (no cross-crate LTO); `--pgo` builds the profile-guided toolchain the Linux and Apple Silicon releases ship. [AGENTS.md](AGENTS.md) describes the development workflow (`cargo xtask full-check`, the oracle).

## Architecture & Development

- [specs/](specs/README.md) — specifications and verification contracts
- [SAFETY.md](SAFETY.md) — tier-1 `unsafe` audit rules (`#![forbid(unsafe_code)]` everywhere else)
- [DIFFERENCES.md](DIFFERENCES.md) — every intentional difference from stock Lean 4
- [SECURITY.md](SECURITY.md) — reporting vulnerabilities, and what slean treats as untrusted
- [AGENTS.md](AGENTS.md) — contributor workflow (`cargo xtask ...`)

## Contributing

Pull requests are welcome — including AI-generated pull requests! `slean` itself is built with AI coding agents under human guidance. See [AGENTS.md](AGENTS.md) for the workflow (`cargo xtask ...`), specs, and verification gates (compat checks via `slean-oracle`, before/after numbers for perf changes, and tests cited from [specs/](specs/README.md)).

## License

Apache 2.0, like Lean 4. Parts of `slean` are ports of Lean 4 code (Copyright Microsoft Corporation and the Lean FRO contributors); see [NOTICE](NOTICE).
