# Native plugins, shims and sealed libraries

*Chapter 7, deep dive 4. Status: partly built. Plugins load on slean's binary through stub libraries and shims, cached libraries load only with a seal, and pure-Lean `precompileModules` libraries run on Cranelift without `clang`; measurements on real packages are still to come.*

## Native code from outside the compiler

Everything so far ran IR that slean compiled itself. Lean also accepts native code built elsewhere:

- `--plugin` and `--load-dynlib`, and `Lean.loadDynlib` from Lean code, open a shared library in the running process;
- Lake's `precompileModules` and `precompileLibrary` build a package's modules into a shared library with `clang`, and pass it to `lean` when an importer is elaborated.

Such a library was compiled against Lean's own binary, and it assumes that binary. It calls Lean's compiled functions by their C symbols, links against Lean's shared libraries by name, and calls the initializers of the Lean modules it imports.

slean's binary breaks those assumptions in two ways. Its code is Rust, so it does not define all of the C functions of Lean's compiled modules. And opening a library runs machine code from a file, which slean's memory-safety specification allows for the libraries slean caches itself only when they are sealed.

## A library linked against Lean's shared libraries

A plugin's dynamic section names the shared libraries it needs: `libleanshared.so` and its siblings, `libInit_shared.so`, `libLake_shared.so`. Opening it as is would load Lean's own runtime next to slean's, two runtimes in one process.

Before `Dynlib.load` opens a library, slean therefore loads *SONAME-only stubs* of those names that the process does not have: shared libraries with the right SONAME, no needs and no symbols. The plugin's needs bind to the stubs, and its symbol references fall through to slean's executable.

## Shims for the functions slean lacks

A plugin can also call functions that slean's binary does not define. The typical case is a specialization: when the plugin was compiled, Lean's specializer reused a `_spec_` function created by one of Lean's own modules, and the plugin calls it by symbol.

Before loading such a plugin, slean builds a *shim*:

1. read the plugin's undefined dynamic symbols, and the modules it imports from the `initialize_` functions it calls;
2. keep the symbols the process lacks;
3. compile those functions ahead of time from the toolchain's IR files, together with the callees the process also lacks, and a lacking initializer's whole module;
4. load the shim globally and initialize it before the plugin, so the plugin's references resolve to it.

> **Figure 7.10 — Loading a plugin on a binary without Lean's compiled code** *(static)*
>
> - **Concept:** stubs satisfy the plugin's library needs, and a shim compiled from IR supplies the functions slean's binary lacks.
> - **Content:** a plugin box with two kinds of arrows. Arrows for its needed libraries, `libleanshared.so` and `libInit_shared.so`, end at empty stub boxes. Arrows for its undefined symbols split: most end in slean's executable, and two end in a shim box labelled "compiled from IR, cached, sealed", with an arrow from the shim to one more callee it pulled in.
> - **Caption:** The plugin sees the libraries and functions it was linked against, and slean's runtime stays the only one.
> - **By hand:** a plugin with 120 undefined symbols, of which the executable defines 118, gets a shim of 2 functions plus their missing callees.

The shim is cached, keyed by the symbols it defines and the compiler, so a second load reuses it. A failure leaves the load as it was and is noted in the probe log, which records the natives of Lean's own modules that slean could not provide.

slean's own ahead-of-time libraries get the same treatment when they are linked. A library that calls functions of Lean's libraries that the linking slean lacks gets a shim, named in a note next to it, and the loader loads that shim first, rebuilding it if the cache lost it.

## `precompileModules` without `clang`

Stock Lean precompiles a library with `clang` because its interpreter is slow. slean has the interpreter, the JIT and the ahead-of-time libraries of the previous deep dives, so it can run a pure-Lean library natively without a C compiler.

For a library with `precompileModules` or `precompileLibrary`, slean's `lake` and `slean build` decide from the library's code whether C is needed at all:

- an `@[extern]` whose C function slean's executable defines, or one of the math functions that `Float`'s externs name, runs as compiled code calls it;
- an `@[extern]` naming any other C function, an `inline` C pattern, or C code under the declaration's own mangled name needs the library's C;
- a library's own C code, `extern_lib` or `moreLinkObjs`, needs `clang` too.

A library that needs no C runs natively on Cranelift, and no shared library is built for it. One that needs C keeps going to `clang`, as does any library when `SLEAN_PRECOMPILE_CLANG=1` asks for Lake's exact traces and artifacts. An importer outside a precompiled library builds every module of it, as Lake builds the whole shared library.

> **Core invariant:** a precompiled library runs either wholly on slean's compilation of its IR or wholly through `clang`. A library that needs C never runs half-compiled, with some of its externs missing.

## Seals on cached libraries

slean caches three kinds of shared library on disk: ahead-of-time libraries, plugin shims and their SONAME stubs. Loading a cached library runs its machine code, so whoever can write the cache could run code in every later slean process.

Every cached library is therefore *sealed* when it is written: slean computes a keyed BLAKE3 hash of its bytes under a per-user secret, and stores it next to the library as `<lib>.seal`:

```rust
// slean (Rust): crates/slean-ir/src/jit/seal.rs, mac
fn mac(key: &Key, bytes: &[u8]) -> blake3::Hash {
    blake3::keyed_hash(key, bytes)
}
```

The key is 32 bytes from the system's randomness, kept outside every cache in the user's configuration directory, and readable by its owner only; slean refuses a key that others can read or write. A library whose seal is missing, or does not match its bytes under this key, is refused and never opened, whether it was edited after sealing or sealed under another key.

> **Figure 7.11 — The seal check before a cached library is opened** *(static)*
>
> - **Concept:** a cached library is opened only if its bytes hash, under the user's key, to the value in its seal.
> - **Content:** a library file and its `.seal` file. An arrow from the library's bytes and the user's key, drawn as a padlock, into "keyed BLAKE3", whose output is compared with the seal. Equal: an arrow to `dlopen`. Different or missing: a rust arrow to "refused".
> - **Caption:** Without the user's key, no one can produce a seal that slean accepts.
> - **By hand:** a 32-byte key has 2⁸ˣ³² = 2²⁵⁶ possible values.

A seal shows that the bytes are the ones sealed under this key. It does not show which compiler produced them, that their code is correct, or that a plugin is safe to run.

Hashing a large library at every start costs time: a comment records about 0.3 s for a 340 MB ahead-of-time library of Mathlib. After a full check, the seal file also records the library's file identity, sealed with the key. A later check whose identity still matches skips reading the bytes again.

The seal addresses one of the known gaps in slean's rule that files are data, not the whole rule. The specification still lists `--plugin`, `--load-dynlib` and stock `precompileModules` libraries as a compatibility surface that opens native code from files, to be run through slean's own compiler or put behind an explicit opt-in.

## Limits of native code from outside

- **A plugin is trusted machine code.** slean checks what a plugin links against, not what it does. A plugin the user chooses to load runs with the process's full power.
- **Shims cover functions with IR.** A function a plugin calls that has no IR in the toolchain's files cannot be compiled, and the load stays as it was.
- **Native precompilation is measured on tests, not yet on large packages.** The specification lists corpus measurements, such as `iris-lean`, as still to be made.
- **A seal is per key.** A cached library sealed under another user's key is rebuilt rather than trusted.

## Sources

- slean:
  - [crates/slean-ir/src/jit/shim.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/shim.rs): undefined symbols, imported modules, shims, their cache, and the SONAME stubs.
  - [crates/slean-ir/src/jit/seal.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/jit/seal.rs): the key, seals, file identities and `verify_with`.
  - [crates/slean-ir/src/precompile.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/precompile.rs): which externs of a library need C.
  - [crates/slean-ir/src/probe.rs](https://github.com/vjeux/slean/blob/main/crates/slean-ir/src/probe.rs): the probe log of natives slean could not provide.
  - [specs/015-interpreter-jit-aot/spec.md](https://github.com/vjeux/slean/blob/main/specs/015-interpreter-jit-aot/spec.md): plugins on a binary without Lean's compiled code, unprovided natives, and `precompileModules` on Cranelift.
  - [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md): no native code from files, and its known gaps.
  - Change records: [76c0e679](https://github.com/vjeux/slean/commit/76c0e679) and [fa31ac52](https://github.com/vjeux/slean/commit/fa31ac52) (pure-Lean precompiled libraries on Cranelift), [6222bde4](https://github.com/vjeux/slean/commit/6222bde4) (shims for ahead-of-time libraries) and [eaa9f1fe](https://github.com/vjeux/slean/commit/eaa9f1fe) (rebuilding a lost shim).
- Lean 4 v4.36.0:
  - [src/Lean/Compiler/FFI.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/FFI.lean): the flags `leanc` passes to the C compiler.
  - [src/library/dynlib.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/dynlib.cpp): `Dynlib.load`.
- Projects:
  - [BLAKE3-team/BLAKE3](https://github.com/BLAKE3-team/BLAKE3): the keyed hash.
