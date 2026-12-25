# Security policy

## Reporting a vulnerability

Please report vulnerabilities privately, through GitHub's private vulnerability reporting on
[vjeux/slean](https://github.com/vjeux/slean): the repository's **Security** tab, then **Report a
vulnerability** ([direct link](https://github.com/vjeux/slean/security/advisories/new)). Do not open
a public issue for a vulnerability.

A useful report names the slean release (`lean --slean-version`) and the platform, and includes the
smallest file or project that reproduces the problem. The fix is prepared in a private security
advisory and published with a new release; reporters are credited in the advisory unless they ask
not to be.

## Supported versions

Fixes go into the latest release on [GitHub Releases](https://github.com/vjeux/slean/releases)
(tags `v<lean>-slean.<major>.<minor>.<patch>`). Older releases are not patched.

## What slean treats as untrusted

Module files, downloads from the CDN and slean's own caches are read as data
([spec 003](specs/003-memory-safety/spec.md) FR14):

- **No native code from these files.** Nothing in them is run as machine code, and a file that holds a
  function is refused, or a mutable reference, a thunk, a task or a promise, unless this user's own slean
  saved and sealed it (`--incr-save`, `CompactedRegion.save`). slean's caches hold no machine code
  ([spec 015](specs/015-interpreter-jit-aot/spec.md) FR18). For a `precompileModules` library of Lean code
  alone no shared library is built or loaded: the process that elaborates a file which needs it (a `lean`; on
  Linux mostly `lake` itself, together with other modules) reads the files of the library's modules and runs
  their code there, interpreted at first and compiled by slean's Cranelift JIT once it's used often. A library
  with C code, what that one imports, and what the project itself has `lean` load (`plugins`, `dynlibs`) are
  shared libraries, built and loaded as in Lean.
- **Validated `.olean` files.** Every `.olean` region is validated structurally before any of its
  bytes are read through (pointer bounds, alignment, object tags and sizes, big numbers, strings and
  arrays); a region that fails is refused with an error
  ([spec 017](specs/017-storage-and-format/spec.md) FR22). This is a check of the structure, and not that the
  file is what the build wrote: one that was changed after it was built, be it a single byte, can still crash
  `lean`, or be read as if it were right. Import only module files that you'd also run code from.
- **Pointer-free `.slean` stores.** The `.slean` module stores (and the `.slean` files the
  [CDN](https://github.com/vjeux/slean-cdn) serves) hold no pointers. Each names its contents by their hash, and
  one whose contents are others is refused when it's opened ([spec 017](specs/017-storage-and-format/spec.md)
  FR74), as is one whose structure is broken. That's no check of the kinds of what it holds: one that was changed
  on purpose, its hash too, can still crash `lean`, or be read as if it were right. slean keeps no file with pointers
  in it for its own later runs (FR76): it writes one only where somebody asks for Lean's own formats (`.olean`
  files, `--incr-save` snapshots).
- **Authenticated caches.** The record of validated files, `--incr-save` snapshots and the unpacked copies
  of `.slean` packs (Lean's library, where the toolchain's directory can't be written, and a package from the
  CDN) are authenticated with a keyed MAC under a per-user key kept outside the cache directories (mode 0600; on
  Windows with the rights that `%APPDATA%\slean` gives it, which slean doesn't check): write access to a cache
  directory is not enough to make slean trust one of them. A copy that isn't what its seal says is unpacked
  again ([spec 007](specs/007-configuration/spec.md) FR2, spec 003 FR14, spec 017 FR22 and FR52). A package
  from the CDN is compared with its seal when a project gets it, and with its own hash, as each `.slean` file
  is, when `lean` opens it. The projects that lie on the cache's file system share its one file of such a
  package, so whoever changes that file, its hash too, changes what all of them import.
- **Verified downloads.** `slean-install` checks each release archive against the release's
  `SHA256SUMS` before installing it.

Memory safety in the implementation itself: `unsafe` Rust appears only in a small audited core, and
every other crate is compiled with `#![forbid(unsafe_code)]` ([SAFETY.md](SAFETY.md)).

## Not a security boundary

Building a Lean project runs its code, as with Lean itself: `lakefile.lean`, metaprograms, tactics,
`#eval` and `initialize` blocks run with the user's permissions. Opening or building an untrusted
project is running untrusted code; the protections above are about files loaded as data (`.olean`,
`.slean`, caches and downloads), not about Lean programs.

A proof by `native_decide` rests on the machine that ran it: `Float.sin`, `Float.exp` and the like can differ in the last bit
between processors, so modules checked on two kinds of processor can contradict each other.

What an import read of module files, the constants of Lean's own library among them, lies in memory that can't be
written: `unsafe` or foreign code that writes there by mistake ends the process
([spec 003](specs/003-memory-safety/spec.md) FR32, FR33). That holds for these objects alone. The environment's own can be
written, as in Lean, and so can, for Lean v4.37.0, the merged maps from names to imported constants. Tried on Linux (on ARM in an emulator), and for Windows under wine alone; on macOS it hasn't been run.
