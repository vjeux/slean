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

Files slean loads from disk are data, never code ([spec 003](specs/003-memory-safety/spec.md) FR14):

- **No native code from files.** Nothing in a file slean loads is run as machine code, and a file that
  holds a function is refused, but for a snapshot that this user's own slean saved and sealed
  (`--incr-save`). Executable code comes only from slean's own compiler and IR
  engine: a pure-Lean `precompileModules` library runs through slean's Cranelift JIT/AOT compiler
  instead of a downloaded `.so` being loaded with `dlopen`.
- **Validated `.olean` files.** Every `.olean` region is validated structurally before any of its
  bytes are read through (pointer bounds, alignment, object tags and sizes, big numbers, strings and
  arrays); a region that fails is refused with an error
  ([spec 017](specs/017-storage-and-format/spec.md) FR22). This is a check of the structure, not of the
  kinds of the objects: a file that was changed on purpose can still make `lean` read an object as another
  kind and crash. Import only module files that you'd also run code from.
- **Pointer-free `.slean` stores.** The `.slean` module stores (and the `.slean` files the
  [CDN](https://github.com/vjeux/slean-cdn) serves) hold no pointers, and are validated when opened
  ([spec 017](specs/017-storage-and-format/spec.md)). That too is a check of the structure: in one that was
  changed on purpose an extension's entry can be of another kind than its reader expects, and crash `lean`.
  slean keeps no file with pointers in it for its own
  later runs (FR76): it writes one only where somebody asks for Lean's own formats (`.olean` files,
  `--incr-save` snapshots).
- **Authenticated caches.** The record of validated files, the shared libraries that slean's own
  compiler built, `--incr-save` snapshots and the unpacked copies of `.slean` packs (Lean's library, where the
  toolchain's directory can't be written, and a package from the CDN) are authenticated with a keyed MAC under a
  per-user key kept outside the cache directories (mode 0600): write access to a cache directory is not enough to
  make slean trust one of them. A library without a valid seal is never loaded, and a pack is unpacked again
  ([spec 011](specs/011-env-loader/spec.md) FR11, spec 003 FR14, spec 017 FR52).
- **Verified downloads.** `slean-install` checks each release archive against the release's
  `SHA256SUMS` before installing it.

Memory safety in the implementation itself: `unsafe` Rust appears only in a small audited core, and
every other crate is compiled with `#![forbid(unsafe_code)]` ([SAFETY.md](SAFETY.md)).

## Not a security boundary

Building a Lean project runs its code, as with Lean itself: `lakefile.lean`, metaprograms, tactics,
`#eval` and `initialize` blocks run with the user's permissions. Opening or building an untrusted
project is running untrusted code; the protections above are about files loaded as data (`.olean`,
`.slean`, caches and downloads), not about Lean programs.

What an import read of module files, the constants of Lean's own library among them, lies in memory that can't be
written: `unsafe` or foreign code that writes there by mistake ends the process
([spec 003](specs/003-memory-safety/spec.md) FR32, FR33). That holds for these objects alone. The environment's own can be
written, as in Lean, and so can, for Lean v4.37.0, the merged maps from names to imported constants. Tried on Linux (on ARM in an emulator), and for Windows under wine alone; on macOS it hasn't been run.
