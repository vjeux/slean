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

- **No native code from files.** No file slean loads makes it execute machine code from that file or
  jump through a pointer stored in it. Executable code comes only from slean's own compiler and IR
  engine: a pure-Lean `precompileModules` library runs through slean's Cranelift JIT/AOT compiler
  instead of a downloaded `.so` being loaded with `dlopen`.
- **Validated `.olean` files.** Every `.olean` region is validated structurally before any of its
  bytes are read through (pointer bounds, alignment, object tags and sizes, big numbers, strings and
  arrays); a region that fails is refused with an error, never a crash
  ([spec 017](specs/017-storage-and-format/spec.md) FR22).
- **Pointer-free `.slean` stores.** The `.slean` module stores (and the `.slean` files the
  [CDN](https://github.com/vjeux/slean-cdn) serves) hold no pointers, and are validated when opened
  ([spec 017](specs/017-storage-and-format/spec.md)). slean keeps no file with pointers in it for its own
  later runs (FR76): it writes one only where somebody asks for Lean's own formats (`.olean` files,
  `--incr-save` snapshots), and for a module whose code is generated later (`compiler.postponeCompile`),
  whose `.ir` files hold them as stock Lean's do.
- **Authenticated caches.** The record of validated files, the shared libraries that slean's own
  compiler built and `--incr-save` snapshots are authenticated with a keyed MAC under a per-user key
  kept outside the cache directories (mode 0600): write access to a cache directory is not enough to
  make slean trust one of them, and a library without a valid seal is never loaded
  ([spec 011](specs/011-env-loader/spec.md) FR11, spec 003 FR14). An unpacked copy of a `.slean` pack in
  the cache is not: Lean's library, where the toolchain's directory can't be written, and a package from
  the CDN are taken by the number in the copy's header, so whoever can write there can change what `lean`
  imports.
- **Verified downloads.** `slean-install` checks each release archive against the release's
  `SHA256SUMS` before installing it.

Memory safety in the implementation itself: `unsafe` Rust appears only in a small audited core, and
every other crate is compiled with `#![forbid(unsafe_code)]` ([SAFETY.md](SAFETY.md)).

## Not a security boundary

Building a Lean project runs its code, as with Lean itself: `lakefile.lean`, metaprograms, tactics,
`#eval` and `initialize` blocks run with the user's permissions. Opening or building an untrusted
project is running untrusted code; the protections above are about files loaded as data (`.olean`,
`.slean`, caches and downloads), not about Lean programs.
