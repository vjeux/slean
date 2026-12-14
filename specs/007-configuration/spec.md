**ID**: `007-configuration` · **Created**: 2026-12-14 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-jit · **Builds on**: spec 003, spec 006, spec 011, spec 015, spec 017

# Configuration: slean's environment variables, caches and secret

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean grew one environment variable per experiment, one cache directory per subsystem and one secret per cache: by Dec 14 the binary read 122 `SLEAN_*` variables, eight crates each worked out the cache directory, and three files under `~/.config/slean` held keys. A user should find one short list of knobs, one cache directory and one secret, and a contributor should find one place that reads them (the `slean-config` crate), with a check that keeps it that way.

## Terms

- **Cache root**: the directory every cache slean writes lives in: `$XDG_CACHE_HOME/slean`, else `$HOME/.cache/slean`.
- **Secret**: 32 random bytes of the user's, in `$XDG_CONFIG_HOME/slean/key` (else `~/.config/slean/key`), readable by its owner only, outside the cache root.
- **Purpose**: what a key derived from the secret authenticates (import images, sealed shared libraries, the record of validated `.olean` files).

## Requirements

- **FR1 — One cache root.** *(review)* Every cache slean writes for its user (import images, regions, proof terms, CDN objects, plugin shims, the exact index, the record of validated `.olean` files, the lake path's files) MUST be a directory or file of the cache root, found through `slean_config::cache_root` / `cache_dir`; an empty `XDG_CACHE_HOME` or `HOME` MUST count as unset, and with neither set there MUST be no cache root (each cache then keeps nothing, or uses the temporary directory where it did before).
- **FR2 — One secret, one key per purpose.** Everything slean authenticates on disk with a per-user secret (import images, spec 011 FR11; sealed shared libraries, spec 003 FR14; the record of validated `.olean` files, spec 017 FR22) MUST use a key derived from the one secret for its own purpose (BLAKE3's key derivation, so that what one purpose authenticates never passes for another's). The secret MUST be made on first use whole (written to a file of its own, then linked into place: the first link wins, and no reader sees part of one) and owner-only, and a secret others can read or write, or one not 32 bytes long, MUST be refused.

## Verification plan

| Req | Verification | Level |
|-----|--------------|-------|
| FR1 | slean-config `the_cache_root_follows_xdg_then_home`; `review: no crate but slean-config reads XDG_CACHE_HOME for slean's own caches` | unit, review |
| FR2 | slean-config `one_secret_gives_each_purpose_its_own_key`, `a_secret_others_can_read_is_refused`, `concurrent_first_uses_agree_on_one_secret` | unit |

## Decision log

### DEC-1 — One secret, a key derived per purpose

The three secrets of before (`image-key`, `seal.key`, `olean-validated.key`) became one, from which each purpose derives its key with BLAKE3's key derivation (its purpose string as the context). A user then has one file to protect, back up or delete, and still nothing one purpose authenticates passes for another's: the keys share no bytes an attacker could reuse across purposes. The records authenticated under the old secrets miss once after the change (images saved again, shims rebuilt, regions walked once), which costs less than carrying three secrets forever. The coordinator, Dec 14 (item 6 of the pre-launch cleanup, approved by vjeux): "one shared helper for cache root + one secret key".
