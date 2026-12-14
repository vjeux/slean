# The resident daemon

*Chapter 9, deep dive 2. Status: opt-in. With `SLEAN_DAEMON=1`, or `slean --daemon File.lean`, a check of one file goes to a warm daemon process, and slean's `lake build` goes to a warm Lake daemon; `SLEAN_DAEMON_FAST=1` adds the fast path for edits that later commands cannot see.*

## A resident checking process

Every `lean File.lean` starts a process, imports the file's dependencies and elaborates the whole file. For a file that imports Mathlib, the import alone takes seconds, and an agent or a script that checks the same file after each small edit pays it every time.

The daemon keeps that work. Its input is a command line from a client, `slean` or `lake`; its output is exactly what a cold run of the same command line would print, with the same exit code. Between requests it keeps the imported environment and the snapshots of the files it checked, so a check after an edit starts from the previous run, as Lean's language server does.

> **Core invariant:** a served check is required to print the same messages and exit with the same code as the same command line run cold, whatever the daemon checked before. Inputs outside the daemon's key, such as an environment variable no list names, are assumed not to change results.

## What the daemon serves

The client sends its command line over a Unix socket, starting the daemon on first use, and relays the daemon's output to its own standard output and standard error. When both are one file, as `2>&1` makes them, the output arrives in the order the daemon's frontend wrote it.

Only one kind of command line is served: a check of one file, with a short list of options that change messages but not files. Everything else runs cold with its original arguments: writing `.olean`, `.ilean` or C files, `--run`, `--stdin`, process limits, profiling. So does a check the daemon declines, a daemon that cannot be reached, and a daemon that stops before printing anything; nothing is printed before the cold run starts.

A daemon that fails after its output has begun to reach the client is reported as a failure, and the check is not run a second time, since part of its output has already been relayed.

## One daemon per binary, environment and file header

A daemon serves a client only when it runs the same slean binary, by canonical path, size, modification time, inode and device, so a rebuilt binary gets a new daemon. It also needs the same Lean-relevant environment, and the same working directory when `LEAN_PATH` or `LEAN_SRC_PATH` holds a relative entry:

```rust
// slean (Rust): crates/slean-build/src/daemon/key.rs, KEY_PREFIXES
const KEY_PREFIXES: &[&[u8]] = &[
    b"LEAN",
    b"LAKE",
    b"ELAN",
    b"SLEAN_",
    b"__LEAN",
    b"TRY_AT_EACH_STEP_",
    b"GIT_",
    b"LC_",
    b"XDG_",
];
```

A second list adds single variables, among them `CI`, which Mathlib's `says` tactic reads, and `PATH` and `HOME`. Variables outside the key come from the environment the daemon started in, as in Lean's language server. Keying on every variable would start a daemon per command for clients such as agent harnesses, which set new values, such as call ids, in every command they run.

A daemon for `lean` also serves only files with one *header*: the same ordered imports, with their flags, and the same module mode. A process runs the initializers of the modules it imports once, and an extension registered by one import is unknown to the environments imported before it. A daemon that served two import sets in one process panicked in Mathlib, so each header has its own daemon, and files importing only the prelude share the first.

> **Figure 9.6 — Routing a check to a daemon** *(static)*
>
> - **Concept:** a client finds its daemon by a key made of the binary, the Lean-relevant environment and the file's header; anything the daemon does not serve runs cold.
> - **Content:** a client box on the left with three inputs: the binary's identity, the environment's `LEAN*`, `LAKE*`, `SLEAN_*` and similar variables, and the file's header, its ordered `import` lines and module mode. Their hash names a socket in the middle. On the right, three daemon boxes for three headers, one holding the import of Mathlib and snapshots of two files. A dashed arrow from the client to "cold run" is labelled "not a single-file check, or no daemon".
> - **Caption:** One `lean` daemon per binary, environment and header; everything else runs cold.
> - **By hand:** with the default cap of 3 daemons per binary and environment, a client that needs a fourth header first stops the least recently used daemon, leaving 3.

## Reusing snapshots

A served check runs the steps of Lean's frontend with the file's previous snapshot as the old state, as the language server's file worker does after an edit. Lean's language processor then reuses the imported environment and every command before the first change. A file the daemon has not seen, with the same header and options as one it has, starts from that file's snapshot cut to its header and given the new module's name. A file whose header parsed with messages reuses only its imports.

Kept snapshots hold full command data, as reuse needs, and they are kept only while their imports are what they were:

1. a snapshot is reused only while every module file its imports read has the size, modification time, inode and device it had when the snapshot was kept;
2. a snapshot whose module files changed while it was being made is not kept at all;
3. a changed module file among those any check read restarts the daemon, since a process runs a module's initializers once.

## Bounded resources

Lean never frees an imported environment, so a daemon that lives forever would grow forever. Its limits:

- it exits after 900 seconds without a request, when its socket is removed or replaced, or when its binary changes;
- it exits after a check that leaves it over a sixth of the machine's memory resident, or once the imported environments it keeps number more than 3;
- it keeps at most 8 snapshots, dropping the least recently used;
- a client starting a daemon first stops the least recently used daemons of its binary and environment past 3.

Each limit has an environment variable that moves it, and a build the daemon runs reuses the daemon's worker threads instead of starting threads of its own, since each exiting thread leaves its allocator heap behind.

## Measurements

| File and edit | Cold `slean` | Cold `lean` | Served, unchanged | Served, one-line edit |
|---|---|---|---|---|
| `import Mathlib` and three theorems, editing the second's proof | 1.64–1.75 s | 4.48 s | 15 ms | 88–119 ms |
| `Mathlib/Order/Basic.lean`, 275 commands, editing the proof at command 62 | 3.51–3.61 s | 2.94–3.76 s | 26 ms | 2.16–2.23 s |

*From slean's incremental-compilation design: one 30-core machine, Mathlib v4.36.0 with its cache and slean's import images warm, outputs byte-identical to cold runs at every step.*

The second row is where Lean's reuse stops short. The daemon reuses every command before the edit and elaborates the 213 from the edited one on, which is what the language server does too; the recordings of the first deep dive show that almost none of those commands read anything the edit changed.

## The fast path

With `SLEAN_DAEMON_FAST=1`, the daemon collects every command's recording, keeping a command's frame until the tasks it spawned have ended, and may answer a check without elaborating the commands after an edit. The edit replaces a span of commands: from the one holding its start to the first one starting at or after its end. The daemon elaborates the new text of that span alone, then decides whether the later commands could see the difference.

That decision has several guards. The new text must parse, without parse messages, through to the start of the untouched suffix, shifted by the change in length, and leave the parser's own state as it was. The scopes and options the new span leaves must equal the previous run's; its name generators and quotation contexts must pass the conditional checks described below. And no later command's recording may have read what the span changed:

```rust
// slean (Rust): crates/slean-build/src/daemon/fast.rs, conflict, abridged
pub fn conflict(reads: &[(Read, Fp)], changed: &Changed) -> Option<Read> {
    reads.iter().map(|&(r, _)| r).find(|r| match *r {
        Read::Const { name, part } => changed
            .consts
            .get(&name)
            .is_some_and(|&first| part >= first),
        …
        Read::Source
        | Read::Position
        | Read::IoFile { .. }
        | Read::Global { .. }
        | Read::Volatile => true,
    })
}
```

A read of a changed constant conflicts when it read the changed part or a later one: existence, kind, interface and body, in that order. A read of the source, of positions, of files, of global references or of the clock always conflicts, since those changes are not tracked. A moved name generator matters only when a later message shows a name it makes.

When every guard passes, the daemon reports the later commands' messages from the previous run, moved by the number of lines the edit added or removed. The full check then runs in the background, and its report must equal the fast answer. A fast answer may already have reached the client when its full run disagrees; the daemon then turns the fast path off for the rest of its life. A separate opt-in mode, `SLEAN_DAEMON_FAST=defer`, postpones the full run instead.

When a guard fails, the fast path declines, and the daemon falls back to Lean's snapshot reuse: it elaborates the edited command and every command after it, as without the fast path.

> **Figure 9.7 — The fast path's decision** *(interactive)*
>
> - **Concept:** the commands after an edit are skipped when no recorded read of theirs touches what the edited command changed; otherwise the daemon falls back to Lean's reuse.
> - **Initial state:** an illustrative edited command whose change is drawn as "the body of `Ne.lt_of_le` changed", and three later commands with their recorded reads: one reads `Ne.lt_of_le`'s interface, one reads one step of the instance tree for a query, one reads an option. No read conflicts; the result reads "fast answer", with "full check in the background" below.
> - **Control:** one toggle, "a later command inspects the proof of `Ne.lt_of_le`". On, that command's read becomes a `Body` read, it lights up as a conflict, and the result reads "declined: elaborate from the edited command on".
> - **Caption:** A change to a theorem's proof conflicts only with commands that read the proof.
> - **By hand:** parts are ordered existence < kind < interface < body. A change to the body conflicts with a read of part p when p ≥ body: an `Interface` read does not conflict, a `Body` read does.

Two patterns of Mathlib needed rules of their own. Every command trades one quotation context for another, named after a hash of its text, so the daemon checks that the contexts the edited command took leave every later command's contexts unchanged. And linters read the declaration-range extension whole, but look only at declarations at or after their own command, so a change to the edited command's own ranges does not conflict with them.

On `Mathlib/Order/Basic.lean`, with the proof edit at command 62, the fast path answered in 38 ms instead of 2.2–3.1 s, reusing the 211 later commands its guards allowed, and every answer was confirmed by its full run.

## `lake build` through a warm Lake

The same daemon design serves `lake build`, with a separate Lake daemon per binary and environment rather than per header. With `SLEAN_DAEMON=1`, slean's `lake` sends a build to it when the command's options suit the native path, standard output and standard error are not terminals, the workspace has its manifest and every package present, and Lake's artifact cache is not in use.

The Lake daemon initialized Lake's modules once. It loads the workspace with Lake's own loader, keeping what the load logs. It may reuse a workspace an earlier request loaded only for the same working directory and command line, when that load logged nothing, every `lakefile.lean` imports only Lean's and Lake's own modules, and none of the files the load read has changed since.

| No-op `lake build` of Mathlib v4.36.0 | Time |
|---|---|
| served by a warm Lake daemon | 0.49–0.60 s, the first request 1.9 s |
| slean's `lake`, cold, on its native path | 1.5–1.9 s |
| Lean's own `lake` | 4.7 s |

*From slean's incremental-compilation design: one shared 166-core machine.*

## Limits of the daemon

- **Opt-in, and one file at a time.** Only single-file checks and supported `lake build`s are served; everything else runs cold.
- **One daemon per header.** Files with different imports pay for their own imports and their own process.
- **Lean's reuse stops at the first change.** Without the fast path, a served edit still elaborates every command after it.
- **The fast path trusts its recordings.** It relies on the recordings for what they track and compares the rest directly; a missing read shows only when the background full run disagrees, after the fast answer may already have been used.

## Sources

- slean:
  - [specs/030-incremental-build/spec.md](https://github.com/vjeux/slean/blob/main/specs/030-incremental-build/spec.md): the daemon's requirements: what is served, the key, headers, stale imports, bounded resources, the fast path, deferred full runs and the Lake daemon.
  - [INCREMENTAL.md](https://github.com/vjeux/slean/blob/main/INCREMENTAL.md): the daemon's design and its measurements, the fast path's rules and the Lake daemon's times.
  - [crates/slean-build/src/daemon/key.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/daemon/key.rs): the daemon's key.
  - [crates/slean-build/src/daemon/cache.rs](https://github.com/vjeux/slean/blob/main/crates/slean-build/src/daemon/cache.rs): `HeaderKey`, the header and options snapshots are filed by.
  - [crates/slean-driver/src/daemon.rs](https://github.com/vjeux/slean/blob/main/crates/slean-driver/src/daemon.rs): the served check, `fast_check` and the fallback to Lean's reuse.
  - [crates/slean-build/src/daemon/fast.rs](https://github.com/vjeux/slean/blob/51656a2522f9b296d463147f7927536ad4e64415/crates/slean-build/src/daemon/fast.rs): edits, changed state and `conflict`.
- Lean 4 v4.36.0:
  - [src/Lean/Elab/Frontend.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Frontend.lean): the frontend whose steps the daemon runs, and header snapshots.
  - [src/Lean/Language/Lean.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Language/Lean.lean): reuse of snapshots up to the first changed command.
