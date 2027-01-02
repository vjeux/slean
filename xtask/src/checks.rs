//! spec 004 FR82: what has to be right before a commit lands, every check once, and `cargo xtask full-check`, which runs
//! them all on the commit checked out. Until Dec 23 seven commands of xtask's had each an answer of its own, and none of
//! them ran: `main` moved on what a script on somebody's machine had said. A task of xtask's or a corpus of the oracle's
//! that is in no row of [`TABLE`] fails this module's test (Dec 21: 22 checks that nothing ran, 6 of them failing).

use serde::{Deserialize, Serialize};
use slean_base::Cache;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use crate::cycle::{Ended, Row, Said};
use slean_oracle::asked::Cases;

pub(crate) mod reds;

pub const USAGE: &str = "  full-check [--landing --on REF] [--release] [--only TEXT]... [--part K/N] [--again] [--list]
             [--toolchain PATH] [--without-toolchain] [--alone] [--row LINE [--seed N]]...
             [--beside REF]... [--cycle]
      Whether the commit checked out is right (spec 004 FR82): builds its toolchain as a release is
      built, runs each check of the table (xtask/src/checks.rs) once, several side by side, and says of each by name
      whether it's right: it ends well, in its time, and no process of it crashed, whatever that exited with. One that
      isn't is run once more, alone. Last it names what it did not run. What was right stays right: started again on the
      same commit, it goes on where it stopped (--again: from the start). The record is
      target/full-check/<commit>.json, the logs lie beside it. --release: also the checks that a release alone waits for,
      and none of those that `main` alone has.
      --only: the checks whose line has TEXT. --row: this one line of the table, whenever else it's asked, or the line without its
      ` --costs`, with the random numbers N if they're given. --alone: one check after another, each by itself and once. --list: prints the table, with the build of slean that each check needs, and
      runs nothing.
      --beside REF: the lines of the table that another commit's hasn't, or has otherwise, such as a Lean version's branch, with what each
      says; several may be named. Runs nothing.
      --landing --on REF: what `land` waits for on the branch REF and no more (FR79): what the files that differ from it can turn red, in less
      than five minutes on four machines side by side, or on more where it changes many crates, with a toolchain as `slean` builds it. With --list,
      how many machines that is, and which asks what and how long.
      --part: this machine's part of N, each about as long as the others, what goes by counted instructions in the first.
      The parts' records go beside one another where `land` runs, under any names that begin with the commit's.
      --toolchain: a toolchain of the same sources that was built before, its directory or an archive of it
      (`slean-toolchain/…` in a .tar.zst), is put in target/ and not built. One in another worktree of this clone is
      found without.
      --without-toolchain: the checks that need no build of slean, which can begin before there's one.
      --cycle: all of it, which is `main`'s own run: hours. Without it, and without --landing, --row or --only, nothing runs (FR99).
";

/// Where a check runs. The first three run side by side, each its checks in the table's order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lane {
    /// Lean: its tests, Mathlib, the fuzzers.
    Lean,
    /// Lake, the editor, and what modules and packs hold.
    Lake,
    /// slean's own code: every crate's tests, the sources, the runtime under stress.
    Code,
    /// After the others, by itself: it measures.
    Alone,
}
use Lane::{Alone, Code, Lake, Lean};

/// The lanes that run side by side, with their parts of the machine's processors (in 24ths).
const SIDE_BY_SIDE: [(Lane, usize); 3] = [(Lean, 10), (Lake, 7), (Code, 7)];

/// When a check of the full check's has to have been right. (Of 77 mistakes put back one at a time on Dec 24, 2026 any check noticed 44:
/// those before a merge 36. vjeux, Dec 25: "why are we running hours and hours of tests for every change. This is completely unacceptable";
/// Dec 27: "I SPECIFICALLY asked that the checks be less than 5 minutes".)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum When {
    /// Before each group of commits lands, but for one whose files can't turn it red ([`of_a_landing`], spec 004 FR79).
    Merge,
    /// On `main`, all the time: a commit that turns one red comes out at once. A release waits for it, too.
    Cycle,
    /// On `main` alone, all the time, and no release waits for it: whether a value that compiled code gives can prove something false where a
    /// file asks for that (`native_decide`; whoever does believes the compiler and all the code it runs, and `#print axioms` says so), how
    /// long what programs do takes beside stock Lean, and what only whoever works on slean meets.
    Main,
    /// Before a release alone (`--release`): what is slow, and what looks a second way at what another check looks at.
    Release,
}
use When::{Cycle, Main, Merge, Release};

/// What runs a task.
#[derive(Debug, PartialEq)]
pub(crate) enum Runs {
    /// The full check, in this lane, about so many minutes there on 192 processors.
    Full(Lane, u64, When),
    /// This file of xtask's, before every push or on a release's archive.
    In(&'static str),
    /// Whoever needs it: it makes, measures or pushes something.
    Tool,
    /// Nobody, though it checks something: why.
    No(&'static str),
}
use Runs::{Full, In, No, Tool};

type Table = &'static [(&'static str, Runs)];

const PRE_PUSH: Runs = In("prepush.rs");

/// The tasks with their arguments, a task's several checks a row each, but for the corpora of the other Lean versions,
/// which their own branches run. In a check that the full check runs, `{toolchain}` is the commit's toolchain, `{lean}` its
/// `lean`, `{asan}` and `{memcheck}` that of a build of the commit that checks memory ([`CHECKED`]), `{stock}` stock Lean's
/// toolchain, `{lean4}` a checkout of Lean's sources, `{repl}` the community's REPL ([`community_repl`]), and `{seed}` a number
/// that no run had before.
pub(crate) const TABLE: Table = &[
    // Lean.
    // (The known proofs of `False`: none may come back. Then the exports, which a kernel alone reads, and, before a release, the files of
    // slean's tests that the corpus runs once more, for stock `leanchecker`. On `main` alone the proofs that need `native_decide`, and the
    // packages, all but two of which are about what it believes.)
    (
        "oracle soundness-corpus --filter tests/soundness/lean/",
        Full(Lean, 1, Merge),
    ),
    (
        "oracle soundness-corpus --exclude tests/ --exclude packages/",
        Full(Lean, 1, Cycle),
    ),
    (
        "oracle soundness-corpus --filter tests/lean/adversarial",
        Full(Lean, 4, Release),
    ),
    (
        "oracle soundness-corpus --filter tests/soundness/native/ --filter packages/",
        Full(Lean, 3, Main),
    ),
    (
        "oracle lean-tests --strict --costs --no-latest --slean {lean}",
        Full(Lean, 6, Cycle),
    ),
    (
        "oracle mathlib-modules --strict --costs --no-latest --slean {lean}",
        Full(Lean, 6, Cycle),
    ),
    ("oracle soundness-fuzz", Full(Lean, 1, Merge)),
    (
        "oracle kernel-fuzz --seed {seed} --cases 4000",
        Full(Lean, 4, Cycle),
    ),
    (
        "oracle export-fuzz --seed {seed} --cases 1500",
        Full(Lean, 4, Cycle),
    ),
    (
        "oracle checker-fuzz --seed {seed} --cases 200",
        Full(Lean, 3, Cycle),
    ),
    (
        "oracle decide-runs {stock}/lib/lean --seed {seed} --cases 8000",
        No(
            "this kernel runs no closed `Bool` as a program (slean-kernel's `nbe/rules.rs`), and the check is about that program alone",
        ),
    ),
    (
        "oracle decide-runs --cases 50",
        No("the same, in a check of all of Mathlib"),
    ),
    (
        "oracle elab-fuzz --strict --no-latest --slean {lean} --seed {seed}",
        Full(Lean, 1, Merge),
    ),
    (
        "oracle match-fuzz --strict --no-latest --slean {lean} --seed {seed}",
        Full(Lean, 2, Cycle),
    ),
    (
        "oracle meta-fuzz --strict --no-latest --slean {lean} --seed {seed}",
        Full(Lean, 1, Merge),
    ),
    (
        "oracle goal-fuzz --strict --no-latest --slean {lean} --seed {seed}",
        Full(Lean, 2, Cycle),
    ),
    (
        "oracle ir-fuzz --slean {toolchain} --stock {stock} --seed {seed} --cases 540 --jobs 64",
        Full(Lean, 12, Merge),
    ),
    ("oracle ir-ownership", Full(Lean, 3, Cycle)),
    ("oracle registers", Full(Lean, 2, Cycle)),
    ("oracle lcnf --slean {lean}", Full(Lean, 1, Cycle)),
    ("oracle library --slean {lean}", Full(Lean, 1, Cycle)),
    (
        "oracle edits --strict --no-latest --slean {lean}",
        Full(Lean, 5, Cycle),
    ),
    // A constant's types and values made at the import, as where a library handles signals (spec 017 FR83). Else they're made when somebody reads them,
    // whatever the disk: that's what all other checks ask, and `terms-check` asks which way slean takes by itself.
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --exclude .scenario --slean-env SLEAN_DEBUG=terms-now",
        Full(Lean, 3, Release),
    ),
    (
        "oracle soundness-corpus --filter tests/soundness/lean/ --slean-env SLEAN_DEBUG=terms-now",
        Full(Lean, 1, Release),
    ),
    // Lean's tests for compiled code, all of it compiled at its first run.
    (
        "oracle lean-tests --strict --no-latest --slean {lean} --filter tests/compile \
         --slean-env SLEAN_TUNE=jit-threshold=1",
        Full(Lean, 1, Cycle),
    ),
    (
        "mathlib-edit-check --toolchain {toolchain}",
        Full(Lean, 23, Cycle),
    ),
    (
        "oracle heartbeats --full --no-latest --busy-ok --slean {lean}",
        Full(Lean, 15, Cycle),
    ),
    // The files, and the workspaces that are built, edited and built again: these are one in nine, and take four times as long
    // as all the files. Each is run three times over: with all that slean can keep of a build kept (`(.slean, every proof …)`), which
    // noticed whatever any of the three did when mistakes were put back one at a time, and before a release with modules as slean keeps
    // them and as `.olean` files.
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --exclude .scenario",
        Full(Lean, 3, Merge),
    ),
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --filter (.slean,",
        Full(Lean, 5, Cycle),
    ),
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --filter .scenario --exclude (.slean,",
        Full(Lean, 7, Release),
    ),
    ("kernel-exports", Full(Lean, 4, Cycle)),
    // What slean keeps, or answers a quicker way than Lean, is looked at once more, and another answer ends the
    // process. (In the two left out first the kernel says that its second look decided nothing. The two others, until Dec 27, 2026: 4.37's cache
    // of types gives up a long comparison, and the engine, asked beside, takes a name more than Lean's own steps; the term is the same. The commit
    // that has this look know it takes both back in.)
    (
        "oracle lean-tests --strict --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck \
         --exclude kernel_is_def_eq_equiv_manager --exclude elab_bench/big_struct_dep.lean --exclude tests/verif",
        Full(Lean, 4, Cycle),
    ),
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck --filter .scenario",
        Full(Lean, 9, Release),
    ),
    // Public projects that showed a fault once, or have in them what neither Mathlib nor the tests have. (Stock Lean's results are
    // kept in the work directory, like the papers'. What a project needs and isn't there fails it, and so does one that builds nothing.)
    (
        "corpus run --tier release --out-of-the-box --jobs 64 --slean {toolchain} --reference {stock}",
        Full(Lean, 60, Release),
    ),
    // The files of large projects on which stock Lean comes near a limit, or that slean once refused. (They lie beside the release tier's.)
    (
        "oracle hard-files --strict --no-latest --slean {lean}",
        Full(Lean, 10, Release),
    ),
    // All of Mathlib with a quarter of the limits of heartbeats: what got dearer shows there before anybody's theorem fails.
    (
        "oracle near-limits --strict --no-latest --slean {lean}",
        Full(Lean, 14, Release),
    ),
    // Files of Lean's tests, others each time, whose environment is freed and can't be read from then on.
    (
        "oracle freed --strict --no-latest --slean {lean} --seed {seed}",
        Full(Lean, 6, Cycle),
    ),
    ("oracle depths --slean {lean}", Full(Lean, 6, Cycle)),
    // Lean's tests with a random mistake typed in, whose messages are mostly errors: others each time.
    (
        "mutant-fuzz --slean {lean} --src {lean4} --seed {seed} --count 2000 --show 200",
        Full(Lean, 6, Cycle),
    ),
    (
        "oracle options --slean {lean} --seed {seed}",
        Full(Lean, 5, Cycle),
    ),
    // (Stock Lean's kernel does not end on the one left out, and either answer would do.)
    (
        "oracle arena --strict --no-latest --exclude eta-struct-major --slean {lean}",
        Full(Lean, 3, Release),
    ),
    (
        "oracle lean-core --strict --no-latest --slean {lean}",
        Full(Lean, 3, Release),
    ),
    (
        "oracle kernel-rules --stock {stock}",
        Full(Lean, 8, Release),
    ),
    // What slean has in Rust, each function beside the code that Lean compiles its definition to.
    ("oracle ports --slean {lean}", Full(Lean, 13, Cycle)),
    // The library's functions, by the machine code that slean has for them, and once more with whatever runs in the interpreter compiled at
    // its first call.
    (
        "oracle calls Init,Std --slean {lean}",
        Full(Lean, 15, Cycle),
    ),
    (
        "oracle calls Init,Std --slean {lean} --slean-env SLEAN_JIT=1 --slean-env SLEAN_TUNE=jit-threshold=1",
        Full(Lean, 15, Cycle),
    ),
    // slean's own `unsafe` code, and the C code in it, under AddressSanitizer. (Of the first one left out the list of
    // differences says that it runs no slean, which with these two builds it does. The second goes deeper than the
    // stack with the sanitizer's frames. The next three panic on an evaluation's own stack, of which it says that it doesn't know it. The last
    // one's SAT solver gets 10 s by the clock, as in stock Lean: with the sanitizer it takes 6 where nothing else runs, and more beside 40 others.
    // So that one is asked alone.)
    (
        "oracle lean-tests --strict --no-latest --slean {asan} -j 40 --exclude tests/pkg/lean-beam \
         --exclude tests/elab_bench/simp_congr --exclude mark_linear_panic --exclude mark_linear_grow_panic \
         --exclude vector_propagate_mark_panic --exclude bv_bitblast_stress",
        Full(Lean, 60, Release),
    ),
    (
        "oracle lean-tests --strict --no-latest --slean {asan} -j 1 --filter bv_bitblast_stress",
        Full(Alone, 1, Release),
    ),
    // Lake, the editor, and what modules and packs hold.
    ("lake-slean-check", Full(Lake, 8, Cycle)),
    // (Lean's test files as modules of one `lake build`, which run in one process.)
    ("lake-tests-check", Full(Lake, 4, Merge)),
    ("ide-smoke --slean {lean}", Full(Lake, 1, Cycle)),
    ("incr-check", Full(Lake, 4, Cycle)),
    // (an edit in a proof had the editor do every later command again, twice in the week of Dec 27)
    ("incr-check --edits", Full(Lake, 1, Merge)),
    // (what the next build of an edited module gives back of its commands, over every scenario of the editor's and of `lean --incr-load`'s; and each command done again by itself. One of them never ends where
    // `lean` writes its file, official Lean's neither)
    (
        "commands-check --slean {lean} --exclude kept_for_later tests/incr-edits tests/lsp-edits",
        Full(Lake, 2, Cycle),
    ),
    (
        "journal-check --slean {lean} --exclude kept_for_later tests/incr-edits tests/lsp-edits",
        Full(Lake, 1, Cycle),
    ),
    (
        "skip-cases --toolchain {toolchain} --stock {stock}",
        Full(Lake, 12, Cycle),
    ),
    (
        "skip-plans --toolchain {toolchain} --stock {stock} --seed {seed} --plans 100",
        Full(Lake, 4, Cycle),
    ),
    // Of the edits whose later commands stay as they were, those that a wrong note of what a command read shows first: no other check before a
    // landing sees an answer that's right and comes late.
    (
        "lsp-replay --versions --root tests/lsp-edits a_line_in_a_definition.lean matcher_proof.lean names_in_messages.lean \
         splice_moves_positions.lean",
        Full(Lake, 1, Merge),
    ),
    // The modules that these files start with, of all of them: a file that comes to a branch from `main` may name what its Lean hasn't.
    (
        "lsp-replay --versions --modules --root tests/lsp-edits .",
        Full(Lake, 1, Merge),
    ),
    (
        "lsp-replay --versions --root tests/lsp-edits --compare --hovers .",
        Full(Lake, 5, Cycle),
    ),
    // What a client that shows widgets is sent, of the files about it.
    (
        "lsp-replay --versions --root tests/lsp-edits --names what_a_click_writes.lean \
         places_in_a_message_s_text.lean names_in_messages.lean code_actions_within_a_line.lean",
        Full(Lake, 1, Cycle),
    ),
    (
        "lsp-replay --versions --root tests/lsp-edits --reference {stock}/bin/lean .",
        Full(Lake, 4, Cycle),
    ),
    (
        "edit-plans --toolchain {toolchain} --stock {stock} --seed {seed}",
        Full(Lake, 4, Cycle),
    ),
    // Lean's tests with a random mistake typed into the server and taken back: what `lean` says rightly has ended a file's server
    // (#56).
    (
        "mutant-fuzz --typed --slean {lean} --src {lean4} --seed {seed} --count 3000 --show 200",
        Full(Lake, 8, Cycle),
    ),
    // What the server answers to 24 kinds of questions, about files of Lean's that it only has open.
    (
        "lsp-diff --slean {lean} --sample 60 --seed {seed} --show 200 {lean4}",
        Full(Lake, 6, Cycle),
    ),
    ("lake-archive-check", Full(Lake, 1, Merge)),
    ("lake-custom-check", Full(Lake, 1, Merge)),
    ("lake-precompile-check", Full(Lake, 2, Cycle)),
    ("lake-cdn-check", Full(Lake, 2, Cycle)),
    (
        "lake-catalog-check --lean-tests {lean4}/tests/lake/tests",
        Full(Lake, 1, Merge),
    ),
    ("lake-ram-check", Full(Lake, 1, Cycle)),
    (
        "lake-plan-check --toolchain {toolchain} --stock {stock} --fuzz 60 --seed {seed} --strace",
        Full(Lake, 8, Cycle),
    ),
    ("lake-repeats --lean-src {lean4}", Full(Lake, 7, Cycle)),
    (
        "import-plans --toolchain {toolchain} --stock {stock} --seed {seed}",
        Full(Lake, 3, Cycle),
    ),
    ("slean-format-check", Full(Lake, 4, Cycle)),
    ("export-diff", Full(Lake, 3, Cycle)),
    (
        "determinism --toolchain {toolchain} --seed {seed}",
        Full(Lake, 1, Cycle),
    ),
    ("stale-code-check", Full(Lake, 6, Cycle)),
    ("own-files-check", Full(Lake, 1, Merge)),
    (
        "new-toolchain-check --toolchain {toolchain}",
        Full(Lake, 1, Cycle),
    ),
    ("terms-check --toolchain {toolchain}", Full(Lake, 1, Cycle)),
    (
        "stale-native-check --toolchain {toolchain}",
        Full(Lake, 2, Cycle),
    ),
    ("proof-cache-check", Full(Lake, 4, Cycle)),
    ("errors-alone --toolchain {toolchain}", Full(Lake, 1, Cycle)),
    ("slean-check test --slean {lean}", Full(Lake, 1, Cycle)),
    ("repl diff --repl {repl}", Full(Lake, 3, Release)),
    // slean's own code. The sources first: they are quick, need no build, and what they find is mostly a line. (`pre-push` asks these of
    // each author's commits, `other-systems` where a line can be right on one system alone; two that pass by themselves can fail together.)
    ("spec-check", Full(Code, 1, Merge)),
    ("unsafe-report --check", Full(Code, 1, Merge)),
    ("byname-check --check", Full(Code, 1, Merge)),
    ("env-check", Full(Code, 1, Merge)),
    ("concurrency-check", Full(Code, 1, Merge)),
    ("lossy-check", Full(Code, 1, Merge)),
    ("import-doors", Full(Code, 1, Merge)),
    ("one-answer", Full(Code, 1, Merge)),
    ("global-state", Full(Code, 1, Merge)),
    // (What the ports write down of this release's own code: positions, attributes, constants.)
    ("panic-positions", Full(Code, 1, Merge)),
    ("builtin-attrs", Full(Code, 1, Merge)),
    ("const-check --strict --quiet", Full(Code, 1, Merge)),
    ("abi-verify --keep-going", Full(Code, 1, Cycle)),
    ("lints", Full(Code, 3, Merge)),
    ("other-systems", Full(Code, 6, Cycle)),
    // (the toolchains themselves, which that doesn't make, from nothing)
    (
        "release every-platform --rehearse --apart --only windows,darwin_aarch64",
        Full(Code, 14, Main),
    ),
    // (of these two a landing asks the crates and the proofs that it changes: `of_a_landing`)
    ("crate-tests", Full(Code, 8, Cycle)),
    // (each crate's as `cargo test -p` builds them, one after the other: a quarter of an hour where the machine does nothing else)
    ("crate-tests --alone", Full(Code, 18, Main)),
    ("selftests", Full(Code, 1, Merge)),
    (
        "aot-bench --lean-src {lean4} --runs 1",
        Full(Code, 7, Release),
    ),
    // Lean's compiled tests as slean compiles them from their IR: `oracle lean-tests` compiles their C.
    (
        "aot-bench --lean-src {lean4} --toolchain {toolchain} --pile compile --runs 1",
        Full(Code, 5, Release),
    ),
    ("session-stress", Full(Code, 5, Cycle)),
    // One in fifteen of Lean's tests with freed memory poisoned and each count of references checked. (This one, `canary --memcheck` and the allocator under AddressSanitizer ran before a release
    // alone until Dec 31, 2026: whatever frees too early was found then, days after the commit that did it.)
    (
        "oracle lean-tests-smoke --strict --no-latest --slean {memcheck}",
        Full(Code, 9, Cycle),
    ),
    ("alloc-stress --sanitizer none", Full(Code, 1, Cycle)),
    ("alloc-stress --sanitizer address", Full(Code, 2, Cycle)),
    (
        "compiler-diff --slean {lean} --sample 3000",
        Full(Code, 3, Cycle),
    ),
    (
        "rt-tests --lean-src {lean4} --dir engines/slean-rt/tests/lean",
        Full(Code, 1, Merge),
    ),
    // (What's written down of official Lean's own files, which these make again: seconds, and no build.)
    ("grammar-gen --check", Full(Code, 1, Merge)),
    ("stock-names --check --stock {stock}", Full(Code, 1, Merge)),
    ("c-functions --check --stock {stock}", Full(Code, 1, Merge)),
    ("proof-check", Full(Code, 1, Cycle)),
    // (each function in the proofs' tables of the code is the one that the proof was read against: no Lean runs)
    ("proof-check --ties", Full(Code, 1, Merge)),
    // (and by stock Lean of the version that the release is for: what's said of the proofs is that Lean accepts them, not that slean does)
    (
        "proof-check --lean {stock}/bin/lean",
        Full(Code, 4, Release),
    ),
    (
        "canary --memcheck --slean {memcheck}",
        Full(Code, 13, Cycle),
    ),
    // (Until Dec 30, 2026 before a release alone. `92f2eb079d` and `d321266c25`, both of that day, had it red, and nobody had asked it of them.)
    ("session-stress --tsan", Full(Code, 15, Cycle)),
    ("stage5-ratchet", PRE_PUSH),
    // On a release's archive.
    ("stock-exports", In("release_gate.rs")),
    // What measures. (`elab-smoke` goes by the clock: 13 s with nothing beside it, and red over 15. `pre-push` asks it first of all, where it has the time.)
    ("startup", Full(Alone, 1, Cycle)),
    ("elab-smoke --lean {lean}", Full(Alone, 1, Cycle)),
    // (by the time that it takes, on few processors at a time)
    (
        "oracle growth --strict --no-latest --jobs 12 --slean {lean}",
        Full(Alone, 6, Cycle),
    ),
    // (by the clock, on all processors)
    (
        "small-modules-over-mathlib --toolchain {toolchain}",
        Full(Alone, 2, Cycle),
    ),
    ("perf --costs --slean {lean}", Full(Alone, 4, Cycle)),
    (
        "op-bench --costs --toolchain {toolchain}",
        Full(Alone, 7, Cycle),
    ),
    // (twice by this commit and twice by an older one, whose toolchain is built once on each machine)
    (
        "whole-mathlib --toolchain {toolchain}",
        Full(Alone, 24, Main),
    ),
    // The same by the clock alone, which any machine has: those that check `main` count no instructions, and nobody had asked for five days. (A release
    // is timed beside its own build without a training instead, and beside the release before: `release gate --checks training,older-operations`.)
    ("op-bench --toolchain {toolchain}", Full(Alone, 7, Main)),
    // What the full check does not run.
    (
        "oracle calls Init,Std,Lean --slean {lean}",
        No(
            "it takes 85 minutes, and once more with every function compiled at its first call: run by hand, by whoever looks for wrong answers in `Lean`",
        ),
    ),
    (
        "oracle lean-bench --strict --no-latest --slean {lean}",
        No("its packages come from GitHub, which most machines don't reach: run by hand"),
    ),
    (
        "border-check",
        No("it needs packages of each Lean version: olean/db runs it before a release"),
    ),
    (
        "cdn-consumer-check",
        No("it reads the public packs: the release workflow runs it"),
    ),
    (
        "core-modules",
        No("`oracle library` compares the same modules, and more of them"),
    ),
    (
        "corpus",
        No(
            "the other tiers' packages come from GitHub: perf-corpus-lake runs them before a release",
        ),
    ),
    (
        "damage-check",
        No("it needs packages of each Lean version: olean/db runs it before a release"),
    ),
    (
        "corpus run --tier papers",
        No("the papers are proofs for `main`'s Lean, which builds them"),
    ),
    (
        "lake-upgrade",
        No("it needs the release before: it is run before a release"),
    ),
    (
        "oracle grh",
        No("its project comes from GitHub, and Mathlib covers it"),
    ),
    (
        "oracle mathlib",
        No(
            "stock's kernel alone takes over an hour: `kernel-exports` has slean's read stock's export",
        ),
    ),
    ("oracle mathlib-slice", No("part of `mathlib-modules`")),
    (
        "port-drift",
        No(
            "it compares a port with the next Lean version's sources: whoever moves a branch runs it",
        ),
    ),
    (
        "pantograph",
        No("a benchmark of another project's program, which it needs built"),
    ),
    ("oracle tc-unifier-traces", No("part of `lean-tests`")),
    (
        "oracle lean-files",
        No(
            "`lean-tests` runs the same files by Lean's own scripts; it's for systems without a shell (`elsewhere --compare`)",
        ),
    ),
    (
        "perf-tests",
        No("it measures speed, on an idle machine; `op-bench` and `startup` watch the same code"),
    ),
    // What makes, measures or pushes something.
    ("abi-gen", Tool),
    ("alike", Tool),
    ("cdn", Tool),
    ("canary", Tool),
    ("coverage", Tool),
    ("cycle", Tool),
    ("dead-code", Tool),
    ("elab-prof", Tool),
    ("elsewhere", Tool),
    ("externs", Tool),
    ("full-check", Tool),
    // spec 004 FR93.
    ("reds", In("release.rs")),
    ("kbench", Tool),
    ("kbench-build", Tool),
    ("lake-smoke", Tool),
    ("land", Tool),
    ("lean-src", Tool),
    ("lowering-diff", Tool),
    ("lsp-open", Tool),
    ("lsp-wait", Tool),
    ("merge-lines", Tool),
    ("module-ab", Tool),
    ("moved-numbers", Tool),
    ("pack-convert", Tool),
    ("pack-package", Tool),
    ("pack-stats", Tool),
    ("parallel-places", Tool),
    ("pre-push", Tool),
    ("undone", In("land.rs")),
    ("same-but-release", In("checks.rs")),
    ("record-report", Tool),
    ("release", Tool),
    ("rt-bench", Tool),
    ("slean", In("checks.rs")),
    ("skip-replay", Tool),
    ("slean-pack-toolchain", Tool),
    ("sync-engines", Tool),
    ("tactic-prof", Tool),
    ("upstream-audit", Tool),
];

/// Whether `task` may compare slean with stock Lean: every one in [`TABLE`] that is no tool.
pub(crate) fn compares(task: &str) -> bool {
    let of = |row: &str| row.split(' ').next() == Some(task);
    TABLE
        .iter()
        .any(|(row, runs)| of(row) && *runs != Tool && task != "slean")
}

/// The ends of processes that a check asks for on purpose, and stock Lean's processes end so there, too: the check, and a
/// part of the line that is left.
const ASKED_FOR: &[(&str, &str)] = &[
    // A test that starts its own program again, for the one test that is to end.
    ("crate-tests", " --exact "),
    // The lines that the oracle's own test writes, which go on to whoever asks for such (spec 040 FR34).
    ("crate-tests", "a test of the oracle: ended"),
    // The snapshot that official Lean itself saved, which slean is given and refuses (spec 043 FR8).
    (
        "crate-tests",
        " --incr-load=stock A.lean: runs on another toolchain: ",
    ),
    // The files of slean-cli's tests/checks that end official Lean's process so, too: the test asks that no other of them does (spec 033 FR2).
    (
        "crate-tests",
        " --alone --worker -: ended by a signal: a segmentation fault",
    ),
    ("crate-tests", " --alone --worker -: stack overflow: "),
    // The recursion without an end that a file leaves behind in a stream's worker: that gets no more files, and the test asks that the next ones have another (spec 033 FR15).
    (
        "crate-tests",
        " --slean-command check --jobs 2 --timeout-ms 3000 --worker -: stack overflow: ",
    ),
    // A block without a type, given to the kernel whose rule that a block has one is broken on purpose (spec 040 FR108): its first
    // type isn't there. With no rule broken that check asks for every answer, and `oracle kernel-fuzz` for a whole kernel's.
    (
        "oracle kernel-rules",
        "/tests/kernel-fuzz/inductive.lean: Rust panic: panicked at engines/slean-kernel/src/nbe/inductive.rs:",
    ),
    // The calls that this check makes with numbers no memory holds, on both sides. Where stock Lean answers one that ends slean, the
    // check itself says that the function differs.
    ("oracle calls", "/calls/program-"),
    // The same of the calls that this one makes: an end in the function's own call, which the code of its definition had answered, is a difference
    // there, and one in that code is no answer (spec 040 FR126).
    ("oracle ports", "/ports/program-"),
    // Lean's own tests of `Array.markLinear` and the like.
    ("oracle lean-tests", " was used non-linearly"),
    // Lean's own two programs with a recursion that has no end, on the first thread and on a task's.
    (
        "oracle lean-tests",
        "/tests/compile: ./StackOverflow.lean.out: stack overflow: ",
    ),
    (
        "oracle lean-tests",
        "/tests/compile: ./StackOverflowTask.lean.out: stack overflow: ",
    ),
    (
        "oracle soundness-corpus",
        " -M 1 memory_limit_child_eval.lean: ",
    ),
    (
        "oracle soundness-corpus",
        "issue_06_meta_shiftleft_refusal.lean: INTERNAL PANIC: Nat.shiftl exponent is too big",
    ),
    // 2^64 names are more than memory holds: stock Lean ends there, too.
    (
        "oracle soundness-corpus",
        " names_past_every_array.lean: INTERNAL PANIC: out of memory",
    ),
    // Both once more where all files are one batch of `slean check --strict` (spec 040 FR124): the process that has the file ends, first the one that it
    // shares with others and then one of its own, and what the batch says of each file is compared.
    (
        "oracle soundness-corpus",
        " --worker -: INTERNAL PANIC: Nat.shiftl exponent is too big",
    ),
    (
        "oracle soundness-corpus",
        " --worker -: INTERNAL PANIC: out of memory",
    ),
    // The recursion without an end that issue_44_frames_past_a_page.lean has its own `lean` run.
    ("oracle soundness-corpus", "/Boom.lean: stack overflow: "),
    // The two panics under `LEAN_ABORT_ON_PANIC=1` that closed_terms_computed.lean has its own `lean --run`: exit code 134, stock
    // Lean's, too.
    (
        "oracle soundness-corpus",
        " --run closed_terms_computed.lean panic: a check of slean's own failed: ",
    ),
    (
        "oracle soundness-corpus",
        " --run closed_terms_computed.lean default: a check of slean's own failed: ",
    ),
    // The recursion without an end that `overflow.lean` runs in the middle of other files' sessions (spec 040 FR133). Of the files that the check is
    // about, it compares each end itself.
    (
        "oracle hard-files",
        " --lake-worker 1073741824 8: stack overflow: ",
    ),
    // How the programs end that these tests write and start: by a limit of memory, a number too big for its operation, each way
    // that process_end_output.lean asks for, a recursion without an end, and an import whose own code ends it.
    ("oracle slean-tests", " -M 1 memory_limit_child_eval.lean: "),
    (
        "oracle slean-tests",
        " powers_and_shifts_child.lean: INTERNAL PANIC: Nat.",
    ),
    ("oracle slean-tests", " process_end_prog.lean "),
    // The marked values that linear_mark_just_in_time.lean has its own `lean --run` copy (spec 010 FR70).
    ("oracle slean-tests", " linear_mark_just_in_time_prog.lean "),
    ("oracle slean-tests", "/Down.lean: stack overflow: "),
    (
        "oracle slean-tests",
        " Unseen.lean: a check of slean's own failed: libc++abi: ",
    ),
    // The build of evaluated_as_it_comes.scenario in which a parser runs a function that nobody has the code of. Stock Lean's process ends there, too, and what
    // both say of it is compared.
    (
        "oracle slean-tests",
        " native implementation of external declaration 'nobodys'",
    ),
    // The modules that end in the middle (its `one_ends`) and by their own `unsafe` code, and two that evaluate what Lake's own
    // session alone has set (its `names_of_lake`).
    ("lake-slean-check", "/one-ends/"),
    ("lake-slean-check", "/unsafe-code/"),
    // Step 167's recursions that 8 MiB don't hold: stock Lean's processes end there, too, and what both say of each module is compared.
    ("lake-slean-check", "/own-stacks/"),
    ("lake-slean-check", "cannot evaluate 'Lake.targetAttr'"),
    ("lake-slean-check", ".Lake.importEnvCache'"),
    // The builds that are told by variables to take stock Lean's toolchain.
    ("lake-slean-check", "/which-lean/"),
    // It compares the programs, on one library.
    ("export-diff", "/leanexport "),
    // What it's for: slean's checker and exporter on stock Lean's own library.
    ("oracle lean-core", ": runs on another toolchain: "),
    // Its program reads stock Lean's library as files that it can free (a pack's region is no file of its own).
    // (Which directory it's given needn't stand there: a line has the command's first 300 characters, and that comes last.)
    ("oracle freed", ": runs on another toolchain: "),
    // The files with a mistake that end stock Lean's process so, too: the check has no answer there, and says that they differ where slean's
    // alone ends (spec 040 FR125).
    ("mutant-fuzz", ".lean: stack overflow: "),
    ("mutant-fuzz", ".lean: INTERNAL PANIC: "),
    // (a `sorry` for the proof that a place is in an array: the code reads behind it)
    ("mutant-fuzz", ".lean: ended by a signal: "),
    (
        "mutant-fuzz",
        ".lean: a check of slean's own failed: libc++abi: ",
    ),
    // A module that runs another one's function while it's elaborated, and imports that one without the code of what it calls: official Lean's process ends
    // there, too, of all versions (Dec 29: plan 10 of the number 3190123317). Whether it does is asked by the check itself, which has it build the same files.
    (
        "skip-plans",
        " native implementation of external declaration 'deep",
    ),
    // The package with the modules that end in the middle, and the files that call a function nobody wrote.
    ("errors-alone", "/errors-alone/build-slean: "),
    (
        "errors-alone",
        " native implementation of external declaration 'missing'",
    ),
    // A module's file damaged under the mapping that its readers have (its `stored`): an error or a crash will do, a proof won't.
    ("stale-code-check", " Stored.lean: "),
    ("stale-code-check", " repl --worker: ended by a signal"),
    // (with nothing asked, a `repl` ends as its worker did)
    ("stale-code-check", "/bin/repl: ended by a signal"),
    // The file that brings its worker down, which the others don't notice.
    ("slean-check test", " --worker -: stack overflow: "),
];

/// What was found of a check.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct Found {
    right: bool,
    /// Its last line, or why it's wrong.
    said: String,
    secs: u64,
    /// What all its processes held at most, in GiB (spec 040 FR118).
    #[serde(default)]
    gib: f64,
    /// Beside the others it was wrong, and why.
    beside: Option<String>,
    /// Of a check that goes by random numbers, its seed: one that was wrong is asked again with the same.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    seed: Option<u64>,
    /// Of such a one, what it asked with them, what of that was wrong, and what it left out (spec 004 FR93).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cases: Option<Cases>,
}

impl Found {
    /// Why this run, a right one, says nothing of what `was` wrong with the same random numbers, if it doesn't: it left that out, or doesn't say what
    /// it left out. `cases`: those that count of what was wrong; a wrong run without any has no name for what it found.
    fn leaves_out(&self, was: &Found, cases: &[&String], has_no_name: bool) -> Option<String> {
        let Some(own) = &self.cases else {
            return Some("the run that was right doesn't say what it left out".into());
        };
        let by_name = cases.iter().find_map(|case| own.leaves_out(case));
        by_name.or_else(|| has_no_name.then(|| own.leaves_out_of(&was.said))?)
    }

    /// The cases that were wrong, and whether there's something wrong beside them that has no name (a crash is noticed beside what a check says).
    fn wrong(&self) -> (Vec<&String>, bool) {
        let cases: Vec<&String> = self.cases.iter().flat_map(|c| &c.wrong).collect();
        let has_no_name = cases.is_empty() || self.said.contains(CRASHED);
        (cases, has_no_name)
    }

    /// Whether what this one says stands in the place of what `was` found: with the same random numbers, and not where that was wrong and this one,
    /// which is right, left just that out, or doesn't say what it left out.
    fn replaces(&self, was: &Found) -> bool {
        let (cases, has_no_name) = was.wrong();
        let is_open = || {
            let is_answer = self.right && !was.right;
            is_answer && self.leaves_out(was, &cases, has_no_name).is_some()
        };
        self.seed == was.seed && (self.seed.is_none() || !is_open())
    }
}

/// What was found of a commit: `target/full-check/<commit>.json`.
#[derive(Default, Serialize, Deserialize)]
struct Record {
    commit: String,
    /// Git's name for all of the commit's files: another commit that has them is the same question.
    #[serde(default)]
    tree: String,
    lean: String,
    /// The version of Lean whose sources (`target/lean4`) its checks read (spec 004 FR90). None in one from before that was asked, or of checks that ran
    /// without a toolchain.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    sources: Option<String>,
    /// Whether it's of the checks that a landing waits for, with a toolchain that isn't built as a release is: a file of its
    /// own, `<commit>.landing.json`.
    #[serde(default)]
    landing: bool,
    /// By the check's line in [`TABLE`].
    found: BTreeMap<String, Found>,
    /// What was found with other random numbers than the last ones, which `found` has: each with its check's line. And what was wrong with the last
    /// ones, where the run that was right with them left it out.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    others: Vec<(String, Found)>,
}

pub(crate) fn dir(root: &Path) -> PathBuf {
    root.join("target/full-check")
}

/// Git's name for all the files of `commit`, its tree's.
fn files_of(root: &Path, commit: &str) -> Option<String> {
    crate::git::out(root, &["rev-parse", &format!("{commit}^{{tree}}")]).ok()
}

impl Record {
    fn at(root: &Path, commit: &str, landing: bool) -> PathBuf {
        let kind = if landing { ".landing" } else { "" };
        dir(root).join(format!("{commit}{kind}.json"))
    }

    fn of_file(file: &Path, commit: &str) -> Option<Record> {
        let there = std::fs::read(file).ok()?;
        let there = serde_json::from_slice::<Record>(&there).ok()?;
        (there.commit == commit).then_some(there)
    }

    /// The one of `commit`, or an empty one.
    fn read(root: &Path, commit: &str, landing: bool) -> Record {
        let there = Record::of_file(&Record::at(root, commit, landing), commit);
        there
            .filter(|r| r.landing == landing)
            .unwrap_or_else(|| Record {
                commit: commit.to_string(),
                tree: files_of(root, commit).unwrap_or_default(),
                lean: slean_base::lean_release::VERSION.to_string(),
                sources: None,
                landing,
                found: BTreeMap::new(),
                others: vec![],
            })
    }

    /// All that was found, with whatever random numbers.
    fn every(&self) -> impl Iterator<Item = (&String, &Found)> {
        self.found
            .iter()
            .chain(self.others.iter().map(|(row, f)| (row, f)))
    }

    /// What there's to say of `row` where it's asked with the random numbers `given`: what was found with them. Where it's asked without: what was wrong,
    /// with whatever numbers, as it's asked with the same ones until it's right. Or else what was found last.
    fn of(&self, row: &str, given: Option<u64>) -> Option<&Found> {
        let every = || self.every().filter(|(r, _)| *r == row).map(|(_, f)| f);
        let is_answered =
            |f: &Found| every().any(|o| o.right && o.seed == f.seed) || reds::is_by_hand(row, f);
        let is_open = |f: &&Found| !f.right && !is_answered(f);
        let first = match given {
            Some(seed) => every().find(|f| f.seed == Some(seed)),
            None => every().find(is_open),
        };
        first.or_else(|| self.found.get(row))
    }

    /// Puts down what was `found` of `row`. What there is for other random numbers stays, and so does what this run left out ([`Found::replaces`]).
    fn put(&mut self, row: &str, found: Found) {
        self.others.retain(|(r, f)| r != row || !found.replaces(f));
        let was = self.found.remove(row).filter(|was| !found.replaces(was));
        self.others.extend(was.map(|was| (row.to_string(), was)));
        self.found.insert(row.to_string(), found);
    }

    /// Those of `commit` that lie here, other machines' among them, and those of a commit with the very same files: its message alone says
    /// something else, as where a reader was named after the checks had run.
    fn all(root: &Path, commit: &str) -> Vec<Record> {
        let files = files_of(root, commit);
        let is_its = |r: &Record| r.commit == commit || Some(&r.tree) == files.as_ref();
        let there = std::fs::read_dir(dir(root)).into_iter().flatten().flatten();
        let all = there.filter_map(|e| std::fs::read(e.path()).ok());
        let all = all.filter_map(|text| serde_json::from_slice::<Record>(&text).ok());
        all.filter(is_its).collect()
    }

    fn write(&self, root: &Path) -> Result<(), String> {
        let at = Record::at(root, &self.commit, self.landing);
        let text = serde_json::to_vec_pretty(self).map_err(|e| e.to_string())?;
        std::fs::write(&at, text).map_err(|e| format!("{}: {e}", at.display()))
    }
}

/// What an earlier run said of some checks, taken out of the records of a commit until the next one has been read ([`forget`]).
pub(crate) struct Forgotten(Vec<(bool, String, Found)>);

/// Takes what's said of `rows` out of the records of `commit` that lie here ([`found_in`]). What random numbers found stays there for a check that's given none: it's
/// asked with the same ones (`--again`).
pub(crate) fn forget(
    root: &Path,
    commit: &str,
    rows: &[(String, Option<u64>)],
) -> Result<Forgotten, String> {
    let mut taken = vec![];
    for landing in [false, true] {
        let Some(mut record) = Record::of_file(&Record::at(root, commit, landing), commit) else {
            continue;
        };
        let goes = |row: &str, f: &Found| {
            let mut asked = rows.iter().filter(|(r, _)| *r == without_counting(row));
            asked.any(|(_, seed)| seed.is_some() || f.right || f.seed.is_none())
        };
        let all = std::mem::take(&mut record.found);
        let (mut goes, stays): (Vec<_>, Vec<_>) =
            all.into_iter().partition(|(row, f)| goes(row, f));
        record.found = stays.into_iter().collect();
        // (what was found with others than the last ones, only where it's asked with these)
        let is_asked = |(row, f): &(String, Found)| {
            let is = |(r, seed): &(String, Option<u64>)| {
                *r == without_counting(row) && seed.is_some() && *seed == f.seed
            };
            rows.iter().any(is)
        };
        goes.extend(record.others.extract_if(.., |of| is_asked(of)));
        if !goes.is_empty() {
            record.write(root)?;
        }
        taken.extend(goes.into_iter().map(|(row, f)| (landing, row, f)));
    }
    Ok(Forgotten(taken))
}

impl Forgotten {
    /// Puts back what nobody has said anything of since: an answer that a commit has isn't lost by a run that ended before it had one.
    pub(crate) fn put_back(self, root: &Path, commit: &str) -> Result<(), String> {
        for (landing, row, f) in self.0 {
            let mut record = Record::read(root, commit, landing);
            let is_it = |r: &String| without_counting(r) == without_counting(&row);
            match record.found.iter().find(|(r, _)| is_it(r)) {
                None => record.put(&row, f),
                Some((_, now)) if now.replaces(&f) => continue,
                // (it has been asked since, with other random numbers)
                Some(_) => record.others.push((row, f)),
            }
            record.write(root)?;
        }
        Ok(())
    }
}

/// spec 004 FR79: an error unless each check that a landing on `base` waits for ([`of_a_landing`]) was right on `commit`, on this machine or on
/// another whose record lies here. A check that was wrong is right once it was right alone, and one that was right whole is right in part.
pub(crate) fn right(root: &Path, base: &str, commit: &str) -> Result<(), String> {
    let files = changed(root, base, commit)?;
    let found = every(&Record::all(root, commit));
    let right = were_right(&found);
    let is_right = |row: &str| is_in_or_in_parts(row, &right);
    let there = |path: &str| {
        let at = format!("{commit}:{path}");
        crate::git::out(root, &["cat-file", "-e", &at]).is_ok()
    };
    let missing: Vec<String> = of_a_landing(files.lines(), there)
        .iter()
        .filter(|(_, row, _)| !is_right(row))
        .map(|(_, row, _)| said_of(row, &found))
        .collect();
    all_right(
        commit,
        "its landing waits for (`full-check --landing --on <branch>`)",
        &missing,
    )
}

/// Whether `right`, the lines of the checks that were right, have `row`; `crate-tests` of some crates and `proof-check` of some proofs, by whichever runs were
/// right of each: what another landing changes in between makes other lists of them. (A proof by stock Lean's yes alone: slean's own takes what the proof is
/// there to hold it to.)
fn is_in_or_in_parts(row: &str, right: &BTreeSet<String>) -> bool {
    let Some((of, each)) = parted(row) else {
        return is_in(row, right);
    };
    let names: BTreeSet<&str> = right
        .iter()
        .filter_map(|r| parted(r))
        .filter(|(o, _)| *o == of)
        .flat_map(|(_, e)| e)
        .collect();
    (of == CRATE_TESTS && is_in(of, right)) || each.iter().all(|e| names.contains(e))
}

/// The checks that a landing asks of some crates or proofs alone.
const CRATE_TESTS: &str = "crate-tests";
const PROOF_CHECK: &str = "proof-check --lean {stock}/bin/lean";

/// `row`, one of these, and the crates or proofs that it names.
fn parted(row: &str) -> Option<(&'static str, Vec<&str>)> {
    let of = [PROOF_CHECK, CRATE_TESTS]
        .into_iter()
        .find(|of| begins(row, of))?;
    let each: Vec<&str> = row[of.len()..].split_whitespace().collect();
    (!each.is_empty()).then_some((of, each))
}

/// The files that differ between two commits, a line each: of one that moved, the place where it was, too.
fn changed(root: &Path, base: &str, commit: &str) -> Result<String, String> {
    crate::git::out(root, &["diff", "--name-only", "--no-renames", base, commit])
}

/// spec 004 FR79: how many seconds each check of a landing's took, on 160 to 176 processors with the machine's other checks beside it: what three of four
/// were through in, of the 20 landings of Dec 28, 2026. A landing's
/// checks take less than [`AT_MOST`] seconds by the clock, all together, on [`MACHINES`] machines side by side ([`planned`]): a check comes in
/// only for another one that goes to the cycle, which asks all of them on `main` all the time. (vjeux, Dec 27: "I SPECIFICALLY asked that the
/// checks be less than 5 minutes. We have the cycle in the background that does bigger checks and bisects.")
const SECONDS: &[(&str, u64)] = &[
    ("oracle slean-tests", 174),
    ("oracle ir-fuzz", 122),
    ("lints", 150),
    ("rt-tests", 139),
    ("oracle meta-fuzz", 103),
    ("byname-check", 50),
    ("lake-tests-check", 50),
    ("own-files-check", 56),
    ("incr-check --edits", 106),
    ("oracle elab-fuzz", 17),
    ("grammar-gen", 26),
    ("oracle soundness-corpus --filter tests/soundness/lean/", 50),
    ("oracle soundness-corpus --exclude tests/", 14),
    ("selftests", 28),
    ("lake-catalog-check", 40),
    ("lake-custom-check", 18),
    ("lsp-replay --versions --root", 9),
    ("lsp-replay --versions --modules", 7),
    ("lake-archive-check", 15),
    ("oracle soundness-fuzz", 7),
    ("unsafe-report", 3),
    ("concurrency-check", 5),
    ("global-state", 5),
    ("lossy-check", 2),
    ("env-check", 2),
    ("import-doors", 3),
    ("spec-check", 1),
    ("one-answer", 1),
    ("stock-names", 1),
    ("c-functions", 1),
    // (this branch's own)
    ("panic-positions", 7),
    ("builtin-attrs", 4),
    ("const-check", 9),
    ("proof-check --ties", 8),
    // (where numbers change, 4,000 cases of these five families, or where the kernel does, 1,000 of each)
    ("oracle kernel-fuzz", 120),
    ("oracle export-fuzz", 30),
    // (where a proof changes that these are built from)
    ("oracle ir-ownership", 150),
    ("oracle lcnf", 30),
    ("oracle registers", 120),
    // (of six crates that the commits change, compiled while the toolchain is being built)
    ("crate-tests", 165),
    ("crate-tests xtask", 35),
    // (all of them: several are checked at once)
    ("proof-check", 60),
];

/// How many crates' tests one check of a landing has: more of them are asked in several, on several machines. (Dec 27: twelve took 181 s to compile
/// and 249 to run, where the landing's other 29 checks were through after 162.)
const CRATES: usize = 6;

/// How long a landing's checks take by the clock, at most, and on how many machines, if it doesn't change so many crates that it needs more ([`machines_for`]).
const AT_MOST: u64 = 300;
const MACHINES: usize = 4;

/// What a machine needs before its first check of a landing: the commit checked out, its xtask, its toolchain unpacked.
const READY: u64 = 60;

/// spec 004 FR79: what a landing asks where all that its commits change lies in one of these places ([`of_a_landing`]): the checks which such
/// a file can turn red. A file that's in none of them asks for the whole list, and a group whose files lie in several places for all that
/// each of them asks. The tests of the crates that the commits change, and the proofs, come with each file of theirs.
///
/// Whoever adds a place answers for it: a check that isn't in its list finds the mistake of such a file by luck alone, and the cycle asks it
/// on `main` anyway. Nobody leaves out a check by hand for one landing, and nobody adds one.
const CAN_TURN_RED: &[Place] = &[
    // The arithmetic of large numbers. A wrong product is a proof of `False`, and the kernel's own checks, the numbers' tests beside stock
    // Lean and GMP, and their proofs see it before anything that's built with it does. (xtask's tests hold the proofs' theorems against the
    // list of what a program asks the runtime for.)
    Place {
        within: &[
            "engines/slean-base/src/mag.rs",
            "engines/slean-base/src/mag/",
            "engines/slean-rt/tests/nat_",
            "proofs/big-numbers/",
            "proofs/wide-ints/",
            "proofs/PowersModulo.lean",
        ],
        asks: &[
            Asks::Rows(&SOURCES),
            // (the last two other landings leave to the cycle)
            Asks::Rows(&[
                "rt-tests",
                "oracle soundness-corpus --filter tests/soundness/lean/",
                "oracle soundness-corpus --exclude tests/",
                "oracle export-fuzz",
            ]),
            // (the five families that ask random numbers at every length where slean takes another way: the other eighteen are the cycle's)
            Asks::Part(
                "oracle kernel-fuzz --seed {seed} --cases 4000 --filter",
                &["numbers:"],
            ),
            Asks::Part(CRATE_TESTS, &["slean-base", "slean-rt", "xtask"]),
            Asks::Part(
                PROOF_CHECK,
                &[
                    "proofs/PowersModulo.lean",
                    "proofs/big-numbers",
                    "proofs/wide-ints",
                ],
            ),
        ],
    },
    // What stock Lean builds of slean's checks of compiled code: the oracle's three ask it.
    Place {
        within: &[
            "proofs/choices/",
            "proofs/ir-ownership/",
            "proofs/known/",
            "proofs/lcnf/",
            "proofs/registers/",
        ],
        asks: &[
            PROOFS,
            READ_PROOFS,
            Asks::Rows(&["oracle ir-ownership", "oracle lcnf", "oracle registers"]),
        ],
    },
    // The other proofs about slean's code: no program is built with them.
    Place {
        within: &["proofs/"],
        asks: &[PROOFS, READ_PROOFS],
    },
    // The public projects that are built before a release.
    Place {
        within: &["corpus/"],
        asks: &[
            Asks::Rows(&["spec-check"]),
            Asks::Part(CRATE_TESTS, &["xtask"]),
        ],
    },
    // (xtask and the oracle have no place here: the checks are made of them, so a mistake there is red in the next landing, whosever that is, and xtask
    // builds slean, too.)
];

/// spec 004 FR66: what a landing asks beside its whole list where it changes the trusted kernel: what `pre-push` asked of its author until Dec 30, 2026, one after the other, for 5 to 45
/// minutes. (With 4,000 cases of each family, as on `main`, the random declarations alone take 5.)
const OF_THE_KERNEL: &[Asks] = &[
    Asks::Rows(&[
        "oracle soundness-corpus --exclude tests/",
        "oracle export-fuzz",
    ]),
    Asks::Part("oracle kernel-fuzz --seed {seed} --cases", &["1000"]),
];

/// The trusted kernel's directories.
pub(crate) const KERNEL: &[&str] = &["engines/slean-kernel/", "ports/slean-kernel-lean/"];

/// What every proof can turn red, beside itself.
const PROOFS: Asks = Asks::Rows(&["spec-check", "one-answer"]);

/// The crates whose tests read a proof, or have stock Lean build it and hold it against what the code did (`slean_test_env::tied`).
const READ_PROOFS: Asks = Asks::Part(
    CRATE_TESTS,
    &[
        "slean-ir",
        "slean-kernel",
        "slean-kernel-lean",
        "slean-pack",
        "slean-rt",
        "slean-rt-core",
        "slean-term",
        "xtask",
    ],
);

/// The checks of a landing that read slean's sources and build nothing of it.
const SOURCES: [&str; 13] = [
    "spec-check",
    "unsafe-report",
    "byname-check",
    "env-check",
    "concurrency-check",
    "lossy-check",
    "one-answer",
    "global-state",
    "lints",
    "grammar-gen",
    "stock-names",
    "c-functions",
    "proof-check --ties",
];

/// Files of one kind, and what they can turn red.
struct Place {
    /// How their paths begin.
    within: &'static [&'static str],
    asks: &'static [Asks],
}

/// What a landing asks for a [`Place`].
enum Asks {
    /// The rows that begin with each of these words: the landing's, or where it has none, the cycle's.
    Rows(&'static [&'static str]),
    /// This row, of these crates, files or families alone.
    Part(&'static str, &'static [&'static str]),
}

/// The crates whose mistakes the program's own tests see, those of `slean-cli`, and theirs don't. (Dec 29, 2026: `slean-olean-abi` was missing, and
/// perf-corpus-lake's test of an import that others helped, which is slean-cli's, would not have run at a landing that changes the reader alone.)
const IN_THE_PROGRAM: [&str; 7] = [
    "lean-obj",
    "slean-ir",
    "slean-lean",
    "slean-olean",
    "slean-olean-abi",
    "slean-reuse",
    "slean-rt-core",
];

/// spec 004 FR79: the checks that a landing waits for whose commits change `files`, each with its lane and seconds: those of the files' places, or
/// the whole list where one is in no place; the tests of each crate that they change, and the proofs, of those that are still there (`is_there`).
/// Documentation asks for none.
fn of_a_landing<'a>(
    files: impl Iterator<Item = &'a str>,
    is_there: impl Fn(&str) -> bool,
) -> Vec<(Lane, String, u64)> {
    let (mut whole, mut parts) = (BTreeSet::new(), BTreeMap::<&str, BTreeSet<&str>>::new());
    for file in files.filter(|f| !crate::commits::is_doc_path(f)) {
        let (own, path) = match file.split('/').collect::<Vec<_>>()[..] {
            // (another project's, as it is, with a manifest that cargo finds beside its own copy of it: slean-ir's tests are its test here)
            ["crates", "regalloc2", ..] => (Some((CRATE_TESTS, "slean-ir")), String::new()),
            [root @ ("engines" | "ports" | "crates"), krate, _, ..] => {
                let manifest = format!("{root}/{krate}/Cargo.toml");
                (Some((CRATE_TESTS, krate)), manifest)
            }
            ["proofs", proof, ..] => {
                let proof = &file[..7 + proof.len()];
                (Some((PROOF_CHECK, proof)), proof.to_string())
            }
            _ => (None, String::new()),
        };
        // (what a commit deletes has no tests any more, and what it renames has them under its new name)
        if let Some((row, of)) = own.filter(|_| path.is_empty() || is_there(&path)) {
            let of_it = parts.entry(row).or_default();
            of_it.insert(of);
            if IN_THE_PROGRAM.contains(&of) {
                of_it.insert("slean-cli");
            }
        }
        let is_in = |within: &[&str]| within.iter().any(|w| file.starts_with(w));
        let asks = match CAN_TURN_RED.iter().find(|p| is_in(p.within)) {
            Some(place) => place.asks,
            None => {
                whole.extend(rows(|when| when == Merge).map(|(_, row, _)| row));
                parts.entry(CRATE_TESTS).or_default().insert("xtask");
                if is_in(KERNEL) { OF_THE_KERNEL } else { &[] }
            }
        };
        for asks in asks {
            match asks {
                Asks::Rows(first) => whole.extend(first.iter().flat_map(|f| of_words(f))),
                Asks::Part(row, of) => parts.entry(row).or_default().extend(*of),
            }
        }
    }
    let asked = rows(|_| true).filter(|(_, row, _)| whole.contains(row));
    let mut asked: Vec<_> = asked
        .map(|(lane, row, _)| (lane, row.to_string(), seconds(row)))
        .collect();
    for (row, of) in parts {
        let of: Vec<&str> = of.into_iter().collect();
        let most = if row == CRATE_TESTS { CRATES } else { of.len() };
        let several = of.len().div_ceil(most);
        let is_it =
            |(_, listed, _): &(Lane, &str, u64)| row.starts_with(listed) || listed.starts_with(row);
        let whole = rows(|_| true).find(is_it);
        let lane = whole.map_or(Code, |(lane, ..)| lane);
        for i in 0..several {
            let own: Vec<&str> = of.iter().skip(i).step_by(several).copied().collect();
            asked.push((lane, format!("{row} {}", own.join(" ")), seconds(row)));
        }
    }
    asked
}

/// How long `row` takes in a landing, by the line of [`SECONDS`] that has most of its words.
fn seconds(row: &str) -> u64 {
    let of = SECONDS.iter().filter(|(first, _)| begins(row, first));
    let own = of.max_by_key(|(first, _)| first.len());
    own.map_or(AT_MOST, |(_, s)| *s)
}

/// How many machines `rows` need to be through in less than [`AT_MOST`] seconds: [`MACHINES`], or as many more as the tests of the crates ask for. (Dec 28:
/// 19 crates came to 370 s on four, and to 265 on six.) Where no number is enough, a check takes too long by itself, and it's [`MACHINES`].
fn machines_for(rows: &[(Lane, String, u64)]) -> usize {
    let is_enough = |n: &usize| planned(rows, *n).iter().all(|(secs, _)| *secs < AT_MOST);
    let most = MACHINES + rows.len();
    (MACHINES..=most).find(is_enough).unwrap_or(MACHINES)
}

/// `rows` on `n` machines, as `--part` deals a landing's: each machine's, with the seconds that it takes by the clock, its lanes side by side. The
/// longest first, each goes to where it lets the clock go on least, and of several such to the one that has the least to do.
fn planned(rows: &[(Lane, String, u64)], n: usize) -> Vec<(u64, Vec<&str>)> {
    let mut machines: Vec<([u64; 4], Vec<&str>)> = vec![Default::default(); n];
    let mut order: Vec<_> = rows.iter().collect();
    order.sort_by_key(|(_, _, secs)| std::cmp::Reverse(*secs));
    for (lane, row, secs) in order {
        let with = |(lanes, _): &([u64; 4], Vec<&str>)| {
            let mut lanes = *lanes;
            lanes[*lane as usize] += secs;
            (lanes.into_iter().max(), lanes.iter().sum::<u64>())
        };
        if let Some((lanes, own)) = machines.iter_mut().min_by_key(|m| with(m)) {
            lanes[*lane as usize] += secs;
            own.push(row);
        }
    }
    let clock = |lanes: [u64; 4]| READY + lanes.into_iter().max().unwrap_or(0);
    machines
        .into_iter()
        .map(|(l, rows)| (clock(l), rows))
        .collect()
}

/// The rows that begin with the words `first`: the landing's, or where it has none, the cycle's.
fn of_words(first: &str) -> Vec<&'static str> {
    let of = |of: When| {
        let all = rows(move |when| when == of).map(|(_, row, _)| row);
        all.filter(|row| begins(row, first)).collect::<Vec<_>>()
    };
    let landing = of(Merge);
    if landing.is_empty() {
        of(Cycle)
    } else {
        landing
    }
}

/// spec 004 FR1: when `check`, some words of a line of the table, is asked of a commit that changes `files` once `pre-push` had no time for it: before it lands, or on `main` once it
/// has. None where nobody asks it. (`is_there`: whether a file is still one of the commit's.)
pub(crate) fn asked_after(
    check: &str,
    files: &[&str],
    is_there: impl Fn(&str) -> bool,
) -> Option<When> {
    let has = |row: &str| {
        let mut words = check.split(' ');
        words.all(|word| row.split(' ').any(|w| w == word))
    };
    let landing = of_a_landing(files.iter().copied(), is_there);
    if landing.iter().any(|(_, row, _)| has(row)) {
        return Some(Merge);
    }
    // (`main` has one line for all crates, and one for all proofs)
    let mut all = rows(|when| matches!(when, Merge | Cycle));
    let is_asked = all.any(|(_, row, _)| has(row) || begins(check, row));
    is_asked.then_some(Cycle)
}

/// Whether `row` begins with the words `first`.
fn begins(row: &str, first: &str) -> bool {
    let rest = row.strip_prefix(first);
    rest.is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
}

/// The full check's rows of which `when` holds, with their lanes and minutes.
fn rows(when: impl Fn(When) -> bool) -> impl Iterator<Item = (Lane, &'static str, u64)> {
    TABLE.iter().filter_map(move |(row, runs)| match runs {
        Full(lane, minutes, w) if when(*w) => Some((*lane, *row, *minutes)),
        _ => None,
    })
}

/// The text that `e` is, if it's one.
fn text_of(e: &syn::Expr) -> Option<String> {
    match e {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(s),
            ..
        }) => Some(s.value()),
        _ => None,
    }
}

/// The name that `e` is, if it's one alone.
fn word_of(e: &syn::Expr) -> Option<String> {
    match e {
        syn::Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

/// The rows of the table in `text`, a commit's checks.rs, each with what the table says runs it.
fn table_of(text: &str) -> Result<Vec<(String, syn::Expr)>, String> {
    use syn::{Expr, Item};
    let file = syn::parse_file(text).map_err(|e| format!("checks.rs: {e}"))?;
    let table = file.items.iter().find_map(|item| match item {
        Item::Const(c) if c.ident == "TABLE" => match &*c.expr {
            Expr::Reference(r) => Some(&*r.expr),
            _ => None,
        },
        _ => None,
    });
    let Some(Expr::Array(table)) = table else {
        return Err("checks.rs has no table that reads as one".into());
    };
    let row = |e: &Expr| match e {
        Expr::Tuple(pair) => Some((text_of(pair.elems.first()?)?, pair.elems.last()?.clone())),
        _ => None,
    };
    Ok(table.elems.iter().filter_map(row).collect())
}

/// spec 004 FR89: the checks that `text`, a commit's checks.rs, has for the cycle: as a release asks them ([`asked_of_a_release`]), and those
/// before a landing that go by random numbers, for the time that's left.
pub(crate) fn of_the_cycle(text: &str) -> Result<Vec<Row>, String> {
    use syn::{Expr, Lit};
    let row = |(row, runs): (String, Expr)| -> Option<Row> {
        let Expr::Call(runs) = runs else { return None };
        let given: Vec<&Expr> = runs.args.iter().collect();
        let (Some("Full"), [lane, Expr::Lit(minutes), when]) =
            (word_of(&runs.func).as_deref(), &given[..])
        else {
            return None;
        };
        let Lit::Int(minutes) = &minutes.lit else {
            return None;
        };
        let when = word_of(when)?;
        let name = match when.as_str() {
            "Main" => row,
            _ => asked_of_a_release(&row)?,
        };
        let round = match when.as_str() {
            "Cycle" | "Main" => true,
            "Merge" if name.contains("{seed}") => false,
            _ => return None,
        };
        Some(Row {
            build: needs_a_build(&name),
            name,
            lane: word_of(lane)?,
            minutes: minutes.base10_parse().ok()?,
            round,
        })
    };
    Ok(table_of(text)?.into_iter().filter_map(row).collect())
}

/// spec 004 FR82: a line for each row that isn't the same in all of `tables`, the checks.rs of several commits by their names: what each says
/// of it. (Dec 25: seven checks had run on one Lean version alone for four releases, and nobody knew which others a version left out.)
fn beside(tables: &[(&str, String)]) -> Result<Vec<String>, String> {
    let says = |runs: &syn::Expr| {
        let syn::Expr::Call(call) = runs else {
            return "a tool".to_string();
        };
        match (word_of(&call.func).as_deref(), call.args.last()) {
            (Some("Full"), Some(when)) => word_of(when).unwrap_or_default(),
            (Some("No"), Some(why)) => format!("not run: {}", text_of(why).unwrap_or_default()),
            _ => "a tool".to_string(),
        }
    };
    let mut rows: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (n, (at, text)) in tables.iter().enumerate() {
        for (row, runs) in table_of(text).map_err(|e| format!("{at}: {e}"))? {
            let of = rows
                .entry(row)
                .or_insert_with(|| vec!["no such row".to_string(); tables.len()]);
            of[n] = says(&runs);
        }
    }
    rows.retain(|_, of| of.iter().any(|said| *said != of[0]));
    let line = |(row, of): (&String, &Vec<String>)| {
        let mut line = format!("{row}:");
        let mut said: Vec<&String> = vec![];
        for what in of {
            if !said.contains(&what) {
                said.push(what);
                let at: Vec<&str> = (tables.iter().zip(of))
                    .filter(|(_, w)| *w == what)
                    .map(|((at, _), _)| *at)
                    .collect();
                line.push_str(&format!("\n    {}: {what}", at.join(", ")));
            }
        }
        line
    };
    Ok(rows.iter().map(line).collect())
}

/// Whether the check `row` runs on a build of slean.
pub(crate) fn needs_a_build(row: &str) -> bool {
    needs(row) != Needs::None
}

/// Whether the check `row` goes by what a release's build alone has.
pub(crate) fn needs_a_release(row: &str) -> bool {
    needs(row) == Needs::Release
}

/// spec 004 FR89: what `record`, a file that a full check wrote on the machine `by`, says of its commit: nothing where it's none, and of a
/// landing's nothing that takes a release's build. Of each check what was found last, or, of another machine's, whatever `every` run found. One that was wrong
/// with its random numbers only where somebody has looked at it by hand ([`reds::is_by_hand`]) is right, and says so: else it would be asked with these for good, and never with
/// others.
pub(crate) fn found_in(record: &[u8], by: &str, every: bool) -> Vec<(String, Said)> {
    let Ok(mut record) = serde_json::from_slice::<Record>(record) else {
        return vec![];
    };
    let last = |row: &str| record.found.get(row).and_then(|f| f.seed);
    (record.others).retain(|(row, f)| every && last(row) != f.seed);
    let counts = |row: &str| !record.landing || needs(row) != Needs::Release;
    let found = record.every().filter(|(row, _)| counts(row));
    let said = |(row, f): (&String, &Found)| {
        let is_by_hand = !f.right && reds::is_by_hand(row, f);
        let said = Said {
            ended: match f.right || is_by_hand {
                true => Ended::Right,
                false => Ended::Wrong,
            },
            text: match is_by_hand {
                true => format!("answered by hand (answered-by-hand.txt): {}", f.said),
                false => f.said.clone(),
            },
            seed: f.seed,
            by: by.to_string(),
            log: None,
        };
        (without_counting(row), said)
    };
    found.map(said).collect()
}

/// Whether `found` is right, and so nothing has to run: of the numbers `asked`, where some were given.
fn answers(found: &Found, asked: Option<u64>) -> bool {
    found.right && asked.is_none_or(|n| found.seed == Some(n))
}

/// What `--row` with `value` is told where that's no line of the table: the lines that have it in them, since each is named whole. (Dec 29, 2026: three of
/// six checks asked by the first words of their lines didn't run, and the machine went on with the other three.)
fn no_such_row(value: &str) -> String {
    let mut said = format!("full-check: no line of the table: {value}");
    let near = rows(|_| true).filter(|(_, row, _)| !value.is_empty() && row.contains(value));
    let near: Vec<&str> = near.map(|(_, row, _)| row).collect();
    if !near.is_empty() {
        said.push_str("\n  a --row is a whole line, `{seed}` and the like as they stand there. These have it in them:");
        near.iter()
            .for_each(|row| said.push_str(&format!("\n    {row}")));
    }
    said
}

/// The checks that `flags` name one by one (`--row`), each with its random numbers if they're given (`--seed`, after it).
fn named(
    flags: &[(String, Option<String>)],
) -> Result<Vec<(Lane, String, u64, Option<u64>)>, String> {
    let mut named: Vec<(Lane, String, u64, Option<u64>)> = vec![];
    for (flag, value) in flags {
        let value = value.as_deref().unwrap_or_default();
        match flag.as_str() {
            "row" => {
                let is = |(_, row, _): &(Lane, &str, u64)| {
                    *row == value || without_counting(row) == value
                };
                let (lane, _, minutes) =
                    rows(|_| true).find(is).ok_or_else(|| no_such_row(value))?;
                named.push((lane, value.to_string(), minutes, None));
            }
            "seed" => {
                let last = named
                    .last_mut()
                    .filter(|(_, row, ..)| row.contains("{seed}"));
                let last =
                    last.ok_or("full-check: --seed is of the --row before it, one that takes one")?;
                let seed = value
                    .parse()
                    .map_err(|e| format!("full-check: --seed {value}: {e}"))?;
                last.3 = Some(seed);
            }
            _ => {}
        }
    }
    let takes_one = |(_, row, ..): &&(Lane, String, u64, Option<u64>)| row.contains("{seed}");
    let has_one = |(.., seed): &(Lane, String, u64, Option<u64>)| seed.is_some();
    if let Some((_, row, ..)) = named.iter().filter(takes_one).find(|r| !has_one(r))
        && named.iter().any(has_one)
    {
        return Err(format!(
            "full-check: {row} takes a --seed, too, and has none: the numbers are those of the --row before them alone"
        ));
    }
    Ok(named)
}

/// What `full-check` reads in `args`: which checks it's asked for, and with which random numbers.
#[cfg(test)]
pub(crate) fn read_rows(args: &[String]) -> Result<Vec<(String, Option<u64>)>, String> {
    let args = crate::util::Args::parse(args.iter().cloned(), &["row", "seed"])?;
    let named = named(&args.flags)?.into_iter();
    Ok(named.map(|(_, row, _, seed)| (row, seed)).collect())
}

/// Random numbers that no run had: more than a second apart from the next run's, since `kernel-fuzz` takes the 4,000 after them, too.
pub(crate) fn new_numbers() -> u64 {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    now.map_or(1, |n| u64::try_from(n.as_micros()).unwrap_or(1))
}

/// `row` without its question of how many instructions its items took.
fn without_counting(row: &str) -> String {
    row.replace(" --costs", "")
}

/// Whether `right`, the lines of the checks that were right on a commit, have `row`, which doesn't ask how many instructions it took.
fn is_in(row: &str, right: &BTreeSet<String>) -> bool {
    right.iter().any(|r| without_counting(r) == row)
}

/// Refuses a text of `--only` for which nothing would run, which would say that all of that is right: it's in none of `lines`, the checks
/// asked, or in none that runs `without` a build of slean. (Dec 25: a check of the release's was asked without `--release`, and "0 check(s),
/// 0 WRONG" was the answer.)
fn in_no_line(only: &[&str], lines: &[&str], without: bool) -> Result<(), String> {
    for only in only {
        let mut with = lines.iter().filter(|line| line.contains(only)).peekable();
        let why = match TABLE.iter().find(|(row, _)| row.contains(only)) {
            _ if with.peek().is_some() => {
                if !without || with.any(|line| needs(line) == Needs::None) {
                    continue;
                }
                "needs a build of slean, and --without-toolchain has none".to_string()
            }
            Some((_, No(why))) => format!("isn't a check of the full check's: {why}"),
            Some((_, Full(_, _, Release))) => "is asked before a release alone: --release".into(),
            Some((_, Full(..))) => "is nothing that a landing waits for".into(),
            Some(_) => "is no check of the full check's".into(),
            None => "is in no line of the table".into(),
        };
        return Err(format!("full-check: `{only}` {why}"));
    }
    Ok(())
}

/// Whether nothing but documentation is another in `commit` than in `base`.
fn differs_in_words_alone(root: &Path, base: &str, commit: &str) -> Result<bool, String> {
    let files = changed(root, base, commit)?;
    Ok(files.lines().all(crate::commits::is_doc_path))
}

/// spec 035 FR34: `row`, a check of the full check's, as a release waits for it: whether slean's answers are right, not how fast they come.
/// So one that counts instructions beside is asked without that, as a landing's is, and one that only measures isn't asked.
fn asked_of_a_release(row: &str) -> Option<String> {
    Some(without_counting(row)).filter(|row| !counts(row) && !row.starts_with("op-bench "))
}

/// Whether what `record` says of its commit is said of the programs of `release`, a commit, too: it's that one, or has the very same files, or comes
/// after it with the same programs and is published. (Another machine's may be of a commit that this clone hasn't got.)
fn has_programs_of(root: &Path, release: &str, record: &Record) -> bool {
    let has_its_files = || files_of(root, release).is_some_and(|files| files == record.tree);
    record.commit == release
        || has_its_files()
        || same_programs(root, release, &record.commit).is_some()
            && is_published(root, &record.commit)
}

/// Whether one of origin's branches that are published has `commit`, as this clone knows them: `main`, or one whose name begins with `lean-`. (The
/// shared copy that slean's commits go through has many more, which nobody else sees; whoever publishes a release does it in a clone of GitHub.)
pub(crate) fn is_published(root: &Path, commit: &str) -> bool {
    let branches = ["main", "lean-*"].map(|b| format!("refs/remotes/origin/{b}"));
    let on = [
        "for-each-ref",
        "--count=1",
        "--contains",
        commit,
        &branches[0],
        &branches[1],
    ];
    crate::git::out(root, &on).is_ok_and(|of| !of.is_empty())
}

/// The commits that have records here, by the files' names.
fn commits_with_records(root: &Path) -> BTreeSet<String> {
    let there = std::fs::read_dir(dir(root)).into_iter().flatten().flatten();
    let there = there.filter_map(|e| Some(e.file_name().to_str()?.get(..40)?.to_string()));
    there.collect()
}

/// The files in which `above` is another commit than `commit`, where it comes after it and both make the same programs
/// ([`crate::util::is_built_with`]). A Rust source may have other tests at its end ([`without_its_tests`]): cargo leaves them out of a
/// program, and every line above them stays where it was.
pub(crate) fn same_programs(root: &Path, commit: &str, above: &str) -> Option<Vec<String>> {
    let git = |args: &[&str]| crate::git::out(root, args).ok();
    git(&["merge-base", "--is-ancestor", commit, above])?;
    // (of a file that moved, the place where it was, too)
    let files = git(&["diff", "--name-only", "--no-renames", commit, above])?;
    let files: Vec<String> = files.lines().map(str::to_string).collect();
    let has_other_tests = |file: &str| {
        // (`out` leaves out what's empty around a text, and an empty line at the beginning moves all others)
        let program = |at: &str| {
            let args = ["cat-file", "blob", &format!("{at}:{file}")];
            let text = Command::new("git").args(args).current_dir(root).output();
            let text = String::from_utf8(text.ok().filter(|o| o.status.success())?.stdout).ok()?;
            without_its_tests(&text).map(str::to_string)
        };
        let was = program(commit);
        file.ends_with(".rs") && was.is_some() && was == program(above)
    };
    let same = (files.iter()).all(|f| !crate::util::is_built_with(f) || has_other_tests(f));
    (above != commit && same).then_some(files)
}

/// What stands before the tests of `text`, a Rust source: a `#[cfg(test)] mod tests { … }` as its last item, by the parser, with nothing
/// behind it, a comment neither. `None` of any other source.
fn without_its_tests(text: &str) -> Option<&str> {
    let file = syn::parse_file(text).ok()?;
    let syn::Item::Mod(last) = file.items.last()? else {
        return None;
    };
    let at = syn::spanned::Spanned::span(last).byte_range();
    let is_whole = text.get(at.start..)?.starts_with("#[cfg(test)]")
        && last.ident == "tests"
        && last.content.is_some()
        && text.get(at.end..)?.trim().is_empty();
    is_whole.then(|| &text[..at.start])
}

/// spec 035 FR34: an error unless each check that a release waits for was right on `commit`, of which it's made, or on one below it from
/// which it differs in documentation alone, or in what no program is made of ([`right_below`]). A line for each that was right only on a commit above it that
/// has the same programs, and one for those that were right below it alone.
///
/// A release that has another's answers (spec 036 FR15) takes what was found of that one's commit, once nothing but its values is seen to
/// differ: but for [`OF_ITS_OWN`], which have to be right on itself.
pub(crate) fn releasable(root: &Path, commit: &str) -> Result<Vec<String>, String> {
    let lean = slean_base::lean_release::VERSION;
    let says = format!("{commit}:engines/slean-base/src/lean_release.rs");
    let says = crate::git::out(root, &["show", &says])?;
    let own = format!("pub const VERSION: &str = \"{lean}\";");
    if !says.lines().any(|l| l == own) {
        return Err(format!(
            "{} isn't of Lean {lean}: this xtask knows that version's checks alone, its own branch's knows what it waits for",
            &commit[..commit.len().min(12)]
        ));
    }
    let there = commits_with_records(root);
    let mut why = match whole(root, commit, &there, &|_| true) {
        Ok(said) => return Ok(said),
        Err(why) => why,
    };
    let is_below = |c: &&String| {
        *c != commit && crate::git::out(root, &["merge-base", "--is-ancestor", c, commit]).is_ok()
    };
    for c in there.iter().filter(is_below) {
        let Ok(said) = whole(root, c, &there, &|_| true) else {
            continue;
        };
        if differs_in_words_alone(root, c, commit)? {
            return Ok(said);
        }
        why = format!(
            "{why} (all of it was right on {}, of which more than documentation has changed)",
            &c[..12]
        );
    }
    match right_below(root, commit, &there) {
        Some(Ok(said)) => return Ok(said),
        Some(Err(below)) => why = format!("{why}\nby what was right below it: {below}"),
        None => {}
    }
    if slean_base::lean_release::ANSWERS_AS != lean {
        return as_its_twin(root, commit, &there)
            .map_err(|twin| format!("{twin} (by itself: {why})"));
    }
    Err(why)
}

/// What of a release is another than what another's answers were found of, if nothing but its values differs ([`crate::same_but_release`]):
/// what it says of itself and writes into a module's header, an export or an archive's name, the header for C code, official Lean's module
/// files, which it reads, and its Mathlib. (The archive's own checks are the release gate's, which is each release's own.)
const OF_ITS_OWN: [&str; 10] = [
    "oracle library --slean {lean}",
    "oracle mathlib-modules --strict --costs --no-latest --slean {lean}",
    "oracle slean-tests --strict --no-latest --slean {lean} --exclude .scenario",
    "export-diff",
    "crate-tests",
    "slean-format-check",
    "lake-archive-check",
    "stock-names --check --stock {stock}",
    "c-functions --check --stock {stock}",
    "new-toolchain-check --toolchain {toolchain}",
];

/// [`releasable`] of a release that has the answers of another, whose commit is one of `there`, or below one of them: that one's checks
/// were right, and [`OF_ITS_OWN`] on `commit` itself.
fn as_its_twin(root: &Path, commit: &str, there: &BTreeSet<String>) -> Result<Vec<String>, String> {
    let answers = slean_base::lean_release::ANSWERS_AS;
    let twin = crate::same_but_release::twin(root, commit, answers, there)?;
    let values = crate::same_but_release::values(root, twin, commit)?;
    let mut said = whole(root, commit, there, &|row| OF_ITS_OWN.contains(&row))?;
    said.extend(whole(root, twin, there, &|_| true)?);
    said.push(format!(
        "all others: right on {}, Lean {answers}'s, which has other values and nothing else: {}",
        &twin[..12],
        values.join("; ")
    ));
    Ok(said)
}

/// An error unless each check that a release waits for, of those that are `asked`, was right on `commit`, or on one of `there`, the commits
/// that have records, that comes after it, has the same programs and is published ([`is_published`]). A line for each that was right there alone: a
/// check's own number, list or code can be corrected above a release, and the check run again.
///
/// (Dec 28: records of commits that only the shared copy had said that nothing was missing for three versions, and `release publish` refused them, since
/// it had never heard of those commits.)
fn whole(
    root: &Path,
    commit: &str,
    there: &BTreeSet<String>,
    asked: &dyn Fn(&str) -> bool,
) -> Result<Vec<String>, String> {
    let above = |c: &String| Some((c.clone(), same_programs(root, commit, c)?));
    let (above, hidden): (Vec<_>, Vec<_>) =
        (there.iter().filter_map(above)).partition(|(c, _)| is_published(root, c));
    // (A landing's record says nothing of a release's build, but for the checks whose cost isn't asked: Mathlib's needs no such build, and
    // Lean's own tests run on the archive itself in the release gate.)
    let of = |commit: &str, landings: bool| -> Vec<(String, Found)> {
        let mut all = Record::all(root, commit);
        all.retain(|r| landings || !r.landing);
        every(&all)
    };
    let seen = |landings: bool| {
        let counted = |commits: &[&str]| -> Vec<(String, Found)> {
            let mut found: Vec<_> = commits.iter().flat_map(|c| of(c, landings)).collect();
            // (the random numbers that were wrong in a landing's record stand here, too, until any record was right with them)
            let any: Vec<_> = commits.iter().flat_map(|c| of(c, true)).collect();
            found.extend(unanswered(&any).cloned());
            found
        };
        let more = above.iter().map(|(c, _)| c.as_str());
        let commits: Vec<&str> = std::iter::once(commit).chain(more).collect();
        let (own, all) = (counted(&commits[..1]), counted(&commits));
        let right = were_right(&all);
        // (what random numbers found above the release, they found of its programs)
        let own = were_right(&own).intersection(&right).cloned().collect();
        (own, right, all)
    };
    let (full, any) = (seen(false), seen(true));
    let (mut said, mut missing) = (vec![], vec![]);
    for (_, listed, _) in rows(|when| when != Main).filter(|(_, row, _)| asked(row)) {
        let Some(row) = asked_of_a_release(listed) else {
            continue;
        };
        let landings = row != listed;
        let (own, all, found) = if landings { &any } else { &full };
        if is_in(&row, own) {
            continue;
        }
        let is_there = |(c, _): &&(String, Vec<String>)| {
            let right = of(c, landings).into_iter().filter(|(_, f)| f.right);
            is_in(&row, &right.map(|(r, _)| r).collect())
        };
        if !is_in(&row, all) {
            missing.push(match hidden.iter().find(is_there) {
                Some((c, _)) => format!(
                    "{row}: right on {} alone, which is on none of origin's published branches (`main` and `lean-*`): put it on one, or run the check again",
                    &c[..12]
                ),
                None => said_of(&row, found),
            });
            continue;
        }
        if let Some((c, files)) = above.iter().find(is_there) {
            // (each file: what could make this another question than the release's own is one of them)
            said.push(format!(
                "{row}: right on {}, which has the same programs and other files: {}",
                &c[..12],
                files.join(", ")
            ));
        }
    }
    all_right(commit, "a release waits for (`full-check`)", &missing).map(|()| said)
}

/// spec 035 FR34: whether `commit` can be released by what was right on a commit below it that makes the same programs ([`same_programs`]) and is published, with
/// what's above that one ([`whole`]), `commit` among them; `None` where no such commit has records. The programs answer there as they do here, so a check that
/// runs them counts. These have to be right on `commit` itself, or above it, whatever was right below:
/// - what a landing of the files that differ would ask ([`of_a_landing`]), a landing's record of it as well: these can turn red by the files;
/// - what takes no toolchain ([`Needs::None`]) and so looks at the sources;
/// - what a release's build was wrong with there. (Random numbers that were wrong there [`whole`] asks for.)
///
/// What no rule sees is a check that got stricter between the two, or another way to put a toolchain together: both are xtask's own code. So the last line names
/// each file that differs, and whoever publishes looks at them.
///
/// (Dec 31, 2026: two faults of the Windows archives, in how they're put together, and four checks that were wrong by what they hold themselves. All else had
/// been right for four versions, and would have been asked once more.)
fn right_below(
    root: &Path,
    commit: &str,
    there: &BTreeSet<String>,
) -> Option<Result<Vec<String>, String>> {
    let published = |c: &str| is_published(root, c);
    let below = |c: &String| Some((c.clone(), same_programs(root, c, commit)?));
    let below = there.iter().filter_map(below);
    let mut below: Vec<_> = below.filter(|(c, _)| published(c)).collect();
    // (what the nearest one lacks is said, if none has all)
    below.sort_by_key(|(_, files)| files.len());
    let above = there.iter().map(String::as_str);
    let above = above.filter(|c| same_programs(root, commit, c).is_some() && published(c));
    let here: Vec<&str> = std::iter::once(commit).chain(above).collect();
    let of = |landings: bool| {
        let mut all: Vec<Record> = here.iter().flat_map(|c| Record::all(root, c)).collect();
        all.retain(|r| landings || !r.landing);
        every(&all)
    };
    let (full, any) = (of(false), of(true));
    let (right_full, right_any) = (were_right(&full), were_right(&any));
    let is_there = |path: &str| {
        let at = format!("{commit}:{path}");
        crate::git::out(root, &["cat-file", "-e", &at]).is_ok()
    };
    let of_a_release: BTreeSet<String> = rows(|when| when != Main)
        .filter_map(|(_, row, _)| asked_of_a_release(row))
        .collect();
    let looks = of_a_release.iter().filter(|row| needs(row) == Needs::None);
    let looks: BTreeSet<String> = looks.cloned().collect();
    let was_wrong = full.iter().filter(|(_, f)| !f.right);
    let was_wrong = was_wrong.map(|(row, _)| without_counting(row));
    let still_wrong =
        was_wrong.filter(|row| of_a_release.contains(row) && !is_in(row, &right_full));
    let still_wrong: BTreeSet<String> = still_wrong.collect();
    let said = below.into_iter().map(|(c, files)| {
        let asked = of_a_landing(files.iter().map(String::as_str), is_there);
        let asked: BTreeSet<String> = asked.into_iter().map(|(_, row, _)| row).collect();
        let asked = asked.union(&looks);
        let mut missing: Vec<String> = asked
            .filter(|row| !is_in_or_in_parts(row, &right_any))
            .map(|row| said_of(row, &any))
            .collect();
        missing.extend(still_wrong.iter().map(|row| said_of(row, &full)));
        let below = &c[..12];
        let what = format!(
            "has to be right on itself for a release, whatever was right on {below}, which has the same programs"
        );
        all_right(commit, &what, &missing)?;
        let mut said = whole(root, &c, there, &|_| true)?;
        said.push(format!(
            "all others: right on {below}, which is below it, has the same programs and other files: {}",
            files.join(", ")
        ));
        Ok(said)
    });
    let mut said: Vec<Result<Vec<String>, String>> = said.collect();
    let first = said.iter().position(Result::is_ok).unwrap_or(0);
    (!said.is_empty()).then(|| said.swap_remove(first))
}

/// All that `records` say of any check.
fn every(records: &[Record]) -> Vec<(String, Found)> {
    let every = records.iter().flat_map(Record::every);
    every.map(|(row, f)| (row.clone(), f.clone())).collect()
}

/// The lines of the checks that were right, by the records of every machine: one that was wrong is right once it was right. But
/// what one machine found by random numbers another doesn't answer that had others: such a check has to have been right
/// with each seed that it was wrong with.
fn were_right(found: &[(String, Found)]) -> BTreeSet<String> {
    let stands: BTreeSet<&str> = unanswered(found).map(|(row, _)| row.as_str()).collect();
    let right = found
        .iter()
        .filter(|(row, f)| f.right && !stands.contains(row.as_str()));
    right.map(|(row, _)| row.clone()).collect()
}

/// What random numbers found that no run of the same check was right with, and that nobody has answered by hand ([`reds::is_by_hand`]).
fn unanswered(found: &[(String, Found)]) -> impl Iterator<Item = &(String, Found)> {
    let answers = |row: &str, seed: Option<u64>| {
        let of = |(r, f): &(String, Found)| r == row && f.right && f.seed == seed;
        found.iter().any(of)
    };
    found
        .iter()
        .filter(move |(row, f)| !f.right && f.seed.is_some() && !answers(row, f.seed))
        .filter(|(row, f)| !reds::is_by_hand(row, f))
}

/// Why `row` was not right.
fn said_of(row: &str, found: &[(String, Found)]) -> String {
    match found.iter().find(|(r, f)| r == row && !f.right) {
        Some((_, f)) => format!("{row}: {}", f.said),
        None => format!("{row}: it did not run"),
    }
}

fn all_right(commit: &str, what: &str, missing: &[String]) -> Result<(), String> {
    if missing.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{} is not right in {} place(s) that {what}:\n  {}",
        &commit[..commit.len().min(12)],
        missing.len(),
        missing.join("\n  ")
    ))
}

/// Where the checks find what they compare ([`TABLE`]).
struct Places {
    toolchain: PathBuf,
    stock: PathBuf,
    lean4: PathBuf,
    repl: PathBuf,
    /// The numbers of a check that was given none, and wasn't wrong with others.
    seed: u64,
    /// Those that were given, by the check's line.
    seeds: BTreeMap<String, u64>,
}

/// The builds that check memory, as a row names each, `slean`'s flag for it and the toolchain it makes.
const CHECKED: [(&str, &str, &str); 2] = [
    ("{asan}", "--asan", "target/slean-asan-toolchain/bin/lean"),
    (
        "{memcheck}",
        "--memcheck",
        "target/slean-memcheck-toolchain/bin/lean",
    ),
];

/// Builds what [`CHECKED`] has for `row`. (`slean` knows what is there already, and of which commit.)
fn checked(row: &str, root: &Path, logs: &Path, gib: u64) -> Result<(), String> {
    for (_, flag, _) in CHECKED.iter().filter(|(place, ..)| row.contains(place)) {
        let log = logs.join(format!("slean{flag}.log"));
        let failed = |e: std::io::Error| format!("{}: {e}", log.display());
        let out = std::fs::File::create(&log).map_err(failed)?;
        let own = std::env::current_exe().map_err(|e| e.to_string())?;
        let mut slean = Command::new(own);
        slean_oracle::room::give(&mut slean, gib);
        let built = slean
            .args(["slean", flag])
            .current_dir(root)
            .stderr(out.try_clone().map_err(failed)?)
            .stdout(out)
            .status()
            .map_err(failed)?;
        if !built.success() {
            return Err(format!("`xtask slean {flag}` failed: {}", log.display()));
        }
    }
    Ok(())
}

/// The community's REPL for Lean v4.37.0, which `repl diff` compares slean's with.
const REPL: (&str, &str) = (
    "https://github.com/leanprover-community/repl",
    "a82fa1a9e4bbfb669e9d2c36dab876dd0aa68b68",
);

/// [`REPL`] in `dir`, built once by stock Lean's toolchain `stock`.
fn community_repl(dir: &Path, stock: &Path, logs: &Path) -> Result<(), String> {
    slean_oracle::fetch::git_checkout(REPL.0, REPL.1, dir, logs)?;
    if dir.join(".lake/build/bin/repl").is_file() {
        return Ok(());
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::iter::once(stock.join("bin")).chain(std::env::split_paths(&path));
    let out = slean_oracle::toolchain::users_command(&stock.join("bin").join("lake"))
        .arg("build")
        .env(
            "PATH",
            std::env::join_paths(path).map_err(|e| e.to_string())?,
        )
        .current_dir(dir)
        .output()
        .map_err(|e| format!("lake build of the community's REPL: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    Err(format!(
        "stock Lean did not build the community's REPL: {}",
        slean_oracle::slean::truncate(&String::from_utf8_lossy(&out.stdout), 600)
    ))
}

impl Places {
    /// `row`'s task and arguments, each `{…}` filled in.
    fn args(&self, row: &str, seed: u64) -> Vec<String> {
        let path = |p: &Path| p.to_string_lossy().into_owned();
        row.split(' ')
            .map(|w| match CHECKED.iter().find(|(place, ..)| w == *place) {
                Some((_, _, lean)) => path(&crate::util::repo_root().join(lean)),
                None => w.to_string(),
            })
            .map(|w| {
                w.replace("{toolchain}", &path(&self.toolchain))
                    .replace("{lean}", &path(&self.toolchain.join("bin").join("lean")))
                    .replace("{stock}", &path(&self.stock))
                    .replace("{lean4}", &path(&self.lean4))
                    .replace("{repl}", &path(&self.repl))
                    .replace("{seed}", &seed.to_string())
            })
            .collect()
    }
}

/// The variable by which the full check hears of a process that crashed or ran on another toolchain, as this process has it: for one that a check
/// starts with an environment of its own (FR86).
pub(crate) fn crashes_noted() -> Option<(&'static str, std::ffi::OsString)> {
    let name = slean_oracle::toolchain::CRASHES;
    std::env::var_os(name).map(|file| (name, file))
}

/// `row` as a file's name.
pub(crate) fn file_name(row: &str) -> String {
    let word = |c: char| c.is_ascii_alphanumeric();
    let words: Vec<&str> = row.split(|c| !word(c)).filter(|w| !w.is_empty()).collect();
    words.join("-").chars().take(200).collect()
}

/// The lines left by processes that crashed ([`slean_base::crash`]), or ran on another toolchain
/// ([`slean_base::toolchain::note_another_s_module`]), but for those that `row` asks for.
fn crashes(row: &str, left: &str) -> Vec<String> {
    let asked = |line: &str| {
        ASKED_FOR
            .iter()
            .any(|(check, end)| row.starts_with(check) && line.contains(end))
    };
    left.lines()
        .filter(|l| !asked(l))
        .map(str::to_string)
        .collect()
}

/// The random numbers that `row` is asked with once more: those that it `was` wrong with, as long as nobody has answered that by hand.
fn asked_again(row: &str, was: Option<&Found>) -> Option<u64> {
    let is_open = |f: &&Found| !f.right && !reds::is_by_hand(row, f);
    was.filter(is_open).and_then(|f| f.seed)
}

/// Runs the check `row` of about `minutes`, on the processors `cpus` where only some are its own, and ends it after four
/// times that and half an hour. Its log is in `logs`. (One that goes by random numbers and `was` wrong gets the same again, until that's answered.)
fn check(
    root: &Path,
    places: &Places,
    (row, minutes): (&str, u64),
    was: Option<&Found>,
    cpus: Option<&(String, usize)>,
    logs: &Path,
) -> Found {
    let given = places.seeds.get(row).copied();
    let seed = given.or(asked_again(row, was)).unwrap_or(places.seed);
    let name = file_name(row);
    let (log, ends) = (
        logs.join(format!("{name}.log")),
        logs.join(format!("{name}.crashes")),
    );
    let _ = std::fs::remove_file(&ends);
    // (one that was wrong beside the others: what it said then stays, whatever it says alone)
    if was.is_some_and(|f| !f.right) && log.is_file() {
        let _ = std::fs::rename(&log, logs.join(format!("{name}.wrong.log")));
    }
    // (it waits here where another check, or another run on this machine, holds what it needs)
    let room = slean_oracle::room::hold(holds(row), |free| {
        println!(
            "(waits for memory: {row} holds {} GiB, and {free} are free)",
            holds(row)
        );
    });
    let (start, held) = (Instant::now(), std::cell::Cell::new(0));
    let run = || -> Result<String, String> {
        if row.contains("{repl}") {
            community_repl(&places.repl, &places.stock, logs)?;
        }
        checked(row, root, logs, room.gib)?;
        let failed = |e: std::io::Error| format!("{}: {e}", log.display());
        let out = std::fs::File::create(&log).map_err(failed)?;
        let own = std::env::current_exe().map_err(|e| e.to_string())?;
        let mut c = match cpus {
            Some((list, _)) => {
                let mut c = Command::new("taskset");
                c.args(["-c", list]).arg(own);
                c
            }
            None => Command::new(own),
        };
        if let Some((_, n)) = cpus {
            c.env("CARGO_BUILD_JOBS", n.to_string());
        }
        c.args(places.args(row, seed))
            .current_dir(root)
            .env(slean_test_env::STOCK_AT, &places.stock)
            .env("SLEAN_INTERNAL_CRASHES", &ends)
            // spec 004 FR99: this one has been asked for by its line
            .env(OF_THE_CYCLE, "1")
            // spec 004 FR71: a test that lacks what it needs fails.
            .env_remove(slean_test_env::MAY_SKIP)
            .stdin(std::process::Stdio::null())
            .stderr(out.try_clone().map_err(failed)?)
            .stdout(out);
        slean_oracle::room::give(&mut c, room.gib);
        let ended = crate::util::wait_and_weigh(&mut c, limit(minutes), &held);
        let text = String::from_utf8_lossy(&std::fs::read(&log).map_err(failed)?).into_owned();
        let last = text.lines().rev().find(|l| !l.trim().is_empty());
        let last = slean_oracle::slean::truncate(last.unwrap_or("").trim(), 200);
        if ended?.success() {
            return Ok(last);
        }
        let why = text.rfind("error: ").map(|at| text[at + 7..].trim());
        Err(slean_oracle::slean::truncate(why.unwrap_or(&last), 600))
    };
    let mut found = run();
    let left = crashes(row, &std::fs::read_to_string(&ends).unwrap_or_default());
    if let [first, ..] = &left[..] {
        let said = match &found {
            Ok(_) => "it ended well".to_string(),
            Err(why) => why.clone(),
        };
        found = Err(format!(
            "{} {CRASHED}, or ran on another toolchain, the first: {first} ({said})",
            left.len()
        ));
    }
    let log = std::fs::read(&log).unwrap_or_default();
    let cases = Cases::in_log(&String::from_utf8_lossy(&log));
    Found {
        right: found.is_ok(),
        said: found.unwrap_or_else(|why| why),
        secs: start.elapsed().as_secs(),
        gib: held.get() as f64 / slean_oracle::room::GIB as f64,
        beside: None,
        seed: row.contains("{seed}").then_some(seed),
        cases: cases.filter(|_| row.contains("{seed}")),
    }
}

/// How the full check says that a process ended in a way that nothing excuses, behind how many there were.
const CRASHED: &str = "process(es) crashed";

/// How long a check may take that takes `minutes`. (The half hour: the first run on a machine makes what the others find, stock
/// Lean's Mathlib for one.)
fn limit(minutes: u64) -> Duration {
    Duration::from_secs(60 * (4 * minutes + 30))
}

/// Those of `ran` that took more than three quarters of their time ([`limit`]), each as a line: right by now, and the next that a
/// slower machine makes wrong.
fn near_their_limits(ran: &[(&str, u64)], found: &BTreeMap<String, Found>) -> Vec<String> {
    let near = |(row, minutes): &(&str, u64)| {
        let (secs, may) = (found.get(*row)?.secs, limit(*minutes).as_secs());
        let line = format!("{row} took {} min of {}", secs / 60, may / 60);
        (4 * secs > 3 * may).then_some(line)
    };
    ran.iter().filter_map(near).collect()
}

/// `what` was found of the check `row`, as a line.
fn line(row: &str, what: &Found) -> String {
    let mut line = format!(
        "{} {:>3}:{:02} {:>5.1} GiB  {row}: {}",
        if what.right { "right" } else { "WRONG" },
        what.secs / 60,
        what.secs % 60,
        what.gib,
        what.said
    );
    if let Some(why) = &what.beside {
        line.push_str(&format!(" (alone; beside the others: {why})"));
    }
    line
}

/// Whether a process that `taskset -c cpus` starts has these processors and no others: in some containers it ends well and does nothing.
pub(crate) fn stays_on(cpus: &str) -> bool {
    let status = ["-c", cpus, "cat", "/proc/self/status"];
    let said = Command::new("taskset").args(status).output();
    said.is_ok_and(|o| has_no_others(cpus, &String::from_utf8_lossy(&o.stdout)))
}

/// Whether the processors of `cpus`, a list as `taskset` takes it (`0-7,16`, `0-8:4`), are those of the process whose `/proc/self/status` is `status`.
fn has_no_others(cpus: &str, status: &str) -> bool {
    let of = |list: &str| -> Option<BTreeSet<usize>> {
        let mut all = BTreeSet::new();
        for part in list.trim().split(',') {
            let (range, step) = part.split_once(':').unwrap_or((part, "1"));
            let (from, to) = range.split_once('-').unwrap_or((range, range));
            let [from, to, step]: [usize; 3] =
                [from.parse().ok()?, to.parse().ok()?, step.parse().ok()?];
            all.extend((from..=to).step_by(step.max(1)));
        }
        Some(all)
    };
    let its = |l: &str| l.strip_prefix("Cpus_allowed_list:").and_then(of);
    let has = status.lines().find_map(its);
    has.is_some() && has == of(cpus)
}

/// The processors of each of [`SIDE_BY_SIDE`]'s lanes, as `taskset` names them, and how many. None where it does nothing.
fn shares() -> Option<Vec<(String, usize)>> {
    let all = std::thread::available_parallelism().ok()?.get();
    if all < 48 || !stays_on("0") {
        return None;
    }
    let mut from = 0;
    let share = |(_, parts): &(Lane, usize)| {
        let to = from + all * parts / 24;
        let own = (format!("{from}-{}", to - 1), to - from);
        from = to;
        own
    };
    Some(SIDE_BY_SIDE.iter().map(share).collect())
}

/// An error unless the toolchain at `dir` is one of `root`'s sources, built as a release is built, with a core library of its
/// own.
pub(crate) fn is_a_release_s(dir: &Path, root: &Path) -> Result<(), String> {
    crate::tcb::made_of(dir, root, false)?;
    let profile = std::fs::read_to_string(dir.join("slean-profile.txt"));
    if !profile.is_ok_and(|p| p.trim() == "release") {
        return Err(format!("{} is not built as a release is", dir.display()));
    }
    Ok(())
}

/// The toolchain of the commit checked out, built as a release is built, with stock Lean and Lean's sources beside it.
fn toolchain(root: &Path) -> Result<PathBuf, String> {
    let there = root.join("target/slean-toolchain");
    if is_a_release_s(&there, root).is_err() {
        let own = std::env::current_exe().map_err(|e| e.to_string())?;
        let built = Command::new(own)
            .args(["slean", "--lto", "--library"])
            .current_dir(root)
            .status()
            .map_err(|e| format!("xtask slean --lto: {e}"))?;
        if !built.success() {
            return Err("its toolchain was not built".into());
        }
    }
    is_a_release_s(&there, root)?;
    crate::tcb::lean_sources(root)?;
    Ok(there)
}

/// spec 004 FR86: nothing that xtask starts leaves a core. Where the kernel hands one to a program (`core_pattern` begins with
/// `|`), a crashed process stands until that has read it: over a minute on a busy machine, and what waited for it was taken to
/// hang (Dec 23: `StackOverflow` and `StackOverflowTask` of Lean's tests, stock Lean's process as well as slean's). The limit
/// is 1: the kernel leaves such a program out for that alone, not for 0.
pub(crate) fn no_cores() {
    #[cfg(unix)]
    {
        use nix::sys::resource::{Resource, setrlimit};
        // (it can only be lowered, which nobody is refused)
        let _ = setrlimit(Resource::RLIMIT_CORE, 1, 1);
    }
}

/// How many files a process has open at most where nobody has said otherwise: what a login gives on Linux.
#[cfg(unix)]
const OPEN_FILES: u64 = 1024;

/// spec 004 FR98: what xtask starts has as many open files at most as a user's shell gives. (The machines that the checks run on allow two million. So nobody had seen that a `lake build` of
/// many modules at once ran out of them for users: Dec 30, 2026.) What needs more can ask for it, as it can there: the hard limit stays. `lake` does (spec 031 FR149), so what it leaves
/// open is seen by step 176 of `lake-slean-check` alone, where it can't.
pub(crate) fn few_open_files() {
    #[cfg(unix)]
    {
        use nix::sys::resource::{Resource, getrlimit, setrlimit};
        if let Ok((now, most)) = getrlimit(Resource::RLIMIT_NOFILE) {
            let _ = setrlimit(Resource::RLIMIT_NOFILE, now.min(OPEN_FILES), most);
        }
    }
}

/// How many files `lake` lets itself have open since 1.29.0 (`slean_os::allow_many_open_files`).
#[cfg(all(unix, not(target_vendor = "apple")))]
const LAKES_OPEN_FILES: u64 = 65_536;
/// (macOS takes no larger limit than this.)
#[cfg(target_vendor = "apple")]
const LAKES_OPEN_FILES: u64 = 10_240;

/// spec 004 FR98: from here on what xtask starts may have as many files open as `lake` allows itself, for a comparison by the clock with a `lake` that doesn't (1.28.0 and those before it): under a login's
/// limit that one ends without having built all, and nothing is compared. And for a slean with AddressSanitizer in it: its `lake` has nothing to raise then, and starts its programs by the C library's
/// call. By its own, `slean_os::start`, the new process leaves the marks of its functions' frames in the sanitizer's table, for the stack that it was given: it becomes another program and none of them
/// returns. Whoever frees that stack is told then of an error that is none.
pub(crate) fn many_open_files() {
    #[cfg(unix)]
    {
        use nix::sys::resource::{Resource, getrlimit, setrlimit};
        if let Ok((now, most)) = getrlimit(Resource::RLIMIT_NOFILE) {
            let many = now.max(LAKES_OPEN_FILES.min(most));
            let _ = setrlimit(Resource::RLIMIT_NOFILE, many, most);
        }
    }
}

/// spec 040 FR118: what the checks hold at most, in GiB, all of a check's processes together, on 176 processors: the first line whose text
/// is in the check's own holds for it, and a check without one holds [`LITTLE`]. Each check says at its end what it held ([`Found::gib`]).
const HOLD: [(&str, u64); 55] = [
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck",
        64,
    ),
    // (what they get, as the others: of 2 GiB for each file that runs. With the 6 GiB of a check that isn't here it was three files at
    // once, 8 minutes for what takes one)
    (
        "oracle slean-tests --strict --no-latest --slean {lean} --exclude .scenario",
        128,
    ),
    ("oracle elab-fuzz", 48),
    ("oracle match-fuzz", 128),
    ("oracle meta-fuzz", 54),
    ("oracle ir-fuzz", 22),
    ("oracle goal-fuzz", 128),
    // (twenty at once, each with what it may grow to)
    ("oracle checker-fuzz", 64),
    ("oracle soundness-corpus", 20),
    ("--filter .scenario", 180),
    ("--filter (.slean,", 130),
    ("oracle lean-tests-smoke", 130),
    (
        "oracle lean-tests --strict --no-latest --slean {lean} --slean-env SLEAN_DEBUG=recheck",
        64,
    ),
    ("oracle lean-tests --strict --costs", 48),
    ("oracle lean-tests", 8),
    ("oracle mathlib-modules", 42),
    ("oracle heartbeats", 42),
    // (one alone takes 9 with stock Lean)
    ("oracle hard-files", 60),
    ("oracle near-limits", 100),
    // (each holds the library's files twice)
    ("oracle freed", 60),
    ("oracle depths", 36),
    ("oracle options", 60),
    ("oracle edits", 20),
    ("oracle calls", 100),
    // (100 programs at once, made of one: with the 6 GiB of a check that isn't here it was three, and no end within its hour. The two below had
    // three to five files at once, and one)
    ("oracle ports", 200),
    ("mutant-fuzz", 90),
    // (sixteen of its files at once)
    ("incr-check --edits", 32),
    ("commands-check", 48),
    ("journal-check", 48),
    ("lsp-diff", 48),
    ("lsp-replay --versions --modules", 36),
    ("oracle lean-bench", 24),
    ("corpus run", 150),
    ("mathlib-edit-check", 48),
    ("small-modules-over-mathlib", 48),
    ("whole-mathlib", 48),
    // (which compiles and links: 12 in a run on 176 processors, sampled over its last two minutes)
    ("crate-tests --alone", 26),
    // (with 32 tests of a program at a time: 130 where slean-cli's, slean-kernel-lean's and slean-rt-core's come together, whose stacks run over by a gigabyte each)
    ("crate-tests", 130),
    ("lake-slean-check", 62),
    ("compiler-diff", 26),
    ("lake-tests-check", 22),
    ("other-systems", 16),
    ("release every-platform", 60),
    ("rt-tests", 16),
    ("import-plans", 100),
    ("edit-plans", 37),
    // (what they get, half a GiB for each that runs: 80 at a time held 27 and 35. With the 6 GiB of a check that isn't here it was three cases and one plan
    // at once, and no end within the time of either)
    ("skip-cases", 44),
    ("skip-plans", 44),
    ("kernel-exports", 16),
    ("canary", 24),
    ("lake-cdn-check", 10),
    ("lake-repeats", 10),
    ("abi-verify", 8),
    ("lints", 8),
    // (fifteen files at once)
    ("elab-smoke", 24),
];

/// What a check holds that has no line in [`HOLD`], in GiB.
const LITTLE: u64 = 6;

/// What a build of slean holds that a check asks for ([`CHECKED`]), in GiB.
const BUILD: u64 = 26;

/// What the check `row` holds at most, in GiB.
fn holds(row: &str) -> u64 {
    let of = HOLD.iter().find(|(text, _)| row.contains(text));
    let build = CHECKED.iter().any(|(place, ..)| row.contains(place));
    let build = if build { BUILD } else { 0 };
    of.map_or(LITTLE, |(_, gib)| *gib).max(build)
}

/// Which build of slean a check needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Needs {
    /// None: it looks at sources, or compiles what it looks at.
    None,
    /// Any, the quickest too, with a core library that another compiler made (`xtask slean`).
    Any,
    /// One built as a release is, with a core library of its own.
    Release,
}

/// The checks that need none.
const WITHOUT: [&str; 22] = [
    "oracle ir-ownership",
    "oracle registers",
    "spec-check",
    "unsafe-report",
    "byname-check",
    "env-check",
    "concurrency-check",
    "lossy-check",
    "import-doors",
    "one-answer",
    "global-state",
    "abi-verify",
    "lints",
    "other-systems",
    "release every-platform",
    "alloc-stress",
    "rt-tests",
    "proof-check --lean",
    "proof-check --ties",
    "grammar-gen",
    "stock-names",
    "c-functions",
];

/// The checks that go by what a release's build alone has: its time and instructions ([`counts`]), its own core library, how a
/// process of it ends (it can't unwind), how deep its stack is and what it counts as heartbeats.
const AS_RELEASED: [&str; 17] = [
    "elab-smoke",
    "op-bench",
    "small-modules-over-mathlib",
    "whole-mathlib",
    "oracle lean-tests",
    "oracle library",
    "oracle heartbeats",
    "oracle growth",
    "oracle hard-files",
    "oracle near-limits",
    "compiler-diff",
    "determinism",
    "own-files-check",
    "slean-format-check",
    "errors-alone",
    "session-stress",
    "aot-bench",
];

fn needs(row: &str) -> Needs {
    let of = |names: &[&str]| {
        let is = |n: &&str| row.strip_prefix(n).is_some_and(|r| !r.starts_with('-'));
        names.iter().any(|n| is(&n))
    };
    match () {
        () if of(&WITHOUT) => Needs::None,
        () if counts(row) || of(&AS_RELEASED) => Needs::Release,
        () => Needs::Any,
    }
}

/// What `row` says of itself when it goes by counted instructions, which `perf` doesn't count on every machine.
pub(crate) fn counts(row: &str) -> bool {
    let measures = ["startup", "perf "];
    row.contains(" --costs") || measures.iter().any(|m| row.starts_with(m))
}

/// The rows of one lane, each with its minutes, that part `k` of `n` runs (`--part`), in their order: the longest first, each goes to
/// the part that has the fewest minutes so far, and what goes by counted instructions to the first, whose machine has
/// to count them. (By lanes: two checks of one lane can share a directory, and never run at once.)
fn dealt<'a>(rows: Vec<(&'a str, u64)>, (k, n): (usize, usize)) -> Vec<(&'a str, u64)> {
    let mut minutes = vec![0; n];
    let mut order = rows.clone();
    order.sort_by_key(|(row, m)| (!counts(row), std::cmp::Reverse(*m)));
    let mut own = BTreeSet::new();
    for (row, m) in order {
        let least = (0..n).min_by_key(|p| minutes[*p]).unwrap_or(0);
        let to = if counts(row) { 0 } else { least };
        minutes[to] += m;
        if to + 1 == k {
            own.insert(row);
        }
    }
    rows.into_iter()
        .filter(|(row, _)| own.contains(row))
        .collect()
}

/// `--part`'s K/N.
fn part_named(text: &str) -> Result<(usize, usize), String> {
    let of = |(k, n): (&str, &str)| Some((k.parse().ok()?, n.parse().ok()?));
    let part = text.split_once('/').and_then(of);
    part.filter(|(k, n)| (1..=*n).contains(k))
        .ok_or_else(|| format!("--part {text}: K/N, K from 1 to N\n{USAGE}"))
}

/// spec 004 FR99: the checks of the table that people and agents have started before they gave a commit on, though each alone takes longer than a landing may: by the first words of the
/// task and its arguments. `main` is asked all of them, all the time (`cargo xtask cycle`), and what one of them turns red comes out.
const BIG: [&str; 6] = [
    "oracle mathlib-modules",
    "mathlib-edit-check",
    "whole-mathlib",
    "kernel-exports",
    "corpus run",
    "crate-tests",
];

/// What says that whoever starts one of the [`BIG`] checks is the cycle, or repairs what it found; `--cycle` says the same.
const OF_THE_CYCLE: &str = "SLEAN_CYCLE";

/// Whether this process was started by `main`'s own run, or by somebody who says that it's as good as one.
pub(crate) fn is_of_the_cycle() -> bool {
    std::env::var_os(OF_THE_CYCLE).is_some_and(|v| v == "1")
}

/// spec 004 FR99: why `task` isn't started with `args` before a landing: it's all of the full check, or one of the [`BIG`] checks, whole. None where it's a part that somebody names.
/// (The coordinator for vjeux, Dec 30, 2026, after a file format that was written took hours to land: agents ran what the cycle runs, over all of Mathlib, one after the other, before
/// they gave a commit on. AGENTS.md had asked them to.)
pub(crate) fn too_big(task: &str, args: &[String]) -> Option<String> {
    let is_named = |by: &[&str]| {
        let mut flags = args.iter().map(|a| a.split('=').next().unwrap_or(a));
        flags.any(|a| by.contains(&a))
    };
    if is_named(&["--list", "--help", "-h"]) {
        return None;
    }
    let instead = match task {
        "full-check" if is_named(&["--landing", "--row", "--only", "--beside"]) => return None,
        "full-check" => {
            "`--landing --on main` is what a landing waits for, `--row LINE` one check of the table, `--only TEXT` some of them"
        }
        "crate-tests" if args.iter().any(|a| !a.starts_with('-')) => return None,
        "crate-tests" => "`crate-tests CRATE...` asks the crates that a commit changes",
        _ => {
            let of_words = std::iter::once(task).chain(args.iter().map(String::as_str));
            let first = of_words.take(2).collect::<Vec<_>>().join(" ");
            let is_big = BIG.iter().any(|big| *big == task || *big == first);
            if !is_big || is_named(&["--filter", "--canary", "--manifest"]) {
                return None;
            }
            match task {
                "oracle" => {
                    "`--canary` asks the modules of Mathlib that have found something, `--filter MODULE` those that you name"
                }
                _ => "`full-check --landing --on main` is what a landing waits for",
            }
        }
    };
    Some(format!(
        "{task}: `main` is asked this all the time, and no commit waits for it (spec 004 FR99). {instead}. With --cycle (or {OF_THE_CYCLE}=1) it runs all the same: to see again what the \
         cycle found, or before a release"
    ))
}

/// `cargo xtask full-check`.
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let values = ["on", "only", "part", "toolchain", "row", "seed", "beside"];
    let args = crate::util::Args::parse(args, &values)?;
    args.check(&[
        "landing",
        "on",
        "release",
        "only",
        "row",
        "seed",
        "part",
        "alone",
        "again",
        "list",
        "beside",
        "toolchain",
        "without-toolchain",
        "cycle",
    ])?;
    let without = args.has("without-toolchain");
    let only: Vec<&str> = args
        .flags
        .iter()
        .filter(|(f, _)| f == "only")
        .filter_map(|(_, v)| v.as_deref())
        .collect();
    let part = args.value("part").map(part_named).transpose()?;
    let (release, landing) = (args.has("release"), args.has("landing"));
    if landing && release {
        return Err(format!(
            "full-check: a landing waits for no release's checks\n{USAGE}"
        ));
    }
    let root = crate::util::repo_root();
    let others = args.flags.iter().filter(|(f, _)| f == "beside");
    let others: Vec<&str> = others.filter_map(|(_, at)| at.as_deref()).collect();
    if !others.is_empty() {
        let of = |at: &str| crate::git::out(&root, &["show", &format!("{at}:xtask/src/checks.rs")]);
        let mut tables = vec![("here", include_str!("checks.rs").to_string())];
        for at in others {
            tables.push((at, of(at)?));
        }
        beside(&tables)?.iter().for_each(|line| println!("{line}"));
        return Ok(());
    }
    let named = named(&args.flags)?;
    let on = args.value("on");
    if on.is_some() != (landing && named.is_empty()) {
        return Err(format!(
            "full-check: --landing goes by what the commits change: --on says which branch they land on, and goes with it alone\n{USAGE}"
        ));
    }
    let of_these = |on| {
        // (another list than the one that `land` asks for: of commits that aren't on the branch, or that are no part of the landing)
        let git = |args: &[&str]| crate::git::out(&root, args);
        if git(&["merge-base", "--is-ancestor", on, "HEAD"]).is_err() {
            return Err(format!(
                "full-check: the commit checked out doesn't stand on {on}"
            ));
        }
        let there = |path: &str| root.join(path).exists();
        changed(&root, on, "HEAD").map(|files| of_a_landing(files.lines(), there))
    };
    let landings = on.map(of_these).transpose()?;
    let asked_for = |when| match when {
        Merge => true,
        Cycle => !landing,
        Main => !landing && !release,
        Release => release,
    };
    let rows: Vec<(Lane, &str, u64)> = match (&landings, &named[..]) {
        (Some(landings), _) => landings
            .iter()
            .map(|(l, row, secs)| (*l, row.as_str(), secs.div_ceil(60)))
            .collect(),
        (None, []) => rows(asked_for).collect(),
        (None, named) => named
            .iter()
            .map(|(l, row, m, _)| (*l, row.as_str(), *m))
            .collect(),
    };
    let lines: Vec<&str> = rows.iter().map(|(_, row, _)| *row).collect();
    in_no_line(&only, &lines, without)?;
    if let Some(landings) = landings.as_ref().filter(|_| args.has("list")) {
        let n = machines_for(landings);
        for (i, (secs, rows)) in planned(landings, n).iter().enumerate() {
            println!(
                "machine {} of {n}, {secs} s:\n  {}",
                i + 1,
                rows.join("\n  ")
            );
        }
        return Ok(());
    }
    let of = |lane: Lane| -> Vec<(&str, u64)> {
        let mut of = Vec::new();
        for (l, row, minutes) in &rows {
            if *l == lane {
                of.push((*row, *minutes));
            }
        }
        match (part, &landings) {
            (Some((k, n)), Some(landings)) => {
                let own = &planned(landings, n)[k - 1].1;
                of.retain(|(row, _)| own.contains(row));
            }
            (Some(part), None) => of = dealt(of, part),
            (None, _) => {}
        }
        of.retain(|(row, _)| only.is_empty() || only.iter().any(|o| row.contains(o)));
        of.retain(|(row, _)| !without || needs(row) == Needs::None);
        of
    };
    let all = [Lean, Lake, Code, Alone].into_iter().flat_map(of);
    let all: BTreeSet<&str> = all.map(|(row, _)| row).collect();
    let asked = |row: &str| all.contains(row);
    if args.has("list") {
        for lane in [Lean, Lake, Code, Alone] {
            for (row, minutes) in of(lane) {
                let build = match needs(row) {
                    Needs::None => "no build",
                    Needs::Any => "any build",
                    Needs::Release => "a release's build",
                };
                println!("{lane:?}, {build}, about {minutes} min: {row}");
            }
        }
        return Ok(());
    }
    let git = |args: &[&str]| crate::git::out(&root, args);
    if !git(&["status", "--porcelain", "--untracked-files=no"])?.is_empty() {
        return Err(
            "full-check: uncommitted changes to tracked files: what is checked is a commit".into(),
        );
    }
    let beside = git(&["status", "--porcelain", "--untracked-files=all"])?;
    if let [first, ..] = crate::prepush::untracked_sources(&beside)[..] {
        return Err(format!(
            "full-check: {first} is no part of the commit, and is built with it if a module names it"
        ));
    }
    let counting: Vec<&str> = [Lean, Lake, Code, Alone]
        .into_iter()
        .flat_map(of)
        .map(|(row, _)| row)
        .filter(|row| counts(row))
        .collect();
    if !counting.is_empty() && !slean_oracle::process::perf_here() {
        return Err(format!(
            "full-check: `perf stat -e instructions:u` counts nothing on this machine, and {} check(s) go by that: {}. \
             It takes another machine, or --only without these",
            counting.len(),
            counting.join("; ")
        ));
    }
    let commit = git(&["rev-parse", "HEAD"])?;
    let logs = dir(&root).join(&commit);
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let mut record = Record::read(&root, &commit, landing);
    if args.has("again") {
        // (what random numbers found stays until it's right with the same ones)
        let stays = |f: &Found| !f.right && f.seed.is_some();
        record.found.retain(|row, f| !asked(row) || stays(f));
        record.others.retain(|(row, f)| !asked(row) || stays(f));
    }
    let start = Instant::now();
    println!("full-check of {commit}, Lean {}", record.lean);
    // (those of another version answer with that one's tests: spec 004 FR90)
    let sources = || crate::tcb::lean_sources(&root).map_err(|e| format!("full-check: {e}"));
    if !without {
        record.sources = Some(sources()?);
    }
    let given = args.value("toolchain").map(Path::new);
    let fits = |dir: &Path| match landing {
        // (what the commit's own compiler makes of Lean's library is the cycle's to see: it takes minutes to build)
        true => crate::tcb::made_of(dir, &root, true),
        false => is_a_release_s(dir, &root),
    };
    let toolchain = match (without, landing) {
        (true, _) => Ok(root.join("target/slean-toolchain")),
        (false, landing) => {
            crate::tcb::bring_toolchain(&root, given, &fits).and_then(|()| match landing {
                true => crate::tcb::toolchain(&root, true),
                false => toolchain(&root),
            })
        }
    };
    let toolchain = toolchain.map_err(|e| format!("full-check: {e}"))?;
    // (without one, somebody may be building it meanwhile)
    let files = (!without).then(|| crate::tcb::Files::of(&toolchain));
    forget_earlier_slean(Cache::dir)?;
    let work = crate::oracle::work_dir(None);
    let places = Places {
        toolchain,
        stock: crate::util::lean_sysroot()?.into(),
        lean4: root.join("target/lean4"),
        repl: work.join("src").join("repl"),
        seed: new_numbers(),
        seeds: named
            .iter()
            .filter_map(|(_, row, _, seed)| Some((row.clone(), (*seed)?)))
            .collect(),
    };
    let record = Mutex::new(record);
    let was = |row: &str| {
        let record = record.lock().unwrap();
        record.of(row, places.seeds.get(row).copied()).cloned()
    };
    let answers = |row: &str, f: &Found| answers(f, places.seeds.get(row).copied());
    let tell = |row: &str, found: Found| -> Result<(), String> {
        if let Some(Err(changed)) = files.as_ref().map(crate::tcb::Files::are_the_same) {
            return Err(format!(
                "full-check: {row}, or a check beside it: {changed}. No check counts that ran after that"
            ));
        }
        if !without {
            sources()
                .map_err(|e| format!("{e}. It wasn't so before {row}, which doesn't count"))?;
        }
        println!("{}", line(row, &found));
        let mut record = record.lock().unwrap();
        record.put(row, found);
        record.write(&root)
    };
    let shares = shares();
    if shares.is_none() {
        println!(
            "(the lanes share this machine's processors: it has few, or `taskset` does nothing on it. A check that's wrong beside the others may be so for that.)"
        );
    }
    let by_itself = args.has("alone");
    let beside = slean_base::sync::scope(|s| {
        let lanes: Vec<_> = SIDE_BY_SIDE
            .iter()
            .enumerate()
            .map(|(i, (lane, _))| {
                let rows = if by_itself { vec![] } else { of(*lane) };
                let cpus = shares.as_ref().map(|s| &s[i]);
                let (places, logs, was, tell, root) = (&places, &logs, &was, &tell, &root);
                s.spawn(move || {
                    for row in rows {
                        let before = was(row.0);
                        if !before.as_ref().is_some_and(|f| answers(row.0, f)) {
                            let before = before.as_ref();
                            tell(row.0, check(root, places, row, before, cpus, logs))?;
                        }
                    }
                    Ok::<(), String>(())
                })
            })
            .collect();
        lanes
            .into_iter()
            .try_for_each(|l| l.join().map_err(|_| "a lane panicked".to_string())?)
    });
    // What was wrong beside the others, once more alone, and what measures.
    let alone = || {
        for lane in [Lean, Lake, Code, Alone] {
            for row in of(lane) {
                let before = was(row.0);
                if before.as_ref().is_some_and(|f| answers(row.0, f)) {
                    continue;
                }
                let mut found = check(&root, &places, row, before.as_ref(), None, &logs);
                found.beside = before
                    .filter(|_| lane != Alone && found.right)
                    .map(|f| f.said);
                tell(row.0, found)?;
            }
        }
        Ok(())
    };
    let all = beside.and_then(|()| alone());
    // (no check runs on it any more)
    let aside = files.as_ref().map(crate::tcb::Files::put_aside_if_changed);
    all?;
    aside.transpose()?;
    let record = record.into_inner().unwrap();
    let ran: Vec<(&str, u64)> = [Lean, Lake, Code, Alone].into_iter().flat_map(of).collect();
    let wrong: Vec<String> = ran
        .iter()
        .filter_map(|(row, _)| Some((row, record.found.get(*row)?)))
        .filter(|(_, f)| !f.right)
        .map(|(row, f)| line(row, f))
        .collect();
    let left = |runs: &Runs| match runs {
        No(why) => Some(why.to_string()),
        Full(_, _, Release) if !release => Some("before a release (--release)".to_string()),
        _ => None,
    };
    if landing {
        let every = TABLE.iter().filter(|(_, runs)| matches!(runs, Full(..)));
        println!(
            "(a landing waits for {} of the full check's {} checks here: the others run on `main`)",
            rows.len(),
            every.count()
        );
    }
    let mut others = 0;
    for (row, runs) in TABLE.iter().filter(|_| !landing) {
        if let Some(why) = left(runs) {
            println!("not run: {row}: {why}");
        } else if matches!(runs, Full(..)) && !asked(row) {
            others += 1;
        }
    }
    if others > 0 {
        println!("not run: {others} others, by --only, --part or --without-toolchain");
    }
    for near in near_their_limits(&ran, &record.found) {
        println!("near its limit: {near}");
    }
    println!(
        "full-check of {commit}: {} check(s) in {} min, {} right, {} WRONG",
        ran.len(),
        start.elapsed().as_secs() / 60,
        ran.len() - wrong.len(),
        wrong.len()
    );
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!("full-check: wrong:\n{}", wrong.join("\n")))
}

/// spec 004 FR81: the checks start without what an earlier slean concluded: removes what slean keeps for its user ([`Cache`])
/// but the cores, each its own compiler's, and the locks of who builds here now. What xtask keeps beside them stays.
fn forget_earlier_slean(dir: impl Fn(Cache) -> Option<PathBuf>) -> Result<(), String> {
    let concluded = |c: &Cache| !matches!(c, Cache::DevCores | Cache::Lanes);
    for cache in Cache::ALL.into_iter().filter(concluded) {
        match dir(cache).map(std::fs::remove_dir_all) {
            Some(Err(e)) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("slean's {}: {e}", cache.name()));
            }
            _ => {}
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Each task of xtask's with the function that runs it, as main.rs has them.
    fn dispatched() -> BTreeMap<&'static str, &'static str> {
        let arm = |l: &'static str| l.trim().strip_prefix("Some(\"")?.split_once("\") => ");
        include_str!("main.rs").lines().filter_map(arm).collect()
    }

    /// spec 040 FR69: a pin is asked after, not believed: a process has the processors that `taskset` was given or it hasn't, whichever way the list says it.
    #[test]
    fn a_pin_that_does_nothing_is_seen() {
        let status =
            |cpus: &str| format!("Name:\tcat\nCpus_allowed:\tff\nCpus_allowed_list:\t{cpus}\n");
        for (asked, has) in [
            ("0", "0"),
            ("0-7", "0-7"),
            ("0,2,4", "0,2,4"),
            ("0-3,4-7", "0-7"),
            ("0-8:4", "0,4,8"),
        ] {
            assert!(has_no_others(asked, &status(has)), "{asked} {has}");
        }
        for (asked, has) in [
            ("0-7", "0-175"),
            ("0", "0-1"),
            ("0-7", "0-6"),
            ("all", "0-7"),
            ("0-7", ""),
        ] {
            assert!(!has_no_others(asked, &status(has)), "{asked} {has}");
        }
        assert!(!has_no_others("0", ""), "nothing was started");
    }

    /// spec 004 FR89: the cycle's checks are read off a commit's own checks.rs: of this one all that the table has for `main`, those that measure
    /// aside, and what goes by random numbers before a landing; an entry that the table has in another form isn't taken for one.
    #[test]
    fn the_cycles_checks_are_read_off_the_table() {
        let read = of_the_cycle(include_str!("checks.rs")).unwrap();
        let measures = |row: &&str| counts(&without_counting(row));
        let of_main = rows(|w| matches!(w, Cycle | Main));
        let of_main: Vec<&str> = of_main.map(|(_, row, _)| row).collect();
        let expected: BTreeSet<String> = (of_main.iter())
            .filter(|row| !measures(row))
            .map(|row| without_counting(row))
            .collect();
        let round = read.iter().filter(|r| r.round);
        let round: BTreeSet<String> = round.map(|r| r.name.clone()).collect();
        assert_eq!(round, expected);
        assert!(round.len() > 40, "{}", round.len());
        let more: BTreeSet<&str> = (read.iter().filter(|r| !r.round))
            .map(|r| r.name.split(" --").next().unwrap())
            .collect();
        let random = ["oracle elab-fuzz", "oracle ir-fuzz", "oracle meta-fuzz"];
        assert_eq!(more, BTreeSet::from(random));
        let edits = read
            .iter()
            .find(|r| r.name.starts_with("mathlib-edit-check"));
        let edits = edits.map(|r| (r.lane.as_str(), r.minutes, r.build));
        assert_eq!(edits, Some(("Lean", 23, true)));
        assert!(
            !read
                .iter()
                .find(|r| r.name == "oracle ir-ownership")
                .unwrap()
                .build
        );
        let other = r#"const TABLE: Table = &[("a", Full(Lean, 2, Cycle)), ("b", In("x.rs")), ("c \
            --costs", Full(Lake, 3, Cycle)), ("startup", Full(Alone, 1, Cycle)), ("d", Full(Code, 1, Merge))];"#;
        let names: Vec<String> = (of_the_cycle(other).unwrap().into_iter())
            .map(|r| r.name)
            .collect();
        assert_eq!(names, ["a", "c"]);
        assert!(of_the_cycle("const TABLE: u8 = 1;").is_err());
        assert!(of_the_cycle("const TABLE").is_err());
    }

    /// spec 004 FR82: what one commit's table says of a row and another's doesn't is named, with each one's words.
    #[test]
    fn what_another_commit_checks_otherwise_is_named() {
        let table =
            |rows: &str| format!("const TABLE: Table = &[(\"a\", Full(Lean, 2, Cycle)), {rows}];");
        let tables = [
            (
                "here",
                table(r#"("b", Full(Lake, 1, Release)), ("c", Tool)"#),
            ),
            ("lean-1", table(r#"("b", No("it has none")), ("c", Tool)"#)),
            (
                "lean-2",
                table(r#"("b", Full(Lake, 9, Release)), ("d", In("x.rs"))"#),
            ),
        ];
        let said = super::beside(&tables).unwrap();
        let expected = [
            "b:\n    here, lean-2: Release\n    lean-1: not run: it has none",
            "c:\n    here, lean-1: a tool\n    lean-2: no such row",
            "d:\n    here, lean-1: no such row\n    lean-2: a tool",
        ];
        assert_eq!(said, expected);
        assert!(super::beside(&tables[..1]).unwrap().is_empty());
        let none = [("here", "const A: u8 = 1;".to_string())];
        assert!(super::beside(&none).unwrap_err().starts_with("here: "));
    }

    /// spec 004 FR82, FR89: `--row` is one line of the table, `--seed` the numbers of the one before it.
    #[test]
    fn a_line_of_the_table_is_asked_by_itself() {
        let ask = |words: &str| {
            let words = words.split('|').map(str::to_string);
            named(
                &crate::util::Args::parse(words, &["row", "seed"])
                    .unwrap()
                    .flags,
            )
        };
        let fuzz = "oracle kernel-fuzz --seed {seed} --cases 4000";
        let modules = "oracle mathlib-modules --strict --no-latest --slean {lean}";
        let asked = ask(&format!(
            "--row|{fuzz}|--seed|17|--row|{modules}|--row|lints"
        ));
        let expected = vec![
            (Lean, fuzz.to_string(), 4, Some(17)),
            (Lean, modules.to_string(), 6, None),
            (Code, "lints".to_string(), 3, None),
        ];
        assert_eq!(asked.unwrap(), expected);
        assert!(
            ask("--row|lint")
                .unwrap_err()
                .contains("no line of the table: lint")
        );
        // Part of a line is no line, and whoever writes one is told which lines have it: all of them, as they have to be written.
        let part = ask("--row|oracle kernel-rules --stock").unwrap_err();
        assert!(
            part.ends_with("\n    oracle kernel-rules --stock {stock}"),
            "{part}"
        );
        let fuzzes = ask("--row|-fuzz --").unwrap_err();
        let of_the_table = rows(|_| true).filter(|(_, row, _)| row.contains("-fuzz --"));
        assert_eq!(fuzzes.lines().count(), of_the_table.count() + 2, "{fuzzes}");
        assert_eq!(ask("--row|no such thing").unwrap_err().lines().count(), 1);
        assert!(ask("--row|lints|--seed|3").unwrap_err().contains("--seed"));
        // (Dec 26: `--row A --row B --seed N` had asked A with a number of its own, and "right" was told of N.)
        let other = "oracle options --slean {lean} --seed {seed}";
        let one_of_two = ask(&format!("--row|{other}|--row|{fuzz}|--seed|17"));
        assert!(one_of_two.unwrap_err().contains(other));
        let both = format!("--row|{other}|--seed|17|--row|{fuzz}|--seed|17");
        assert_eq!(ask(&both).unwrap().len(), 2);
        assert_eq!(
            ask(&format!("--row|{other}|--row|{fuzz}")).unwrap().len(),
            2
        );
        assert!(ask("--seed|3").is_err());
        assert_eq!(ask("--again").unwrap(), vec![]);
    }

    /// spec 004 FR89: what a record says is what its machine found; a landing's says nothing of what takes a release's build.
    #[test]
    fn a_record_says_what_it_can_say() {
        let found = |right| Found {
            right,
            said: "so".into(),
            secs: 1,
            gib: 0.0,
            beside: None,
            seed: (!right).then_some(5),
            cases: None,
        };
        let tests = "oracle lean-tests --strict --costs --no-latest --slean {lean}";
        let mut record = Record {
            commit: "c".into(),
            ..Record::default()
        };
        record.found.insert(tests.into(), found(true));
        record
            .found
            .insert("oracle depths --slean {lean}".into(), found(false));
        let said = |record: &Record| {
            let text = serde_json::to_vec(record).unwrap();
            let said = found_in(&text, "m", false);
            said.into_iter()
                .map(|(row, s)| (row, s.ended, s.seed, s.by))
                .collect::<Vec<_>>()
        };
        let depths = (
            "oracle depths --slean {lean}".to_string(),
            Ended::Wrong,
            Some(5),
            "m".to_string(),
        );
        let own = (without_counting(tests), Ended::Right, None, "m".to_string());
        assert_eq!(said(&record), [depths.clone(), own]);
        record.landing = true;
        assert_eq!(said(&record), [depths]);
        assert!(
            found_in(b"{}", "m", true).is_empty() && found_in(b"no record", "m", true).is_empty()
        );
    }

    /// spec 004 FR82: every task xtask dispatches and every corpus of the oracle's is in the table, and
    /// nothing else; a row naming the file that runs a check is right; a check nobody runs has its
    /// reason.
    #[test]
    fn every_check_is_in_the_table() {
        let dispatch = dispatched();
        let mut there: BTreeSet<String> = dispatch
            .keys()
            .map(|t| t.to_string())
            .filter(|t| t != "oracle")
            .collect();
        assert!(
            there.contains("lake-slean-check"),
            "main.rs's tasks are read"
        );
        let corpora = slean_oracle::corpora::all();
        let own = crate::oracle::OWN_CORPORA.iter().map(|(name, _)| *name);
        there.extend(
            corpora
                .iter()
                .map(|c| c.name())
                .filter(|n| !n.contains("-4."))
                .chain(own)
                .map(|n| format!("oracle {n}")),
        );
        let first = |row: &str| {
            let words = if row.starts_with("oracle ") { 2 } else { 1 };
            row.split(' ').take(words).collect::<Vec<_>>().join(" ")
        };
        let listed: BTreeSet<String> = TABLE.iter().map(|(row, _)| first(row)).collect();
        let without: Vec<&String> = there.difference(&listed).collect();
        assert!(without.is_empty(), "in no row of checks.rs: {without:?}");
        let gone: Vec<&String> = listed.difference(&there).collect();
        assert!(gone.is_empty(), "no task or corpus: {gone:?}");
        let rows: BTreeSet<&str> = TABLE.iter().map(|(row, _)| *row).collect();
        assert_eq!(rows.len(), TABLE.len(), "a row twice");
        let logs: BTreeSet<String> = rows.iter().map(|r| file_name(r)).collect();
        assert_eq!(logs.len(), rows.len(), "two rows with one log");
        let src = crate::util::repo_root().join("xtask/src");
        for (row, runs) in TABLE {
            match runs {
                In(file) => {
                    let text = std::fs::read_to_string(src.join(file)).unwrap();
                    let code = |l: &&str| !l.trim_start().starts_with("//");
                    let text: String = text.lines().filter(code).collect::<Vec<_>>().join("\n");
                    let task = first(row);
                    let task = task.split(' ').next_back().unwrap();
                    let module = dispatch.get(task).and_then(|f| f.split_once("::"));
                    assert!(
                        text.contains(&format!("\"{task}\""))
                            || module.is_some_and(|(m, _)| text.contains(&format!("{m}::"))),
                        "{file} does not run {row}"
                    );
                }
                No(why) => assert!(why.len() > 5, "{row}: no reason"),
                Full(_, minutes, _) => assert!(*minutes > 0, "{row}"),
                Tool => {}
            }
        }
    }

    /// spec 040 FR118: what a check holds is said once, by the first line of [`HOLD`] that is in the check's own, and each line there is
    /// some check's.
    #[test]
    fn what_a_check_holds_is_listed() {
        let first = |row: &str| HOLD.iter().position(|(text, _)| row.contains(text));
        let used: BTreeSet<usize> = TABLE.iter().filter_map(|(row, _)| first(row)).collect();
        let idle: Vec<_> = (0..HOLD.len()).filter(|i| !used.contains(i)).collect();
        assert!(
            idle.is_empty(),
            "no check has {:?}",
            idle.iter().map(|i| HOLD[*i].0).collect::<Vec<_>>()
        );
        let of = |start: &str| {
            let row = TABLE.iter().find(|(row, _)| row.starts_with(start));
            holds(row.unwrap().0)
        };
        assert_eq!(
            of("oracle slean-tests --strict --no-latest --slean {lean} --filter .scenario"),
            180
        );
        assert_eq!(
            of("oracle slean-tests --strict --no-latest --slean {lean} --slean-env"),
            64
        );
        assert_eq!(of("oracle mathlib-modules"), 42);
        assert_eq!(of("oracle ports"), 200);
        assert_eq!(of("mutant-fuzz --typed"), 90);
        assert_eq!(of("spec-check"), LITTLE);
        // (a build that checks memory comes first)
        assert_eq!(of("canary --memcheck"), BUILD);
    }

    /// spec 004 FR82: a check that took more than three quarters of the time it may take is named, right or wrong; one that didn't
    /// run isn't.
    #[test]
    fn a_check_near_its_limit_is_named() {
        let took = |secs: u64| Found {
            right: true,
            said: "ok".into(),
            secs,
            gib: 0.5,
            beside: None,
            seed: None,
            cases: None,
        };
        // (each may take four times its ten minutes, and half an hour)
        let found = [("a", 70 * 60), ("b", 52 * 60), ("c", 53 * 60)];
        let found = found.map(|(row, secs)| (row.to_string(), took(secs)));
        let ran = [("a", 10), ("b", 10), ("c", 10), ("d", 10)];
        assert_eq!(
            near_their_limits(&ran, &found.into()),
            ["a took 70 min of 70", "c took 53 min of 70"]
        );
    }

    /// spec 004 FR82: a check's arguments, with this run's paths and a seed of its own.
    #[test]
    fn a_rows_places_are_filled_in() {
        let places = Places {
            toolchain: "/t".into(),
            stock: "/s".into(),
            lean4: "/l".into(),
            repl: "/r".into(),
            seed: 1,
            seeds: BTreeMap::new(),
        };
        assert_eq!(
            places.args(
                "oracle x --slean {lean} --seed {seed} --reference {stock}/bin/lean",
                9
            ),
            [
                "oracle",
                "x",
                "--slean",
                "/t/bin/lean",
                "--seed",
                "9",
                "--reference",
                "/s/bin/lean"
            ]
        );
        let memcheck = places.args("canary --slean {memcheck}", 1).pop().unwrap();
        assert!(memcheck.ends_with("/target/slean-memcheck-toolchain/bin/lean"));
        for (row, _) in TABLE {
            let args = places.args(row, 1);
            assert!(!args.iter().any(|a| a.contains('{')), "{row}");
        }
    }

    /// spec 004 FR82: the checks that go by counted instructions, which `full-check` asks about before it runs anything.
    #[test]
    fn what_goes_by_counted_instructions_is_known() {
        let counted: Vec<&str> = TABLE
            .iter()
            .filter(|(_, runs)| matches!(runs, Full(..)))
            .filter_map(|(row, _)| row.split(' ').find(|_| counts(row)))
            .collect();
        assert_eq!(counted, ["oracle", "oracle", "startup", "perf", "op-bench"]);
    }

    /// spec 004 FR82: which build a check needs is said of checks that are there, and one that's given a toolchain needs one.
    #[test]
    fn which_build_a_check_needs_is_known() {
        let run = |(row, runs): &(&'static str, Runs)| matches!(runs, Full(..)).then_some(*row);
        let rows: Vec<&str> = TABLE.iter().filter_map(run).collect();
        for name in WITHOUT.iter().chain(&AS_RELEASED) {
            assert!(rows.iter().any(|r| r.starts_with(name)), "{name}");
        }
        for row in rows {
            let given = ["{lean}", "{toolchain}", "{memcheck}", "{asan}"];
            let given = given.iter().any(|g| row.contains(g));
            assert!(!given || needs(row) != Needs::None, "{row}");
        }
        assert_eq!(needs("oracle soundness-corpus"), Needs::Any);
        assert_eq!(
            needs("oracle lean-tests-smoke --slean {memcheck}"),
            Needs::Any
        );
        assert_eq!(needs("op-bench --toolchain {toolchain}"), Needs::Release);
        assert_eq!(needs("oracle growth --slean {lean}"), Needs::Release);
    }

    /// spec 004 FR86: a process that xtask starts and that crashes is gone at once, whatever the machine does with cores.
    #[cfg(unix)]
    #[test]
    fn what_xtask_starts_leaves_no_core() {
        no_cores();
        let of = |program: &str, args: &[&str]| Command::new(program).args(args).output().unwrap();
        let limits =
            String::from_utf8(of("sh", &["-c", "ulimit -c; ulimit -H -c"]).stdout).unwrap();
        // (in blocks of 512 bytes, or 1,024: a limit of one byte is none of either)
        assert_eq!(limits, "0\n0\n");
        assert_eq!(of("sh", &["-c", "kill -ABRT $$"]).status.code(), None);
    }

    /// spec 004 FR98: a program that xtask starts may have as many open files as one that's started from a login's shell.
    #[cfg(unix)]
    #[test]
    fn what_xtask_starts_has_few_open_files() {
        let said = |what: &str| -> u64 {
            let said = Command::new("sh").args(["-c", what]).output();
            let said = String::from_utf8(said.unwrap().stdout).unwrap();
            said.trim().parse().unwrap_or(u64::MAX)
        };
        few_open_files();
        assert!(said("ulimit -n") <= OPEN_FILES);
        // (and as many as `lake` allows itself for a comparison that asks for them, if the system gives so many)
        many_open_files();
        assert_eq!(
            said("ulimit -n"),
            LAKES_OPEN_FILES.min(said("ulimit -H -n"))
        );
        few_open_files();
        assert!(said("ulimit -n") <= OPEN_FILES);
    }

    /// spec 004 FR82: a check's line, and what is said of one that was wrong beside the others alone.
    #[test]
    fn a_line_says_what_was_found() {
        let mut alone = Found {
            right: true,
            said: "ok".into(),
            secs: 61,
            gib: 0.5,
            beside: None,
            seed: None,
            cases: None,
        };
        assert_eq!(line("a", &alone), "right   1:01   0.5 GiB  a: ok");
        alone.beside = Some("a timeout".into());
        assert_eq!(
            line("a", &alone),
            "right   1:01   0.5 GiB  a: ok (alone; beside the others: a timeout)"
        );
    }

    /// spec 004 FR79: what every landing asks counts no instructions, and none of it needs what a release's build alone has but one that says so.
    #[test]
    fn a_landing_waits_for_one_short_list() {
        let list: Vec<&str> = rows(|w| w == Merge).map(|(_, row, _)| row).collect();
        let without = list.iter().filter(|r| needs(r) == Needs::None).count();
        assert_eq!((list.len(), without), (33, 15), "{list:?}");
        assert!(!list.iter().any(|row| counts(row)), "{list:?}");
        for row in ["lints", "lake-tests-check", "oracle soundness-fuzz"] {
            assert!(list.contains(&row), "{row}: {list:?}");
        }
    }

    /// spec 004 FR79: a landing's checks take less than five minutes by the clock on four machines, whatever kind of file it changes, by what each took: a
    /// row that comes in has another one go out. (A row without its seconds counts as all five minutes.)
    #[test]
    fn a_landing_takes_less_than_five_minutes() {
        let places = super::CAN_TURN_RED.iter().map(|p| p.within[0].to_string());
        let mut of_a_kind: Vec<Vec<String>> = places.map(|file| vec![file + "x/y.lean"]).collect();
        of_a_kind.push(vec!["ports/slean-lean/src/a.rs".into()]);
        of_a_kind.push(vec!["engines/slean-kernel/src/a.rs".into()]);
        // (all of them at once, as no landing has been: on two machines more)
        of_a_kind.push(of_a_kind.concat());
        for files in of_a_kind {
            let asked = super::of_a_landing(files.iter().map(String::as_str), |_| true);
            assert!(!asked.is_empty(), "{files:?}");
            let n = super::machines_for(&asked);
            assert_eq!(
                n,
                super::MACHINES + 2 * usize::from(files.len() > 1),
                "{files:?}"
            );
            let machines = super::planned(&asked, n);
            assert_eq!(machines.len(), n);
            let rows: usize = machines.iter().map(|(_, rows)| rows.len()).sum();
            assert_eq!(rows, asked.len(), "each on one machine");
            for (secs, rows) in machines {
                assert!(secs < super::AT_MOST, "{files:?}: {secs} s of {rows:?}");
            }
        }
        // each line of the seconds is of a check there is, and each check of a landing's has one
        for (first, _) in super::SECONDS {
            // (one that names crates is of the row that asks some)
            let row = super::parted(first).map_or(*first, |(of, _)| of);
            assert!(
                !super::of_words(row).is_empty(),
                "{first}: no row begins so"
            );
        }
        for (_, row, _) in rows(|w| w == Merge) {
            assert!(
                super::seconds(row) < super::AT_MOST,
                "{row}: how long does it take?"
            );
        }
        assert_eq!(super::seconds("a check that is new"), super::AT_MOST);
        // (by the line that says most of it: one crate alone, and the proofs' tables alone, aren't what all of them take)
        let of = |row: &str| super::seconds(row);
        assert!(of("crate-tests xtask") < of("crate-tests slean-lean xtask"));
        assert!(of("proof-check --ties") < of("proof-check --lean {stock}/bin/lean proofs/A.lean"));
        // a change of twenty crates needs more machines, and no more than that; what takes too long by itself isn't helped by any
        let twenty: Vec<String> = (0..20)
            .map(|i| format!("ports/slean-{i}/src/a.rs"))
            .collect();
        let asked = super::of_a_landing(twenty.iter().map(String::as_str), |_| true);
        let n = super::machines_for(&asked);
        let slowest = |n| super::planned(&asked, n).iter().map(|(s, _)| *s).max();
        assert!(
            n > super::MACHINES && slowest(n) < Some(super::AT_MOST),
            "{n}"
        );
        assert!(slowest(n - 1) >= Some(super::AT_MOST), "{n}");
        let long = vec![(
            super::Lean,
            "a check that is new".to_string(),
            super::AT_MOST,
        )];
        assert_eq!(super::machines_for(&long), super::MACHINES);
    }

    /// spec 004 FR99: all of the full check, and each check that `main` is asked over all of Mathlib, isn't started before a landing: the task says how a part of it is asked. A part that somebody
    /// names is, and so are all of them for who says that it's the cycle's. Each of the big ones is a row of the table, and none of them a landing's.
    #[test]
    fn nobody_waits_for_what_main_is_asked() {
        let says = |line: &str| {
            let mut words = line.split(' ').map(str::to_string);
            let task = words.next().unwrap();
            super::too_big(&task, &words.collect::<Vec<_>>())
        };
        for whole in [
            "full-check",
            "full-check --release",
            "full-check --part 1/3 --toolchain a",
            "oracle mathlib-modules --strict --no-latest --slean lean",
            "oracle mathlib-modules --mode oleans",
            "mathlib-edit-check",
            "whole-mathlib --rounds 4",
            "kernel-exports",
            "corpus run --tier release",
            "crate-tests",
            "crate-tests --no-run",
        ] {
            let why = says(whole).unwrap_or_else(|| panic!("{whole} is started"));
            assert!(why.contains("--cycle") && why.contains("FR99"), "{why}");
        }
        for part in [
            "full-check --landing --on main",
            "full-check --row lints",
            "full-check --only lake --without-toolchain",
            "full-check --list",
            "full-check --beside origin/main",
            "oracle mathlib-modules --canary",
            "oracle mathlib-modules --filter Mathlib.Order.Basic --slean lean",
            "oracle mathlib-modules --filter=Mathlib.Order.Basic",
            "corpus run --manifest LIST.json --jobs 30",
            "oracle lean-tests",
            "crate-tests slean-lake --no-run",
            "whole-mathlib --help",
            "pre-push",
            "lints",
        ] {
            assert_eq!(says(part), None, "{part}");
        }
        for big in super::BIG {
            let its = |when: fn(super::When) -> bool| {
                rows(when).any(|(_, row, _)| super::begins(row, big))
            };
            assert!(its(|when| when != Merge), "{big}: no row begins so");
            assert!(!its(|when| when == Merge), "{big}: a landing asks it");
        }
    }

    /// spec 004 FR66, FR79: a change of the trusted kernel has its landing ask random declarations and exports, and the exports that a kernel alone reads, beside all that every landing asks, in the
    /// same five minutes.
    #[test]
    fn a_landing_of_the_kernels_asks_more_of_it() {
        for file in super::KERNEL {
            let file = format!("{file}src/a.rs");
            let asked = super::of_a_landing([file.as_str()].into_iter(), |_| true);
            let of = |first: &str| asked.iter().find(|(_, row, _)| row.starts_with(first));
            for first in [
                "oracle kernel-fuzz --seed {seed} --cases 1000",
                "oracle export-fuzz",
                "oracle soundness-corpus --exclude tests/",
                "oracle slean-tests",
                "lints",
            ] {
                assert!(of(first).is_some(), "{file}: {first}: {asked:?}");
            }
            assert_eq!(super::machines_for(&asked), super::MACHINES, "{file}");
        }
    }

    /// spec 004 FR79: what a landing asks goes by the files that it changes: a file of a place asks for that place's checks, one of two places
    /// for both's, documentation for none, and a file that's in no place for the whole list, whatever lies beside it; and the tests of each crate, and
    /// each proof, that changes.
    #[test]
    fn a_landing_asks_what_its_files_can_turn_red() {
        let of = |files: &[&str]| -> Vec<String> {
            let asked = super::of_a_landing(files.iter().copied(), |path| !path.contains("gone"));
            asked.into_iter().map(|(_, row, _)| row).collect()
        };
        let whole: Vec<String> = rows(|w| w == Merge).map(|(_, r, _)| r.into()).collect();
        let (mul, proof) = ("engines/slean-base/src/mag/mul.rs", "proofs/TreeMaps.lean");
        let numbers = of(&[
            mul,
            "proofs/big-numbers/Tie.lean",
            "specs/010-runtime/spec.md",
        ]);
        assert_eq!(numbers.len(), 20, "{numbers:?}");
        for row in [
            "crate-tests slean-base slean-rt xtask",
            "oracle kernel-fuzz --seed {seed} --cases 4000 --filter numbers:",
            "proof-check --lean {stock}/bin/lean proofs/PowersModulo.lean proofs/big-numbers proofs/wide-ints",
        ] {
            assert!(numbers.contains(&row.to_string()), "{row}: {numbers:?}");
        }
        assert!(!numbers.contains(&"lake-tests-check".into()));
        let own = [
            "crate-tests slean-ir slean-kernel-lean slean-rt slean-term",
            "crate-tests slean-kernel slean-pack slean-rt-core xtask",
        ];
        let its = "proof-check --lean {stock}/bin/lean proofs/TreeMaps.lean";
        assert_eq!(
            of(&[proof]),
            ["spec-check", "one-answer", own[0], own[1], its]
        );
        // The crates that slean-cli's tests see through the program: a change of the reader alone asks for them, too (`IN_THE_PROGRAM`).
        for (krate, file) in [
            ("slean-olean-abi", "engines/slean-olean-abi/src/reader.rs"),
            ("slean-olean", "engines/slean-olean/src/lib.rs"),
            ("slean-rt-core", "engines/slean-rt-core/src/lib.rs"),
        ] {
            let reader = of(&[file]);
            let its = reader.iter().filter(|r| r.starts_with("crate-tests"));
            let of_it: Vec<&String> = its.filter(|r| r.contains(krate)).collect();
            assert_eq!(of_it.len(), 1, "{krate}: {reader:?}");
            assert!(of_it[0].contains("slean-cli"), "{krate}: {}", of_it[0]);
        }
        let checker = of(&["proofs/lcnf/Lcnf/Sim.lean"]);
        assert!(checker.contains(&"oracle lcnf --slean {lean}".into()) && checker.len() == 8);
        // Of two places: each one's, a part of the same row as one.
        let both = of(&[mul, proof]);
        assert!(
            both.contains(&own[1].replace("crate-tests", "crate-tests slean-base")),
            "{both:?}"
        );
        assert!(both.len() == 21, "{both:?}");
        assert_eq!(
            of(&["README.md", "site/style.css", "specs/010-runtime/spec.md"]),
            Vec::<String>::new()
        );
        // A file of no place: every landing's list, with the tests of its crate and xtask's.
        for (beside, crates) in [
            ("engines/slean-rt/src/nat.rs", "slean-base slean-rt xtask"),
            (
                "ports/slean-lake/tests/a.rs",
                "slean-base slean-lake slean-rt xtask",
            ),
            ("Cargo.lock", "slean-base slean-rt xtask"),
            ("new", "slean-base slean-rt xtask"),
        ] {
            let asked = of(&[mul, beside]);
            assert!(
                whole.iter().all(|row| asked.contains(row)),
                "{beside}: {asked:?}"
            );
            assert!(
                asked.contains(&format!("crate-tests {crates}")),
                "{beside}: {asked:?}"
            );
        }
        assert_eq!(of(&["ports/slean-lake/src/a.rs"]).len(), whole.len() + 1);
        // What runs the checks asks for all of them: a mistake there would be red in somebody else's landing.
        assert_eq!(of(&["xtask/src/lake_tests.rs"]).len(), whole.len() + 1);
        // The program's own tests beside those of the crates that it's made of; a crate or a proof that's gone, or that isn't the
        // workspace's, by the others alone.
        let crates = |files: &[&str]| {
            let asked = of(files);
            let tests = asked.iter().find_map(|r| r.strip_prefix("crate-tests "));
            tests.unwrap_or_default().to_string()
        };
        assert_eq!(
            crates(&["engines/slean-ir/src/a.rs"]),
            "slean-cli slean-ir xtask"
        );
        assert_eq!(
            crates(&["ports/gone/src/a.rs", "ports/slean-lake/Cargo.toml"]),
            "slean-lake xtask"
        );
        let its = "slean-cli slean-ir xtask";
        assert_eq!(crates(&["crates/regalloc2/src/lib.rs"]), its);
        let gone = of(&[
            "proofs/gone/A.lean",
            "proofs/Gone.lean",
            "proofs/TreeMaps.lean",
        ]);
        let proofs: Vec<&String> = gone
            .iter()
            .filter(|r| r.starts_with("proof-check --lean"))
            .collect();
        assert_eq!(
            proofs,
            ["proof-check --lean {stock}/bin/lean proofs/Gone.lean proofs/TreeMaps.lean"]
        );
        // Every word in the table of places is a row's, and each row that a place asks reads as one.
        for place in super::CAN_TURN_RED {
            assert!(!place.within.is_empty());
            for asks in place.asks {
                match asks {
                    super::Asks::Rows(first) => {
                        for f in *first {
                            assert!(!super::of_words(f).is_empty(), "{f}: no row begins so");
                        }
                    }
                    super::Asks::Part(row, of) => {
                        assert!(!of.is_empty(), "{row}");
                        let listed = |l: &str| super::begins(l, row) || super::begins(row, l);
                        let whole = rows(|_| true).any(|(_, l, _)| listed(l) || row.starts_with(l));
                        assert!(whole, "{row}");
                    }
                }
            }
        }
    }

    /// spec 004 FR79: a crate whose tests read a proof, or build one, is asked where proofs change.
    #[test]
    fn whoever_reads_a_proof_is_asked_when_it_changes() {
        let root = crate::util::repo_root();
        let super::Asks::Part(_, asked) = super::READ_PROOFS else {
            panic!("a part of `crate-tests`");
        };
        let mut read = BTreeSet::from(["xtask"]);
        let files = crate::git::out(&root, &["ls-files", "engines", "ports", "crates"]).unwrap();
        for file in files.lines().filter(|f| f.ends_with(".rs")) {
            let text = std::fs::read_to_string(root.join(file)).unwrap_or_default();
            let code = text.lines().filter(|l| !l.trim_start().starts_with("//"));
            let reads = |l: &str| l.contains("slean_test_env::tied(") || l.contains("\"proofs/");
            if code.into_iter().any(reads) && !file.starts_with("engines/slean-test-env/") {
                read.insert(file.split('/').nth(1).unwrap());
            }
        }
        assert!(read.len() > 5, "{read:?}");
        let left_out: Vec<_> = read.iter().filter(|c| !asked.contains(c)).collect();
        assert!(left_out.is_empty(), "{left_out:?}");
    }

    /// spec 004 FR79: a landing whose files lie in one place waits for that place's checks and no more, and a row that was right whole is right
    /// in part.
    #[test]
    fn a_landing_of_one_kind_of_files_waits_for_its_checks_alone() {
        let r = crate::commits::tests::Repo::new("place");
        let w = r.dir();
        r.commit(".gitignore", "target\n", "what isn't a commit's");
        let base = head(&w);
        r.commit("corpus/a.json", "{}\n", "a project more");
        let commit = head(&w);
        let write = |rows: &[&str]| {
            let of: Vec<(&str, bool)> = rows.iter().map(|r| (*r, true)).collect();
            write_record(&w, &format!("{commit}.landing.json"), &commit, true, &of);
        };
        std::fs::create_dir_all(dir(&w)).unwrap();
        write(&["spec-check"]);
        let e = right(&w, &base, &commit).unwrap_err();
        assert!(
            e.contains("1 place(s)") && e.contains("crate-tests xtask"),
            "{e}"
        );
        write(&["spec-check", "crate-tests xtask"]);
        assert_eq!(right(&w, &base, &commit), Ok(()));
        write(&["spec-check", "crate-tests"]);
        assert_eq!(right(&w, &base, &commit), Ok(()));
        r.commit("a.rs", "a\n", "a file of no place");
        assert!(right(&w, &base, &head(&w)).is_err());
    }

    /// spec 004 FR79: a commit may land once each check of a landing's was right on it, on any machine whose record lies here: not with one
    /// that was wrong or didn't run, nor by another commit's record. Where only documentation changed no check is asked.
    #[test]
    fn a_commit_lands_by_the_checks_that_every_landing_asks_for() {
        let r = crate::commits::tests::Repo::new("right");
        let w = r.dir();
        r.commit(".gitignore", "target\n", "what isn't a commit's");
        r.commit("ports/slean-lake/Cargo.toml", "[package]\n", "a crate");
        let base = r.at("main");
        r.commit("ports/slean-lake/src/a.rs", "a\n", "a change");
        let commit = crate::commits::tests::git(&w, &["rev-parse", "HEAD"]);
        std::fs::create_dir_all(dir(&w)).unwrap();
        let found = |right: bool| Found {
            right,
            said: "3 differ".into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: None,
            cases: None,
        };
        let write = |name: &str, of: &str, rows: &[&str], right: bool| {
            let record = Record {
                commit: of.into(),
                landing: true,
                found: rows.iter().map(|r| (r.to_string(), found(right))).collect(),
                ..Record::default()
            };
            let text = serde_json::to_vec(&record).unwrap();
            std::fs::write(dir(&w).join(name), text).unwrap();
        };
        let e = right(&w, &base, &commit).unwrap_err();
        assert!(e.contains("it did not run"), "{e}");
        let rows = super::of_a_landing(["ports/slean-lake/src/a.rs"].into_iter(), |_| true);
        let rows: Vec<&str> = rows.iter().map(|(_, row, _)| row.as_str()).collect();
        let (some, last) = rows.split_at(rows.len() - 1);
        write(&format!("{commit}.landing.json"), &commit, some, true);
        write(&format!("{commit}.b.json"), &commit, last, false);
        let e = right(&w, &base, &commit).unwrap_err();
        assert!(e.contains("1 place(s)") && e.contains("3 differ"), "{e}");
        write(&format!("{commit}.c.json"), &base, last, true);
        assert!(right(&w, &base, &commit).is_err(), "another commit's");
        write(&format!("{commit}.c.json"), &commit, last, true);
        assert_eq!(right(&w, &base, &commit), Ok(()));
        assert_eq!(right(&w, &commit, &commit), Ok(()), "it changes nothing");
        r.commit("notes.md", "a word\n", "a word");
        assert_eq!(right(&w, &commit, &head(&w)), Ok(()), "but documentation");
        // Each crate and each proof by a run that names it, whatever others it names: another landing in between makes other lists of them. A
        // proof by stock Lean's yes: slean's own, which the full check asks, is no such one.
        let from = head(&w);
        r.commit("proofs/B.lean", "b\n", "a proof");
        r.commit("proofs/A.lean", "a\n", "and another one");
        let two = head(&w);
        let whole = ["spec-check", "one-answer", "crate-tests", "proof-check"];
        write(&format!("{two}.json"), &two, &whole, true);
        let e = right(&w, &from, &two).unwrap_err();
        assert!(
            e.contains("1 place(s)") && e.contains("proofs/A.lean proofs/B.lean"),
            "{e}"
        );
        let of = |proof: &str| format!("proof-check --lean {{stock}}/bin/lean {proof}");
        write(
            &format!("{two}.a.json"),
            &two,
            &[&of("proofs/A.lean")],
            true,
        );
        write(
            &format!("{two}.b.json"),
            &two,
            &[&of("proofs/B.lean")],
            false,
        );
        assert!(right(&w, &from, &two).is_err(), "one of them");
        write(
            &format!("{two}.b.json"),
            &two,
            &[&of("proofs/B.lean proofs/C.lean")],
            true,
        );
        assert_eq!(right(&w, &from, &two), Ok(()));
        r.commit("NOTICE", "a word\n", "a file that's none");
        assert!(right(&w, &commit, &head(&w)).is_err());
    }

    /// spec 004 FR82: a text of `--only` that no check asked has in its line is an error, which says why.
    #[test]
    fn a_text_that_names_no_check_is_an_error() {
        let asked = ["lints", "crate-tests"];
        let run = |only: &[&str], without| super::in_no_line(only, &asked, without);
        assert_eq!(run(&["lints", "crate"], false), Ok(()));
        assert_eq!(run(&[], true), Ok(()));
        assert_eq!(run(&["lints"], true), Ok(()));
        let said = |only: &str, without| run(&["lints", only], without).unwrap_err();
        for (only, why) in [
            ("corpus run --tier release", "--release"),
            ("corpus run --tier papers", "`main`'s Lean"),
            ("oracle calls Init,Std,Lean", "85 minutes"),
            ("ide-smoke", "a landing"),
            ("abi-gen", "no check"),
            ("crate-test s", "no line"),
        ] {
            assert!(said(only, false).contains(why), "{}", said(only, false));
        }
        assert!(said("crate-tests", true).contains("--without-toolchain"));
    }

    /// spec 004 FR82, FR93: a check that runs with other random numbers than before takes nothing away that was found with those: they stand in its
    /// record until it was right with them, and it's asked with them again.
    #[test]
    fn a_number_that_was_wrong_stays_when_others_are_asked() {
        let r = of_this_lean("kept");
        let w = r.dir();
        let commit = head(&w);
        let row = "mutant-fuzz --seed {seed}";
        let found = |seed: u64, right: bool| Found {
            right,
            said: "x".into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: Some(seed),
            cases: None,
        };
        let mut record = Record::read(&w, &commit, false);
        let now = |record: &Record, given: Option<u64>| {
            record.of(row, given).map(|f| (f.seed.unwrap(), f.right))
        };
        record.put(row, found(1, false));
        record.put(row, found(2, true));
        assert_eq!(
            now(&record, None),
            Some((1, false)),
            "what was wrong is asked again"
        );
        assert_eq!(now(&record, Some(2)), Some((2, true)));
        // (asked with numbers that it hasn't had: the last ones' answer is no answer)
        assert!(!answers(record.of(row, Some(3)).unwrap(), Some(3)));
        let stands = |record: &Record| {
            let every = every(std::slice::from_ref(record));
            unanswered(&every)
                .map(|(_, f)| f.seed.unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(stands(&record), [1]);
        record.put(row, found(3, true));
        record.write(&w).unwrap();
        let mut record = Record::read(&w, &commit, false);
        assert_eq!((record.every().count(), stands(&record)), (3, vec![1]));

        // The cycle takes the answer out for the time of a run that asks the same again, and it's there again if that ended without a word.
        for (asked, left) in [
            (Some(1), vec![2]),
            (Some(3), vec![1, 2]),
            (None, vec![1, 2]),
        ] {
            let was = forget(&w, &commit, &[(row.into(), asked)]).unwrap();
            let there = Record::read(&w, &commit, false);
            let mut seeds: Vec<u64> = there.every().map(|(_, f)| f.seed.unwrap()).collect();
            seeds.sort_unstable();
            assert_eq!(seeds, left, "{asked:?}");
            was.put_back(&w, &commit).unwrap();
            let there = Record::read(&w, &commit, false);
            assert_eq!(
                (there.every().count(), stands(&there)),
                (3, vec![1]),
                "{asked:?}"
            );
        }
        // (one that's right and doesn't say what it left out answers the check, and what was wrong stays beside it for `reds`)
        let says_all = |f: Found| Found {
            cases: Some(Cases::default()),
            ..f
        };
        for (right, stays) in [(found(1, true), 4), (says_all(found(1, true)), 3)] {
            record.put(row, right);
            assert_eq!((record.every().count(), stands(&record)), (stays, vec![]));
            assert_eq!(now(&record, None), Some((1, true)));
        }
        // (what another machine's record has of any numbers the cycle hears, and of its own what was found last)
        let text = serde_json::to_vec(&record).unwrap();
        assert_eq!(found_in(&text, "m", true).len(), 3);
        assert_eq!(found_in(&text, "m", false).len(), 1);

        // What was wrong with the same numbers stays where the run that's right left just that out, and only for `reds`: the check itself was right.
        let with = |right: bool, wrong: &[&str], left_out: &[&str]| Found {
            cases: Some(Cases {
                asked: "x".into(),
                wrong: wrong.iter().map(|n| n.to_string()).collect(),
                left_out: (left_out.iter())
                    .map(|n| (n.to_string(), "a limit".into()))
                    .collect(),
            }),
            ..found(4, right)
        };
        for (left_out, stays) in [("a.lean 3", true), ("b.lean 3", false)] {
            let mut record = Record::read(&w, &commit, true);
            record.put(row, with(false, &["a.lean 3"], &[]));
            record.put(row, with(true, &[], &[left_out]));
            assert_eq!(record.every().count(), 1 + usize::from(stays), "{left_out}");
            assert_eq!(
                (stands(&record), now(&record, None)),
                (vec![], Some((4, true)))
            );
            let text = serde_json::to_vec(&record).unwrap();
            assert_eq!(
                found_in(&text, "m", true).len(),
                1,
                "a wrong answer beside the right one"
            );
            record.put(row, with(true, &[], &[]));
            assert_eq!(record.every().count(), 1);
        }
    }

    /// spec 004 FR79: what ran on several machines counts together, and what the whole full check found counts too.
    #[test]
    fn what_was_right_is_found_by_its_line() {
        let right = |lines: &[&str]| lines.iter().map(|l| l.to_string()).collect();
        let has = |row: &str, lines: &[&str]| is_in(row, &right(lines));
        assert!(has("oracle a --slean x", &["oracle a --costs --slean x"]));
        assert!(!has("oracle a --slean x", &["oracle a --slean x --b"]));
        assert!(!has("crate-tests", &["crate-tests a", "lints"]));
        assert!(has("crate-tests", &["crate-tests"]));
    }

    /// spec 004 FR79, FR85: what one machine found by random numbers stands until it's right with the same numbers: another
    /// machine, which had others, doesn't take it away. A check without any that was wrong is right once it was right.
    #[test]
    fn what_random_numbers_found_stands() {
        let found = |row: &str, right: bool, seed: Option<u64>| {
            let said = "x".into();
            (
                row.to_string(),
                Found {
                    right,
                    said,
                    secs: 1,
                    gib: 0.5,
                    beside: None,
                    seed,
                    cases: None,
                },
            )
        };
        let of = |all: &[(String, Found)]| were_right(all).into_iter().collect::<Vec<_>>();
        let wrong = found("fuzz", false, Some(1));
        assert_eq!(of(&[wrong.clone(), found("fuzz", true, Some(2))]), [""; 0]);
        let same = found("fuzz", true, Some(1));
        assert_eq!(
            of(&[wrong.clone(), same, found("fuzz", true, Some(2))]),
            ["fuzz"]
        );
        assert_eq!(
            of(&[found("a", false, None), found("a", true, None)]),
            ["a"]
        );
        assert_eq!(of(&[found("a", false, None), wrong]), [""; 0]);
        // Each check that gets a seed keeps it with what it found.
        let seeded = TABLE
            .iter()
            .filter(|(row, _)| row.contains("{seed}"))
            .count();
        assert!(seeded >= 5, "{seeded}");
    }

    /// A repository whose first commit is of this Lean version, with a place for the records.
    pub(crate) fn of_this_lean(name: &str) -> crate::commits::tests::Repo {
        let r = crate::commits::tests::Repo::new(name);
        let w = r.dir();
        std::fs::write(w.join(".git/info/exclude"), "target/\n").unwrap();
        std::fs::create_dir_all(dir(&w)).unwrap();
        let lean = slean_base::lean_release::VERSION;
        let says = format!("//! The release.\npub const VERSION: &str = \"{lean}\";\n");
        r.commit("engines/slean-base/src/lean_release.rs", &says, "first");
        r
    }

    /// The commit checked out, published by now.
    pub(crate) fn head(w: &Path) -> String {
        let git = |args: &[&str]| crate::commits::tests::git(w, args);
        let commit = git(&["rev-parse", "HEAD"]);
        git(&[
            "update-ref",
            &format!("refs/remotes/origin/lean-{commit}"),
            &commit,
        ]);
        commit
    }

    /// Writes a record of `commit`: how each of `rows` ended.
    pub(super) fn write_record(
        w: &Path,
        name: &str,
        commit: &str,
        landing: bool,
        rows: &[(&str, bool)],
    ) {
        let found = |right: bool| Found {
            right,
            said: if right { "ok" } else { "too many" }.to_string(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: None,
            cases: None,
        };
        let found = rows.iter().map(|(r, right)| (r.to_string(), found(*right)));
        let record = Record {
            commit: commit.into(),
            tree: files_of(w, commit).unwrap(),
            lean: "4.0.0".into(),
            sources: None,
            landing,
            found: found.collect(),
            others: vec![],
        };
        std::fs::write(dir(w).join(name), serde_json::to_vec(&record).unwrap()).unwrap();
    }

    /// The full check's lines, all of them right, but for those that only measure and those that `main` alone has.
    fn every_right() -> Vec<(&'static str, bool)> {
        let of = rows(|when| when != Main);
        let asked = of.filter(|(_, row, _)| asked_of_a_release(row).is_some());
        asked.map(|(_, row, _)| (row, true)).collect()
    }

    /// spec 035 FR34: a release is made of a commit that the whole full check was right on, those for a release alone among them, or of one
    /// that differs from it in documentation alone, and of no other above it, whatever its own landing's checks say; the records of
    /// landings, whose build isn't a release's, don't stand for it. What only measures isn't asked, nor what `main` alone has. A release of
    /// another Lean version is its own branch's.
    #[test]
    fn a_release_waits_for_every_check() {
        let r = of_this_lean("releasable");
        let w = r.dir();
        let every = every_right();
        let write = |name: &str, commit: &str, landing: bool, rows: &[(&str, bool)]| {
            write_record(&w, name, commit, landing, rows)
        };
        let checked = head(&w);
        write(&format!("{checked}.landing.json"), &checked, true, &every);
        assert!(
            releasable(&w, &checked)
                .unwrap_err()
                .contains("it did not run")
        );
        // (in two parts)
        write(&format!("{checked}.json"), &checked, false, &every[1..]);
        let e = releasable(&w, &checked).unwrap_err();
        assert!(e.contains("1 place(s)") && e.contains(every[0].0), "{e}");
        write(&format!("{checked}.2.json"), &checked, false, &every[..1]);
        assert_eq!(releasable(&w, &checked), Ok(vec![]));

        r.commit("notes.md", "a word\n", "a word");
        assert_eq!(releasable(&w, &head(&w)), Ok(vec![]));
        r.commit("ports/slean-lake/src/a.rs", "a\n", "a change");
        let above = head(&w);
        let e = releasable(&w, &above).unwrap_err();
        assert!(e.contains("more than documentation"), "{e}");
        let landing: Vec<(&str, bool)> = rows(|when| when == Merge)
            .map(|(_, row, _)| (row, true))
            .collect();
        write(&format!("{above}.landing.json"), &above, true, &landing);
        assert!(releasable(&w, &above).is_err());
        let alone = rows(|when| when == Release).next().unwrap().1;
        let but: Vec<(&str, bool)> = every.iter().copied().filter(|(r, _)| *r != alone).collect();
        write(&format!("{above}.json"), &above, false, &but);
        assert!(releasable(&w, &above).unwrap_err().contains(alone));
        write(&format!("{above}.json"), &above, false, &every);
        assert_eq!(releasable(&w, &above), Ok(vec![]));

        let another = "pub const VERSION: &str = \"4.0.0\";\n";
        r.commit("engines/slean-base/src/lean_release.rs", another, "another");
        let e = releasable(&w, &head(&w)).unwrap_err();
        assert!(e.contains("isn't of Lean"), "{e}");
    }

    /// spec 035 FR34: whether an answer is right is asked with the question of what it costs or without, on any machine; what counts
    /// nothing else isn't asked.
    #[test]
    fn a_release_waits_for_answers_not_for_speed() {
        let measured = |(row, runs): &(&'static str, Runs)| {
            (matches!(runs, Full(..)) && counts(row)).then_some(*row)
        };
        let measured: Vec<&str> = TABLE.iter().filter_map(measured).collect();
        let (asked, not): (Vec<&str>, Vec<&str>) = measured
            .into_iter()
            .partition(|row| asked_of_a_release(row).is_some());
        let first = |row: &&str| row.split(' ').next().unwrap().to_string();
        assert_eq!(
            not.iter().map(first).collect::<Vec<_>>(),
            ["startup", "perf", "op-bench"]
        );
        assert_eq!(asked.len(), 2, "{asked:?}");
        assert!(asked.iter().all(|row| row.contains(" --strict --costs ")));

        let r = of_this_lean("answers");
        let (w, commit) = (r.dir(), head(&r.dir()));
        let others = every_right().into_iter().filter(|(row, _)| !counts(row));
        let others: Vec<(&str, bool)> = others.collect();
        write_record(&w, &format!("{commit}.json"), &commit, false, &others);
        assert!(releasable(&w, &commit).unwrap_err().contains("2 place(s)"));
        // one with its costs, wrong by them; the other without, by a landing
        let plain: Vec<String> = asked.iter().filter_map(|r| asked_of_a_release(r)).collect();
        write_record(
            &w,
            &format!("{commit}.2.json"),
            &commit,
            false,
            &[(asked[0], false), (asked[1], true)],
        );
        assert!(releasable(&w, &commit).unwrap_err().contains("1 place(s)"));
        write_record(
            &w,
            &format!("{commit}.landing.json"),
            &commit,
            true,
            &[(&plain[0], true)],
        );
        assert_eq!(releasable(&w, &commit), Ok(vec![]));
    }

    /// spec 035 FR34: a check that is wrong by what it holds itself is right for the release where it was right on a commit above that has
    /// the same programs, which is named. Where a program's file changed too, or the commit isn't above, or it's wrong there as
    /// well, it stays wrong, and one that ran nowhere is missing.
    #[test]
    fn a_check_is_corrected_above_a_release() {
        let r = of_this_lean("corrected");
        let (w, git) = (r.dir(), crate::commits::tests::git);
        r.commit("engines/slean-oracle/data/a.txt", "1\n", "a list");
        let beside = head(&w);
        r.commit("ports/a/src/lib.rs", "a\n", "a program");
        let release = head(&w);
        let every = every_right();
        let red = every[0].0;
        let on = |commit: &str, landing: bool, right: bool| {
            let name = format!("{commit}.{landing}.json");
            write_record(&w, &name, commit, landing, &[(red, right)]);
        };
        let mut rows = every.clone();
        rows[0].1 = false;
        write_record(&w, &format!("{release}.json"), &release, false, &rows);
        assert!(releasable(&w, &release).unwrap_err().contains("too many"));

        r.commit(
            "engines/slean-oracle/data/a.txt",
            "2\n",
            "the list corrected",
        );
        let corrected = head(&w);
        r.commit("ports/a/src/lib.rs", "b\n", "another program");
        on(&head(&w), false, true);
        assert!(releasable(&w, &release).is_err());
        // the same list beside the release
        git(&w, &["checkout", "-q", "-b", "beside", &beside]);
        r.commit(
            "engines/slean-oracle/data/a.txt",
            "2\n",
            "the list corrected",
        );
        on(&head(&w), false, true);
        assert!(releasable(&w, &release).is_err());
        // wrong there too, or right by a landing's record alone
        on(&corrected, false, false);
        on(&corrected, true, true);
        assert!(releasable(&w, &release).unwrap_err().contains("too many"));

        on(&corrected, false, true);
        let line = format!(
            "{red}: right on {}, which has the same programs and other files: engines/slean-oracle/data/a.txt",
            &corrected[..12]
        );
        assert_eq!(releasable(&w, &release), Ok(vec![line]));

        write_record(&w, &format!("{release}.json"), &release, false, &every[2..]);
        let asked = asked_of_a_release(every[1].0).unwrap();
        let e = releasable(&w, &release).unwrap_err();
        assert!(e.contains("it did not run") && e.contains(&asked), "{e}");
    }

    /// spec 035 FR34: a release's commit that makes the same programs as one below it, but not the same archive (how it's put together is xtask's), takes what
    /// was right there of the programs, and that line names the commit and the files. What a landing of these files would ask has to be right on itself, by a
    /// landing's record as well; so has what looks at the sources, and what was wrong here, with random numbers or in a release's build. Where a program's file
    /// differs, or nobody can look the commit below up, nothing counts.
    #[test]
    fn what_was_right_of_the_same_programs_below_a_release_counts() {
        let r = of_this_lean("below");
        let (w, git) = (r.dir(), crate::commits::tests::git);
        r.commit("ports/a/src/lib.rs", "a\n", "a program");
        let first = git(&w, &["rev-parse", "HEAD"]);
        let every = every_right();
        write_record(&w, &format!("{first}.json"), &first, false, &every);
        r.commit("proofs/A.lean", "theorem a : True := ⟨⟩\n", "a proof");
        r.commit("xtask/src/win_dll.rs", "a\n", "the archive put together");
        let release = head(&w);
        // (the one below is on no branch of its own, but the release's has it)
        assert!(is_published(&w, &first));

        let files = ["proofs/A.lean", "xtask/src/win_dll.rs"];
        let asked = of_a_landing(files.into_iter(), |_| true);
        let asked: Vec<String> = asked.into_iter().map(|(_, row, _)| row).collect();
        assert!(
            asked
                .iter()
                .any(|r| r == "crate-tests xtask" || r.contains(" xtask"))
        );
        assert!(asked.iter().any(|r| r.ends_with("proofs/A.lean")));
        let looks = |row: &str| needs(row) == Needs::None;
        let sources = every.iter().map(|(row, _)| *row).filter(|row| looks(row));
        let sources: Vec<(&str, bool)> = sources.map(|row| (row, true)).collect();
        assert!(sources.len() > 15 && sources.iter().any(|(row, _)| *row == "lints"));

        let e = releasable(&w, &release).unwrap_err();
        assert!(
            e.contains("by what was right below it") && e.contains("lints: it did not run"),
            "{e}"
        );
        let landing: Vec<(&str, bool)> = asked.iter().map(|row| (row.as_str(), true)).collect();
        let of_landing = format!("{release}.landing.json");
        write_record(&w, &of_landing, &release, true, &landing);
        // (what looks at the sources and no landing asks)
        let of_below = |e: String| {
            e.split("by what was right below it")
                .nth(1)
                .unwrap()
                .to_string()
        };
        let e = of_below(releasable(&w, &release).unwrap_err());
        assert!(
            e.contains("abi-verify --keep-going: it did not run") && !e.contains("lints"),
            "{e}"
        );
        let own = format!("{release}.json");
        write_record(&w, &own, &release, false, &sources);
        let below = &first[..12];
        let line = format!(
            "all others: right on {below}, which is below it, has the same programs and other files: proofs/A.lean, xtask/src/win_dll.rs"
        );
        assert_eq!(releasable(&w, &release), Ok(vec![line.clone()]));

        // each of these has to be right here
        for row in ["crate-tests", "lints"] {
            let is_it = |r: &&(&str, bool)| r.0.starts_with(row);
            let but: Vec<_> = landing.iter().filter(|r| !is_it(r)).copied().collect();
            let but_own: Vec<_> = sources.iter().filter(|r| !is_it(r)).copied().collect();
            write_record(&w, &of_landing, &release, true, &but);
            write_record(&w, &own, &release, false, &but_own);
            let e = of_below(releasable(&w, &release).unwrap_err());
            let lacks: Vec<&str> = e.lines().filter(|l| l.starts_with("  ")).collect();
            let its = |l: &&str| l.trim_start().starts_with(row);
            assert!(!lacks.is_empty() && lacks.iter().all(its), "{e}");
        }
        write_record(&w, &of_landing, &release, true, &landing);
        // wrong here, in a release's build, though it was right below; until it's right here
        let programs = |needle: &str| *every.iter().find(|(r, _)| r.contains(needle)).unwrap();
        let (plain, random) = (programs("oracle freed").0, programs("oracle meta-fuzz").0);
        let mut mine = sources.clone();
        mine.push((plain, false));
        write_record(&w, &own, &release, false, &mine);
        let e = of_below(releasable(&w, &release).unwrap_err());
        assert!(
            e.contains("in 1 place(s)") && e.contains("oracle freed") && e.contains("too many"),
            "{e}"
        );
        write_record(
            &w,
            &format!("{release}.2.json"),
            &release,
            false,
            &[(plain, true)],
        );
        assert_eq!(releasable(&w, &release), Ok(vec![line.clone()]));
        // wrong here by random numbers, in a landing's record
        let numbers = format!("{release}.3.json");
        write_record(&w, &numbers, &release, true, &[(random, false)]);
        let mut record = Record::of_file(&dir(&w).join(&numbers), &release).unwrap();
        record.found.get_mut(random).unwrap().seed = Some(7);
        std::fs::write(dir(&w).join(&numbers), serde_json::to_vec(&record).unwrap()).unwrap();
        let e = of_below(releasable(&w, &release).unwrap_err());
        assert!(e.contains("oracle meta-fuzz"), "{e}");
        std::fs::remove_file(dir(&w).join(&numbers)).unwrap();
        assert!(releasable(&w, &release).is_ok());

        // a check that was wrong below and corrected here is right by the run here, and named
        let mut rows = every.clone();
        rows.iter_mut().find(|(r, _)| *r == plain).unwrap().1 = false;
        write_record(&w, &format!("{first}.json"), &first, false, &rows);
        let said = releasable(&w, &release).unwrap();
        assert!(
            said.len() == 2 && said[0].starts_with(plain) && said[1] == line,
            "{said:?}"
        );
        std::fs::remove_file(dir(&w).join(format!("{release}.2.json"))).unwrap();
        write_record(&w, &own, &release, false, &sources);
        assert!(
            releasable(&w, &release)
                .unwrap_err()
                .contains("oracle freed")
        );
        write_record(&w, &format!("{first}.json"), &first, false, &every);
        assert!(releasable(&w, &release).is_ok());

        // another program: nothing of what was right below it counts
        r.commit("ports/a/src/lib.rs", "b\n", "another program");
        let another = head(&w);
        write_record(
            &w,
            &format!("{another}.landing.json"),
            &another,
            true,
            &landing,
        );
        write_record(&w, &format!("{another}.json"), &another, false, &sources);
        let e = releasable(&w, &another).unwrap_err();
        assert!(!e.contains("by what was right below it"), "{e}");
    }

    /// spec 035 FR34: a commit above a release that changes only the tests at the end of a source makes the same programs, and what was right there
    /// counts. It doesn't where anything else is another text: a line above them, by which what comes after it has another number, or something
    /// behind them.
    #[test]
    fn the_tests_of_a_source_are_in_no_program() {
        let r = of_this_lean("tests-of-a-source");
        let (w, file) = (r.dir(), "ports/a/src/lib.rs");
        let tests = "#[cfg(test)]\nmod tests {\n    const A: &str = \"}\";\n}\n";
        r.commit(file, &format!("pub fn a() {{}}\n\n{tests}"), "a program");
        let release = head(&w);
        let is_same = |file: &str, text: &str| {
            r.commit(file, text, "above it");
            let same = same_programs(&w, &release, &head(&w)).is_some();
            r.commit(file, &format!("pub fn a() {{}}\n\n{tests}"), "as it was");
            same
        };
        let other = "#[cfg(test)]\nmod tests {\n    /* } */\n    #[test]\n    fn b() {}\n}\n";
        assert!(is_same(file, &format!("pub fn a() {{}}\n\n{other}")));
        for text in [
            format!("pub fn b() {{}}\n\n{tests}"),
            format!("\npub fn a() {{}}\n\n{tests}"),
            format!("pub fn a() {{}}\n\n{other}\npub fn b() {{}}\n"),
            format!("pub fn a() {{}}\n\n{other}// b\n"),
            "pub fn a() {}\n\nmod tests {\n    const A: u8 = 0;\n}\n".to_string(),
            "pub fn a() {}\n\n#[cfg(test)]\nmod others {}\n".to_string(),
            "pub fn a() {}\n\n#[cfg(test)]\nmod tests;\n".to_string(),
            "pub fn a() {}\n".to_string(),
            format!("pub fn a( {{}}\n\n{tests}"),
        ] {
            assert!(!is_same(file, &text), "{text}");
        }
        // a file that's no Rust, and one that wasn't there
        for (file, text) in [("ports/a/src/a.txt", tests), ("ports/a/src/b.rs", tests)] {
            r.commit(file, text, "a new file");
            assert!(same_programs(&w, &release, &head(&w)).is_none(), "{file}");
        }
    }

    /// spec 035 FR34: what was right on a commit above a release counts once a branch that's published has it, not on the shared copy's own ones; until
    /// then the refusal names the commit.
    #[test]
    fn what_was_right_where_nobody_else_sees_it_counts_for_no_release() {
        let r = of_this_lean("hidden");
        let (w, git) = (r.dir(), crate::commits::tests::git);
        let release = head(&w);
        let every = every_right();
        write_record(&w, &format!("{release}.json"), &release, false, &every[1..]);
        r.commit("xtask/src/a.rs", "a\n", "the check corrected");
        let above = git(&w, &["rev-parse", "HEAD"]);
        write_record(&w, &format!("{above}.json"), &above, false, &every[..1]);
        let record = Record::read(&w, &above, false);
        for branch in [None, Some("wip/a"), Some("ready/lean-a")] {
            if let Some(branch) = branch {
                git(
                    &w,
                    &["push", "-q", "origin", &format!("HEAD:refs/heads/{branch}")],
                );
                git(&w, &["fetch", "-q", "origin"]);
            }
            let e = releasable(&w, &release).unwrap_err();
            assert!(e.contains("1 place(s)") && e.contains("published"), "{e}");
            assert!(e.contains(every[0].0) && e.contains(&above[..12]), "{e}");
            assert!(!has_programs_of(&w, &release, &record));
        }
        git(
            &w,
            &[
                "push",
                "-q",
                "origin",
                "HEAD:refs/heads/lean-4.0.0-slean.1.0",
            ],
        );
        git(&w, &["fetch", "-q", "origin"]);
        assert_eq!(releasable(&w, &release).map(|said| said.len()), Ok(1));
        assert!(has_programs_of(&w, &release, &record));
    }

    /// spec 035 FR34: random numbers that were wrong in a landing's record of a release's commit, or of one above it with the same programs,
    /// hold the release until a record was right with them, a landing's too; those of a release's own build until such a build was. Nothing
    /// else that a landing's record says is asked, right or wrong.
    #[test]
    fn a_landings_random_numbers_hold_a_release() {
        let r = of_this_lean("numbers");
        let w = r.dir();
        let release = head(&w);
        let every = every_right();
        write_record(&w, &format!("{release}.json"), &release, false, &every);
        assert_eq!(releasable(&w, &release), Ok(vec![]));
        r.commit("engines/slean-oracle/data/a.txt", "1\n", "a list");
        let above = head(&w);
        r.commit("ports/a/src/lib.rs", "a\n", "another program");
        let another = head(&w);
        let row = |needle: &str| *every.iter().find(|(row, _)| row.contains(needle)).unwrap();
        let (random, plain) = (row("oracle meta-fuzz").0, row("spec-check").0);
        let mut files = 0;
        let mut on = |commit: &str, landing: bool, row: &str, right: bool, seed: Option<u64>| {
            files += 1;
            let name = format!("{commit}.{files}.json");
            write_record(&w, &name, commit, landing, &[(row, right)]);
            let mut record = Record::of_file(&dir(&w).join(&name), commit).unwrap();
            record.found.get_mut(row).unwrap().seed = seed;
            let text = serde_json::to_vec(&record).unwrap();
            std::fs::write(dir(&w).join(&name), text).unwrap();
        };
        let holds = || match releasable(&w, &release) {
            Ok(_) => false,
            Err(why) => why.contains("1 place(s)") && why.contains("oracle meta-fuzz"),
        };
        on(&release, true, plain, false, None);
        on(&another, true, random, false, Some(3));
        assert!(!holds());
        // wrong above it alone
        on(&above, true, random, false, Some(4));
        assert!(holds());
        on(&above, true, random, true, Some(4));
        assert!(!holds());
        // wrong on the release itself: right with other numbers, or on another program, is no answer
        on(&release, true, random, false, Some(5));
        assert!(holds());
        on(&release, true, random, true, Some(6));
        on(&another, false, random, true, Some(5));
        assert!(holds());
        on(&above, true, random, true, Some(5));
        assert!(!holds());
        // wrong above it, and with a release's build
        on(&above, true, random, false, Some(7));
        assert!(holds());
        on(&above, false, random, true, Some(7));
        assert!(!holds());
        on(&release, false, random, false, Some(8));
        on(&above, true, random, true, Some(8));
        assert!(holds());
        on(&above, false, random, true, Some(8));
        assert_eq!(releasable(&w, &release).unwrap().len(), 1);
    }

    /// spec 004 FR93: what random numbers found and somebody has answered by hand is no longer in a release's way.
    #[test]
    fn a_case_answered_by_hand_holds_no_release() {
        let Some((seed, check, case)) = reds::one_by_hand() else {
            return;
        };
        let of = |cases: &[&str]| Found {
            right: false,
            said: "1 differs".into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: Some(seed),
            cases: Some(slean_oracle::asked::Cases {
                asked: "a".into(),
                wrong: cases.iter().map(|c| c.to_string()).collect(),
                left_out: Default::default(),
            }),
        };
        let stands = |row: &str, cases: &[&str]| unanswered(&[(row.into(), of(cases))]).count();
        assert_eq!(stands(check, &[case]), 0);
        assert_eq!(stands(check, &[case, "another.lean 1"]), 1);
        assert_eq!(stands("a row", &[case]), 1);

        // and the cycle doesn't ask the check with these numbers for ever (spec 004 FR89)
        let ended = |cases: &[&str]| {
            let found = BTreeMap::from([(check.to_string(), of(cases))]);
            let record = Record {
                commit: "c".into(),
                found,
                ..Record::default()
            };
            let said = found_in(&serde_json::to_vec(&record).unwrap(), "m", false);
            // (nor does a machine that has that record, where it's given no numbers)
            let again = asked_again(check, record.of(check, None));
            (said[0].1.ended, said[0].1.seed, again)
        };
        assert_eq!(ended(&[case]), (Ended::Right, Some(seed), None));
        let with_another = ended(&[case, "another.lean 1"]);
        assert_eq!(with_another, (Ended::Wrong, Some(seed), Some(seed)));
    }

    /// spec 035 FR34, spec 036 FR15: a release that has another's answers takes what was found of that one's commit, where nothing but its values
    /// differs, and what's of its own has to have been right on itself. With one file more changed it takes nothing.
    #[test]
    fn a_release_with_anothers_answers_takes_its_checks() {
        use crate::commits::tests::git;
        use crate::same_but_release::{HEADER, VALUES};
        let r = crate::commits::tests::Repo::new("twin");
        let w = r.dir();
        std::fs::write(w.join(".git/info/exclude"), "target/\n").unwrap();
        std::fs::create_dir_all(dir(&w)).unwrap();
        let answers = slean_base::lean_release::ANSWERS_AS;
        let (minor, patch) = answers.rsplit_once('.').unwrap();
        let next = format!("{minor}.{}", patch.parse::<u32>().unwrap() + 1);
        let release = |version: &str, answers: &str| {
            let header = crate::release_src::slean_version_h(version).unwrap();
            let at = w.join(HEADER);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, header).unwrap();
            let values = format!(
                "pub const VERSION: &str = \"{version}\";\npub const ANSWERS_AS: &str = {answers};\n"
            );
            r.commit(VALUES, &values, "a release");
            head(&w)
        };
        let first = release(answers, "VERSION");
        write_record(&w, &format!("{first}.json"), &first, false, &every_right());
        let second = release(&next, &format!("\"{answers}\""));
        let there = BTreeSet::from([first.clone()]);
        let says = |commit: &str| as_its_twin(&w, commit, &there);
        // (one of the other's that's beside this one, as a commit with another message is, counts once it's published)
        let of_first = |what: &str| git(&w, &["rev-parse", &format!("{first}{what}")]);
        let beside = git(
            &w,
            &[
                "commit-tree",
                &of_first("^{tree}"),
                "-p",
                &of_first("^"),
                "-m",
                "read",
            ],
        );
        git(&w, &["update-ref", "refs/remotes/origin/wip/a", &beside]);
        let hidden = BTreeSet::from([beside.clone()]);
        let e = as_its_twin(&w, &second, &hidden).unwrap_err();
        assert!(e.contains(&beside[..12]) && e.contains("published"), "{e}");
        git(&w, &["update-ref", "refs/remotes/origin/lean-a", &beside]);
        let e = as_its_twin(&w, &second, &hidden).unwrap_err();
        assert!(
            e.contains(&second[..12]) && e.contains("it did not run"),
            "{e}"
        );
        // each line of what's a release's own is one that a release waits for (a branch whose official Lean writes no exports runs none for them)
        let is_there = |row: &str| rows(|when| when != Main).any(|(_, listed, _)| listed == row);
        let (own, gone): (Vec<&str>, Vec<&str>) = OF_ITS_OWN.iter().partition(|r| is_there(r));
        // (nor does the arena run there, whose files are exports)
        let is_an_arena = |(_, listed, _): (_, &str, _)| listed.starts_with("oracle arena ");
        let has_exports = rows(|when| when != Main).any(is_an_arena);
        assert!(gone.is_empty() || gone == ["export-diff"] && !has_exports);
        let own: Vec<(&str, bool)> = own.into_iter().map(|row| (row, true)).collect();
        let e = says(&second).unwrap_err();
        let all = format!("{} place(s)", own.len());
        assert!(e.contains(&all) && e.contains("it did not run"), "{e}");
        write_record(&w, &format!("{second}.json"), &second, false, &own[1..]);
        assert!(says(&second).unwrap_err().contains("1 place(s)"));
        write_record(&w, &format!("{second}.2.json"), &second, false, &own[..1]);
        let said = says(&second).unwrap();
        assert!(said.last().unwrap().contains(&first[..12]), "{said:?}");
        // one of its own that was wrong is right by a commit above with the same programs
        write_record(&w, &format!("{second}.json"), &second, false, &own[2..]);
        assert!(says(&second).is_err());
        r.commit("xtask/src/a.rs", "a\n", "the check corrected");
        let above = head(&w);
        write_record(&w, &format!("{above}.json"), &above, false, &own[1..2]);
        let with = BTreeSet::from([first.clone(), above.clone()]);
        let said = as_its_twin(&w, &second, &with).unwrap();
        assert!(said[0].contains(&above[..12]), "{said:?}");
        git(&w, &["reset", "-q", "--hard", &second]);
        write_record(&w, &format!("{second}.json"), &second, false, &own[1..]);
        // the other's own checks have to be whole
        let but: Vec<(&str, bool)> = every_right()[1..].to_vec();
        write_record(&w, &format!("{first}.json"), &first, false, &but);
        assert!(says(&second).unwrap_err().contains("1 place(s)"));
        write_record(&w, &format!("{first}.json"), &first, false, &every_right());
        r.commit("ports/a/src/lib.rs", "a\n", "a program");
        let more = head(&w);
        write_record(&w, &format!("{more}.json"), &more, false, &own);
        assert!(says(&more).unwrap_err().contains("values alone"));
    }

    /// spec 004 FR79, spec 035 FR34: what was right on a commit is right on one with the same files and another message, for a landing and for
    /// a release; not on one with another file, whatever its record's name says.
    #[test]
    fn a_commit_with_the_same_files_was_checked() {
        let r = of_this_lean("same-files");
        let (w, git) = (r.dir(), crate::commits::tests::git);
        let base = head(&w);
        r.commit("ports/a/src/lib.rs", "a\n", "a program");
        let checked = head(&w);
        write_record(
            &w,
            &format!("{checked}.json"),
            &checked,
            false,
            &every_right(),
        );
        assert_eq!(releasable(&w, &checked), Ok(vec![]));
        assert_eq!(right(&w, &base, &checked), Ok(()));

        git(&w, &["commit", "-q", "--amend", "-m", "a program, read"]);
        let read = head(&w);
        assert_ne!(read, checked);
        assert_eq!(releasable(&w, &read), Ok(vec![]));
        assert_eq!(right(&w, &base, &read), Ok(()));

        std::fs::write(w.join("ports/a/src/lib.rs"), "b\n").unwrap();
        git(
            &w,
            &["commit", "-q", "-a", "--amend", "-m", "a program, read"],
        );
        assert!(releasable(&w, &head(&w)).is_err());
        assert!(right(&w, &base, &head(&w)).is_err());
    }

    /// spec 035 FR34: what a release's archive is built with, by its path; and none of this tree's crates is built with what isn't: no
    /// `Cargo.toml` depends on such a crate but for tests, and what a source takes a file from there for is a test.
    #[test]
    fn what_a_release_is_built_with_is_known() {
        use crate::util::is_built_with;
        for file in [
            "crates/a/src/lib.rs",
            "engines/slean-rt/src/tests.rs",
            "engines/slean-rt/Cargo.toml",
            "engines/slean-oracle-of-another/src/lib.rs",
            "ports/lean-types/src/lake/tests/a.rs",
            "ports/a/tests",
            "Cargo.toml",
            "Cargo.lock",
            ".cargo/config.toml",
            "rust-toolchain.toml",
            "stdlib/src/Init/Prelude.lean",
        ] {
            assert!(is_built_with(file), "{file}");
        }
        for file in [
            "engines/slean-oracle/data/depths.txt",
            "engines/slean-oracle/src/lib.rs",
            "engines/slean-test-env/src/lib.rs",
            "engines/slean-rt/tests/lean/process.lean.out.expected",
            "xtask/src/checks.rs",
            "perf/instructions.tsv",
            "tests/lean/a.lean",
            "specs/a.md",
            "Cargo.toml.md",
        ] {
            assert!(!is_built_with(file), "{file}");
        }

        let root = crate::util::repo_root();
        let root = root.canonicalize().unwrap();
        let mut files = vec![];
        for of in ["crates", "engines", "ports"] {
            crate::util::walk(&root.join(of), &mut files);
        }
        let (mut crates, mut taken) = (0, 0);
        for f in &files {
            let rel = |f: &Path| {
                f.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            };
            let file = rel(f);
            if !is_built_with(&file) {
                continue;
            }
            if file.ends_with("/Cargo.toml") {
                crates += 1;
                let text = std::fs::read_to_string(f).unwrap();
                for part in text
                    .split("\n[")
                    .filter(|p| !p.starts_with("dev-dependencies"))
                {
                    let names = ["slean-oracle", "slean-test-env"]
                        .iter()
                        .any(|n| part.contains(n));
                    assert!(!names, "{file}: [{part}");
                }
            }
            if !file.ends_with(".rs") {
                continue;
            }
            let text = std::fs::read_to_string(f).unwrap();
            for with in ["include_str!(", "include_bytes!(", "include!(", "#[path ="] {
                for (at, _) in text.match_indices(with) {
                    let name = text[at + with.len()..].trim_start().strip_prefix('"');
                    let Some(name) = name.and_then(|n| n.split('"').next()) else {
                        continue;
                    };
                    let Ok(is) = f.parent().unwrap().join(name).canonicalize() else {
                        continue;
                    };
                    taken += 1;
                    // (a crate's own unit tests are at its end, in a module for them)
                    let before = text[..at].rsplit("#[cfg(test)]").next().unwrap();
                    let in_a_test =
                        before.len() < at && before.lines().take(3).any(|l| l.starts_with("mod "));
                    assert!(is_built_with(&rel(&is)) || in_a_test, "{file}: {name}");
                    // (a source's tests are part of its text: `same_programs`)
                    let is_text = with.starts_with("include_") && name.ends_with(".rs");
                    let in_its_tests = without_its_tests(&text).is_some_and(|b| b.len() < at);
                    assert!(
                        !is_text || in_a_test || in_its_tests,
                        "{file}: the text of {name}"
                    );
                }
            }
        }
        assert!(
            crates > 30 && taken > 5,
            "{crates} crates, {taken} files taken"
        );
    }

    /// spec 004 FR82: every check is in one part of N, whatever N is, in its lane's order; what goes by counted instructions is in the
    /// first, and no part has much more to do than its share.
    #[test]
    fn every_check_is_in_one_part() {
        for lane in [Lean, Lake, Code, Alone] {
            let of = |(row, runs): &(&'static str, Runs)| match runs {
                Full(l, minutes, _) if *l == lane => Some((*row, *minutes)),
                _ => None,
            };
            let rows: Vec<(&str, u64)> = TABLE.iter().filter_map(of).collect();
            let all: u64 = rows.iter().map(|(_, m)| m).sum();
            let longest = rows.iter().map(|(_, m)| *m).max().unwrap();
            for n in [1, 2, 3, 5, 8] {
                let parts: Vec<_> = (1..=n).map(|k| dealt(rows.clone(), (k, n))).collect();
                let mut together = parts.concat();
                let mut there = rows.clone();
                (together.sort(), there.sort());
                assert_eq!(together, there, "{lane:?} in {n} parts");
                for (k, part) in parts.iter().enumerate() {
                    let at = |r: &(&str, u64)| rows.iter().position(|x| x == r);
                    assert!(part.is_sorted_by_key(at), "{part:?}");
                    assert!(k == 0 || !part.iter().any(|(row, _)| counts(row)));
                    let minutes: u64 = part.iter().map(|(_, m)| m).sum();
                    let share = all / n as u64 + longest;
                    assert!(
                        lane == Alone || minutes <= share,
                        "{lane:?} {k}/{n}: {minutes}"
                    );
                }
            }
        }
        assert_eq!(part_named("2/3"), Ok((2, 3)));
        for wrong in ["0/3", "4/3", "1", "a/b", "1/0"] {
            assert!(part_named(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 004 FR82, FR85: a record is its commit's own, and is there again after it was written; a check that ends well is
    /// wrong all the same when a process of it crashed, and one that fails says what it said last.
    #[test]
    fn a_check_is_wrong_when_a_process_of_it_crashed() {
        let root = std::env::temp_dir().join(format!("slean-full-check-{}", std::process::id()));
        std::fs::create_dir_all(dir(&root)).unwrap();
        let mut r = Record::read(&root, "abc", false);
        let left = "12: lean A.lean: INTERNAL PANIC: x\n";
        assert_eq!(crashes("lake-ram-check", left).len(), 1);
        assert!(crashes("lake-ram-check", "").is_empty());
        for (check, end) in ASKED_FOR {
            assert!(
                TABLE.iter().any(|(row, _)| row.starts_with(check)),
                "{check}"
            );
            assert!(crashes(check, end).is_empty());
        }
        // (a line as slean leaves it: of an end that stock Lean's process has on such a file, and of one that it never has)
        let of = |how: &str| {
            let at = "7 in /tmp/slean-mutant-fuzz-3/1901: /t/bin/lean replace.lean";
            crashes("mutant-fuzz --slean {lean}", &format!("{at}: {how}: x\n")).len()
        };
        let abi = "a check of slean's own failed: libc++abi";
        let ends = [
            "stack overflow",
            "INTERNAL PANIC",
            abi,
            "ended by a signal",
            "Rust panic",
        ];
        assert_eq!(ends.map(of), [0, 0, 0, 0, 1]);
        // (a function that nobody has the code of, which one scenario has a parser run: not another one that a program calls)
        let unprovided = |f: &str| {
            let left = format!(
                "7 in /r/eager/evaluated_as_it_comes/w: /t/bin/lake build: {abi}: terminating due to uncaught exception of type lean::exception: Could not find \
                 native implementation of external declaration '{f}' (symbols 'lp_adversarial_{f}___boxed' or 'lp_adversarial_{f}').\n"
            );
            crashes("oracle slean-tests --strict --filter (.slean,", &left).len()
        };
        assert_eq!(["nobodys", "deep"].map(unprovided), [0, 1]);
        // (a program that reads what it has freed is what `oracle freed` looks for)
        let freed = |how: &str| {
            let left = format!(
                "7 in /l/tests/elab: /t/bin/lean --run /w/freed.lean /l/tests/elab/a.lean /s/li: {how}: /s/lib/lean\n"
            );
            crashes("oracle freed --strict", &left).len()
        };
        let ends = ["runs on another toolchain", "ended by a signal"];
        assert_eq!(ends.map(freed), [0, 1]);
        let found = Found {
            right: false,
            said: "1 process(es) crashed".into(),
            secs: 1,
            gib: 0.5,
            beside: None,
            seed: None,
            cases: None,
        };
        r.found.insert("a".into(), found);
        r.write(&root).unwrap();
        assert!(!Record::read(&root, "abc", false).found["a"].right);
        std::fs::copy(
            Record::at(&root, "abc", false),
            Record::at(&root, "def", false),
        )
        .unwrap();
        assert!(
            Record::read(&root, "def", false).found.is_empty(),
            "another commit's record"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 004 FR81: the full check starts without what an earlier slean kept; the cores and what isn't slean's stay.
    #[test]
    fn a_full_check_forgets_what_an_earlier_slean_cached() {
        let home = std::env::temp_dir().join(format!("slean-forget-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&home);
        for cache in Cache::ALL {
            std::fs::create_dir_all(cache.dir_in(&home).join("k")).unwrap();
        }
        std::fs::create_dir_all(home.join("slean/lean-src")).unwrap();
        let forget = || forget_earlier_slean(|c| Some(c.dir_in(&home)));
        forget().unwrap();
        let left = std::fs::read_dir(home.join("slean")).unwrap().flatten();
        let mut left: Vec<_> = left.map(|e| e.file_name().into_string().unwrap()).collect();
        left.sort();
        assert_eq!(left, ["dev-core", "lake-lanes", "lean-src"]);
        assert!(Cache::DevCores.dir_in(&home).join("k").is_dir());
        forget().unwrap();
        let _ = std::fs::remove_dir_all(&home);
    }
}
