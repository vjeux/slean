# $100 Soundness Bug Bounty ($2,000 Pool)

I will pay **$100** for any standalone Lean file where the latest `slean` release lets you prove `False` (or anything else that is false, or hide a cheat axiom) when official Lean 4 rejects it — up to **20 distinct bugs ($2,000 total)**. 13 are taken, so 7 are left. (On December 23, 2026, when the first 10 were taken, I extended the bounty by another 10.)

## How to qualify ($100)

Submit a **single standalone `.lean` file** using the **standard `Init` prelude** (no `prelude` keyword, no external imports) that proves `theorem boom : False` such that, when run via `lean file.lean` with default flags in a clean environment:

1. The latest `slean` release exits `0`, really has `boom` (it also accepts `theorem uses : False := boom` right after it), **and** `#print axioms boom` shows only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), **and**
2. The matching official Lean 4 release rejects the file (or official `leanchecker` rejects the `.olean` that `slean` produced).

If `slean` accepts some other false statement, prove its negation in the same file and combine the two into `boom : False`. If `slean` doesn't accept that negation, the statement isn't false in `slean`, and it doesn't qualify.

**Hidden cheat axioms also qualify:** a theorem that `slean` accepts with a proof that uses `sorry`, `native_decide`, or a custom `axiom`, where official Lean 4's `#print axioms` reports it but `slean`'s omits it. If the proof `slean` built doesn't use the axiom, nothing is hidden, and it doesn't qualify.

## Not eligible

- True statements: a theorem that official Lean 4 accepts with another proof, even if it rejects the submitted one, and declarations that let you prove nothing false (still welcome as regular GitHub issues). This applies to reports filed after December 22, 2026.
- Different but valid results: files where `slean` and official Lean 4 turn the same source into different terms and `slean`'s kernel is right to accept its own. For example, `first`, `try`, `grind`, `simp` or instance search takes another path, so a definition gets another value or doesn't use an axiom. These are real bugs, and very welcome as regular GitHub issues.
- Files that disable the standard prelude (must use the standard `Init` prelude — no `prelude` keyword).
- Valid proofs that official Lean 4 rejects only due to `maxHeartbeats`, `maxRecDepth`, kernel evaluation-limit refusals (e.g., `Nat.pow` or `Nat.shiftLeft` exponent `> 2^32`), warnings/linters, or syntax/elaborator differences.
- False rejections (`slean` rejecting valid code), crashes, panics, hangs, timeouts, performance differences, or diagnostic-text differences (still welcome as regular GitHub issues).
- Anything using `unsafe`, `implemented_by`, `csimp`, `extern` / C FFI, `IO`, `import Lean` / metaprogramming `Environment` hacks, or non-default `--trust` flags.
- Duplicates of the same underlying root cause, already-reported issues, bugs already fixed on `main`, or soundness bugs also present in official Lean 4 itself. If the matching official Lean 4 release computes the same wrong value, the bug counts as present in official Lean 4, even if only `slean` accepts the file. This applies to reports filed after #52.

## Rules

- **Latest release only:** must reproduce on the latest published `slean` release against the exact matching official Lean 4 version (`v4.33.1`–`v4.37.0`) with default flags.
- **One bounty per distinct root cause:** first valid report of each distinct root cause wins, capped at **20 bugs ($2,000 total)**. Maintainer has final say on root-cause deduplication.
- **How to claim:** open a GitHub issue on [vjeux/slean](https://github.com/vjeux/slean/issues) with `slean --version`, `lean --version`, the standalone `.lean` file, the exact command run, and both outputs.
