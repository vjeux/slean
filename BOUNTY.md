# $100 Soundness Bug Bounty ($1,000 Pool)

I will pay **$100** for any standalone Lean file where the latest `slean` release lets you prove `False` (or smuggle an unsound declaration past the kernel) when official Lean 4 rejects it — up to **10 distinct bugs ($1,000 total)**.

## How to qualify ($100)

Submit a **single standalone `.lean` file** using the **standard `Init` prelude** (no `prelude` keyword, no external imports) that defines `theorem boom : False` (or an invalid declaration) such that, when run via `lean file.lean` with default flags in a clean environment:

1. The latest `slean` release exits `0` **and** `#print axioms boom` shows only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), **and**
2. The matching official Lean 4 release rejects the file (or official `leanchecker` rejects the `.olean` that `slean` produced).

**Hidden cheat axioms also qualify:** a file using `sorry`, `native_decide`, or a custom `axiom` where official Lean 4's `#print axioms` reports it, but `slean`'s `#print axioms` omits it.

## Not eligible

- Files that disable the standard prelude (must use the standard `Init` prelude — no `prelude` keyword).
- Valid proofs that official Lean 4 rejects only due to `maxHeartbeats`, `maxRecDepth`, kernel evaluation-limit refusals (e.g., `Nat.pow` or `Nat.shiftLeft` exponent `> 2^32`), warnings/linters, or syntax/elaborator differences.
- False rejections (`slean` rejecting valid code), crashes, panics, hangs, timeouts, performance differences, or diagnostic-text differences (still welcome as regular GitHub issues).
- Anything using `unsafe`, `implemented_by`, `csimp`, `extern` / C FFI, `IO`, `import Lean` / metaprogramming `Environment` hacks, or non-default `--trust` flags.
- Duplicates of the same underlying root cause, already-reported issues, bugs already fixed on `main`, or soundness bugs also present in official Lean 4 itself.

## Rules

- **Latest release only:** must reproduce on the latest published `slean` release against the exact matching official Lean 4 version (`v4.33.1`–`v4.37.0`) with default flags.
- **One bounty per distinct root cause:** first valid report of each distinct root cause wins, capped at **10 bugs ($1,000 total)**. Maintainer has final say on root-cause deduplication.
- **How to claim:** open a GitHub issue on [vjeux/slean](https://github.com/vjeux/slean/issues) with `slean --version`, `lean --version`, the standalone `.lean` file, the exact command run, and both outputs.
