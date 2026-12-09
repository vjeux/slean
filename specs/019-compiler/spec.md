**ID**: `019-compiler` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 001, spec 002, spec 016

# The compiler: exact output

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in all capitals, as shown here.

## Intent

slean-compiler ports Lean's code generator (`Lean/Compiler/LCNF`, `Lean/Compiler/IR`, `Lean/Compiler/*.lean`) line for line, module by module, whole pass groups per batch. What it produces must be what Lean produces, byte for byte: the IR and C it emits and the compiler data it stores into `.olean` files. LCNF's declarations escape to Lean (PhaseExt saves them, user passes may run between ported ones), so they stay Lean objects; only the passes' internal state is plain Rust.

## Terms

- **LCNF objects**: `Decl`, `Code`, `LetDecl`, `FunDecl`, `Param`, `Alt`, `Arg`, `LetValue` and the other values of `Lean/Compiler/LCNF/Basic.lean`, read and built through lean-types' generated views.
- **Pass-internal state**: data a pass builds and drops itself (Simp's state, the analyses of JoinPoints and ElimDeadBranches, Specialize's caches), never stored nor passed to Lean code.
- **Batch**: a group of whole modules ported together, switched off until its landing gate (spec 004 FR3).

## Requirements

- **FR1 — Exact output.** For every module of Lean's own build, the `.ir` and `.c` files and the compiler data in `.olean` files (PhaseExt's LCNF declarations, the IR extension) MUST be byte-identical to Lean's, with ports on (spec 001 FR3).
- **FR2 — LCNF objects as views, sharing preserved.** Ported functions MUST read and build LCNF objects through lean-types views, and MUST keep Lean's sharing: where Lean returns an argument unchanged (`update…!`'s pointer-equality checks, `if ptrEq …`), the port returns the same object, so the object graphs that reach `.olean` files are the same.
- **FR3 — Pass-internal state in Rust.** A pass's internal state MAY be plain Rust; it MUST NOT be stored where Lean code reads it, and what the pass computes from it MUST equal Lean's (iteration orders included: hash maps keyed as Lean's are iterated in Lean's order where the order is observable).
- **FR4 — Swapped like any port.** Each ported declaration MUST be an `export!` entry (spec 016), so that `SLEAN_RUST` switches it off and `SLEAN_RUST_CHECK` compares it call by call with Lean's original; a batch's entries stay in `ports.pending.txt` until its gate passes.

## Verification plan

| Req | Test | Kind |
|---|---|---|
| FR1 | TODO: the byte-identical diff of `.ir`, `.c` and `.olean` outputs of Lean's own build with ports on, run at each batch's gate | integration |
| FR2 | TODO: check mode on the coverage-selected tests of each batch's modules (structural comparison), with the FR1 diff for sharing | integration |
| FR3 | TODO: the FR1 diff and check mode | integration |
| FR4 | `oracle lean-tests` with each batch's modules in `--gate-check` | integration |

## Decision log

### DEC-1 — LCNF objects stay Lean objects

PORT-DESIGN.md makes data that never escapes to Lean code plain Rust. LCNF declarations escape: PhaseExt saves them into `.olean` files, whose writer keeps the object graph's sharing by pointer, and passes registered by users run between ported ones. A Rust representation with a codec at the boundaries would rebuild objects and change the sharing (`.olean` bytes) unless the encoder tracked every node's origin, and would convert at every pass while the port is partial. So LCNF objects stay Lean objects behind views (FR2), and only pass-internal state is Rust (FR3). 2026-12-08.
