# Specs

A spec records a contract slean has agreed to keep, and the tests that hold it to that contract. It is how a requirement survives refactors, rewrites and new contributors: if a change breaks a requirement, a test cited by the spec fails, and CI refuses the change.

Each spec has numbered requirements (in RFC 2119 terms), a verification plan naming the tests that hold them, and a decision log.

## Layout

```
specs/
  README.md              this file
  TEMPLATE.md            copy it to start a spec
  001-compatibility/spec.md
  002-port-structure/spec.md
  ...
```

- One directory per spec, `NNN-slug/`, holding `spec.md` and, while it is being built, an optional `plan.md`.
- Numbers are 3 digits, assigned in order and never reused.
- Number ranges by owner:
  - 001–009 cross-cutting (coordinator)
  - 010–019 kernel, runtime, IR, olean/db
  - 020–029 elaborator, Meta, tactics, `grind`, parser
  - 030–039 build, Lake, server
  - 040–049 oracle and benchmarks

## A spec

Every `spec.md` starts with one header line:

```
**ID**: `NNN-slug` · **Created**: YYYY-MM-DD · **Status**: Draft | Active · **Decider**: vjeux · **Owner**: <track> · **Builds on**: spec NNN, …
```

Then these sections, in this order:

1. **Intent**: what the spec is for and what changes for a user, in plain words.
2. **Terms** (optional): words the requirements use in a precise sense.
3. **Requirements**: one bullet per requirement, `- **FR<n> — <title>.** <text>`, using the RFC 2119 keywords (MUST, MUST NOT, SHOULD, MAY) in capitals. Each requirement is one testable promise.
4. **Verification plan**: a table, `| Req | Verification | Level |`, with one row per requirement.
5. **Decision log**: `### DEC-<n> — <title>`, each giving the decision, why, the alternatives rejected, and the date.
6. **Open questions** (optional): `- **OQ<n> — <question>.**`

## Verification entries

Each entry in a Verification cell is in backticks and must name something that exists:

| Entry | Meaning |
|---|---|
| `` `some_test_name` `` | a Rust `#[test]` function, or a doctest, of that name in the repository |
| `` `xtask <command>` `` | a `cargo xtask` subcommand |
| `` `oracle <corpus>` `` | an oracle corpus or gate (`cargo xtask oracle <corpus>`) |
| `` `ci <check>` `` | a CI job or step of that name |
| `` `review: <what>` `` | a manual check, allowed only for a requirement marked *(review)* |

The level column says what kind of evidence it is: unit, integration (Lean's tests, lean-bench), corpus (Mathlib, the arena), CI, or review.

## Rules

- **Decisions are recorded here.** Specs are the source of truth. A decision vjeux makes or agrees to, in any conversation, is recorded in the relevant spec, as a requirement change or a DEC entry quoting it with the date. It is committed before anyone is told to act on it, and a new spec is added when none fits. Notes, memory and chat are not authoritative: where they disagree with a spec, the spec wins and they get corrected.
- **Current state only.** A spec describes what holds now. When a requirement or decision changes, it is edited in place; when one no longer applies, it is deleted, and a spec that no longer applies is deleted. No superseded or retired entries and no account of how things changed: git keeps the history.
- **Numbers don't move.** Tests cite requirement numbers, so a requirement keeps its number while it exists, and a new one takes the next number after the highest the spec has used.
- **Tests cite what they protect.** A test that exists because of a requirement says so in its doc comment: `/// spec 003 FR4: constructors take their fields by value.`
- **Every regression gets a requirement and a test.** A fix for a bug lands with a test cited from a spec's Verification plan, adding a requirement when none covers it. A bug that can come back unnoticed isn't fixed.
- **Status.** A **Draft** spec may have `TODO` in its Verification cells. An **Active** spec may not: every requirement has at least one entry that resolves.
- **Changing a spec** is a decision: vjeux decides, and the change is recorded as above.
- **Design documents** (`PORT-DESIGN.md`, `SAFETY.md`, `INCREMENTAL.md` and the like) explain how and why. The spec states what must hold. Where a design document and a spec disagree, the spec wins.

## The check

`cargo xtask spec-check` runs in CI and fails the build when:
- a spec directory or header is malformed, or a status isn't one of the allowed values;
- requirement or decision numbers repeat within a spec;
- an Active spec has a requirement without a Verification row, or a row entry that doesn't resolve (a missing test, xtask command, oracle corpus or CI step);
- code cites `spec NNN FR<n>` for a spec or requirement that doesn't exist;
- a "Builds on" reference points at a missing spec.

It prints a coverage table, and `--json` feeds the oracle's scoreboard.
