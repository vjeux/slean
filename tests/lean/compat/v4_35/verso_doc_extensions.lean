import Lean

/-
spec 036 FR5 (Layer 2): Lean v4.35 Verso docstring extensions (Lean/Elab/DocString.lean). A role
takes its `TSyntaxArray `inline` content, a code block its `StrLit`, a directive its
`TSyntaxArray `block` content and a command none; `genWrapper` reads their arguments with
`getPositional`, `getNamed`, `getFlag` and `getMany`, and `done` reports the leftovers. A code
suggestion provider's type must be exactly `StrLit → DocM (Array CodeSuggestion)`. References are
the strings' contents, unchecked; part metadata is an error with a hint; a module docstring's
headers nest at most one level deeper than the deepest so far. (v4.36 passes views, `VersoCode`
and `VersoCodeBlock`, and checks reference names.)
-/

open Lean Elab Doc

set_option doc.verso true
set_option doc.verso.suggestions false

/-- A role: its positional and flag arguments, then the number of its inline elements. -/
@[doc_role]
def countInl (n : Nat) (loud : flag false) (xs : TSyntaxArray `inline) :
    DocM (Inline ElabInline) :=
  return .text s!"{n}:{loud}:{xs.size}"

/-- A code block: its string literal, upper-cased, and an optional named tag. -/
@[doc_code_block]
def upper (tag : String := "") (code : StrLit) : DocM (Block ElabInline ElabBlock) :=
  return .code (code.getString.toUpper ++ tag)

/-- A directive: its blocks, elaborated. -/
@[doc_directive]
def wrap (blocks : TSyntaxArray `block) : DocM (Block ElabInline ElabBlock) := do
  return .concat (← blocks.mapM elabBlock)

/-- A command: the number of repeated `name` arguments. -/
@[doc_command]
def marker (name : many Ident) : DocM (Block ElabInline ElabBlock) :=
  return .para #[.text s!"{name.size}"]

/-- A code suggestion provider of the exact type. -/
@[doc_code_suggestions]
def suggestNothing (_code : StrLit) : DocM (Array CodeSuggestion) := pure #[]

/-- A code block suggestion provider. -/
@[doc_code_block_suggestions]
def suggestNoBlock (_code : StrLit) : DocM (Array CodeBlockSuggestion) := pure #[]

def notASuggester (_code : String) : DocM (Array CodeSuggestion) := pure #[]

/--
error: Wrong type for notASuggester: ⏎
  Lean.Expr.forallE
    `_code
    (Lean.Expr.const `String [])
    (Lean.Expr.app
      (Lean.Expr.const `Lean.Doc.DocM [])
      (Lean.Expr.app (Lean.Expr.const `Array [Lean.Level.zero]) (Lean.Expr.const `Lean.Doc.CodeSuggestion [])))
    (Lean.BinderInfo.default)
-/
#guard_msgs in
attribute [doc_code_suggestions] notASuggester

#guard_msgs in
/--
{countInl 3 +loud}[a *b* c]

```upper (tag := "!")
hello
```

:::wrap
inner paragraph
:::

{marker (name := x) (name := y)}
-/
def documented : Nat := 1

/-- error: Missing positional argument `n` -/
#guard_msgs in
/-- {countInl}[a] -/
def missingPositional : Nat := 1

/--
error: Unexpected flag `quiet`
---
error: Unexpected named argument `extra`
---
error: Unexpected positional argument
-/
#guard_msgs in
/-- {countInl 1 +quiet (extra := 2) 5}[a] -/
def extraArgs : Nat := 1

/-- error: Unexpected named argument `loud` -/
#guard_msgs in
/-- {countInl 1 loud := true}[a] -/
def obsoleteNamed : Nat := 1

/--
error: Reference already found
---
error: Reference not found
---
warning: Unused URL
-/
#guard_msgs in
/--
Text with a footnote[^note] and a [link][missing] and an [other][used].

[^note]: the note

[^note]: again

[used]: https://example.com

[unused]: https://example.org
-/
def references : Nat := 1

/--
error: Part metadata is not supported in docstrings.

Hint: Remove it
  %̵%̵%̵
  ̵t̵a̵g̵ ̵:̵=̵ ̵"̵x̵"̵
  ̵%̵%̵%̵
-/
#guard_msgs in
/--
%%%
tag := "x"
%%%

1. one
2. two

: term

  description
-/
def blocks : Nat := 1

/-- error: Incorrect header nesting: expected at most `##` but got `###` -/
#guard_msgs in
/-!
# Module docs

{countInl 2}[x y]

### Too deep
-/
