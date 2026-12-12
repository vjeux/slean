/-!
App's hint suggestions (Lean/Elab/App.lean): `throwInvalidFieldAt`'s `getSuggestions`
(`suggest_for`, one suggestion and several), `findDeprecatedBinderName?`'s rename hint, and
`synthesizePendingAndNormalizeFunType`'s deletion hint for a deprecated argument (spec 001 FR1/FR3).
-/

structure Foobar where
  veryLongAndHopefullyVeryUniqueBar0 : Nat
  veryLongAndHopefullyVeryUniqueBaz0 : Nat

@[suggest_for Foobar.veryLongAndHopefullyVeryUniqueQux]
def Foobar.veryLongAndHopefullyVeryUniqueFoo0 (_ : Foobar) : Nat := 0

@[suggest_for Foobar.veryLongAndHopefullyVeryUniqueQuux]
def Foobar.veryLongAndHopefullyVeryUniqueFoo1 (_ : Foobar) : Nat := 1

@[suggest_for Foobar.veryLongAndHopefullyVeryUniqueQuux]
def Foobar.veryLongAndHopefullyVeryUniqueFoo2 (_ : Foobar) : Nat := 2

/--
error: Invalid field `veryLongAndHopefullyVeryUniqueQux`: The environment does not contain `Foobar.veryLongAndHopefullyVeryUniqueQux`, so it is not possible to project the field `veryLongAndHopefullyVeryUniqueQux` from an expression
  f
of type `Foobar`

Hint: Perhaps you meant `Foobar.veryLongAndHopefullyVeryUniqueFoo0` in place of `Foobar.veryLongAndHopefullyVeryUniqueQux`:
  .v̵e̵r̵y̵L̵o̵n̵g̵A̵n̵d̵H̵o̵p̵e̵f̵u̵l̵l̵y̵V̵e̵r̵y̵U̵n̵i̵q̵u̵e̵Q̵u̵x̵v̲e̲r̲y̲L̲o̲n̲g̲A̲n̲d̲H̲o̲p̲e̲f̲u̲l̲l̲y̲V̲e̲r̲y̲U̲n̲i̲q̲u̲e̲F̲o̲o̲0̲
-/
#guard_msgs in
example (f : Foobar) : Nat := f.veryLongAndHopefullyVeryUniqueQux

/--
error: Invalid field `veryLongAndHopefullyVeryUniqueQuux`: The environment does not contain `Foobar.veryLongAndHopefullyVeryUniqueQuux`, so it is not possible to project the field `veryLongAndHopefullyVeryUniqueQuux` from an expression
  f
of type `Foobar`

Hint: Perhaps you meant one of these in place of `Foobar.veryLongAndHopefullyVeryUniqueQuux`:
  [apply] `Foobar.veryLongAndHopefullyVeryUniqueFoo2`
  [apply] `Foobar.veryLongAndHopefullyVeryUniqueFoo1`
-/
#guard_msgs in
example (f : Foobar) : Nat := f.veryLongAndHopefullyVeryUniqueQuux

/--
error: Invalid field `veryLongAndHopefullyVeryUniqueBar`: The environment does not contain `Foobar.veryLongAndHopefullyVeryUniqueBar`, so it is not possible to project the field `veryLongAndHopefullyVeryUniqueBar` from an expression
  f
of type `Foobar`
-/
#guard_msgs in
example (f : Foobar) : Nat := f.veryLongAndHopefullyVeryUniqueBar

def h (x : Nat) (new : Nat) : Nat := x + new

attribute [deprecated_arg old new (since := "2025-01-01")] h

/--
warning: parameter `old` of `h` has been deprecated, use `new` instead

Hint: Rename this argument:
  o̵l̵d̵n̲e̲w̲
-/
#guard_msgs in
example : Nat := h (old := 1) 2

def k (x : Nat) : Nat := x

attribute [deprecated_arg gone (since := "2025-01-01")] k

/--
error: parameter `gone` of `k` has been deprecated

Hint: Delete this argument:
  (̵g̵o̵n̵e̵ ̵:̵=̵ ̵2̵)̵
-/
#guard_msgs in
example : Nat := (k 1) (gone := 2)

def g (x : Nat) (yy : Nat := 1) : Nat := x + yy

/--
error: Invalid argument name `z` for function `g`

Hint: Perhaps you meant one of the following parameter names:
  • `x`: z̵x̲
  • `yy`: z̵y̲y̲
-/
#guard_msgs in
example : Nat := g (z := 1) 2

def Foobar.mk2 : Foobar := ⟨0, 0⟩
def Nat.mk2 : Nat := 0

/--
error: Invalid dotted identifier notation: The expected type of `.mk2` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Foobar.mk2`
  [apply] `Nat.mk2`
-/
#guard_msgs in
example := .mk2

/-- error: Invalid argument name `z` for function -/
#guard_msgs in
example (n : Nat) : Nat := (n (z := 1))

def f2 : Nat → Nat := fun x => x

/-- error: Invalid argument name `x` for function `f2` -/
#guard_msgs in
example : Nat := f2 (x := 1)
