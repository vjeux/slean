import Lean

/-
spec 036 FR5 (Layer 2): Lean v4.35's keyword roles (`kw`, `kw?`, `kw!`) take exactly one inline
element, which must be code (the private `onlyCode` of Lean/Elab/DocString/Builtin/Keywords.lean).
The whitespace around a bracketed code element is an element of its own there, so it is an error,
where v4.36 skips it. The other roles skip it at v4.35 too (Lean/Elab/DocString/Builtin.lean's
`onlyCodes`).
-/

set_option doc.verso true

/-- error: Expected precisely 1 code argument -/
#guard_msgs in
/-- Introduced by {kw}[ `#eval` ]. -/
def kwSpaced : Nat := 1

/-- error: Expected precisely 1 code argument -/
#guard_msgs in
/-- Introduced by {kw?}[ `#eval` ]. -/
def kwSuggestSpaced : Nat := 1

/-- error: Expected precisely 1 code argument -/
#guard_msgs in
/-- Introduced by {kw! (of := Lean.Parser.Command.eval)}[ `#eval` ]. -/
def kwBangSpaced : Nat := 1

#guard_msgs in
/-- Introduced by {kw}[`#eval`]. -/
def kwTight : Nat := 1

/-- error: Expected code -/
#guard_msgs in
/-- Introduced by {kw}[eval]. -/
def kwText : Nat := 1

#guard_msgs in
/-- A natural number: {name}[ `Nat` ]. -/
def nameSpaced : Nat := 1

/-- error: Expected precisely 1 code argument -/
#guard_msgs in
/-- Two names: {name}[`Nat` `Int`]. -/
def nameTwo : Nat := 1
