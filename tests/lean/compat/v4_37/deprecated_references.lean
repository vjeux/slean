import Lean
/-!
spec 036 FR3: Lean v4.37.0 reports deprecated constants named by `open` declarations (with a hint
relative to the opened namespace), double-quoted names, `[inherit_doc]`, `[app_unexpander]`,
`[delab app.c]`, `#discr_tree_key` and `[init]`. `unfold` and the unexpander a notation generates
report nothing.
-/

namespace Foo
def newF (n : Nat) : Nat := n + 1
@[deprecated newF (since := "2026-01-01")]
def oldF (n : Nat) : Nat := n + 1
end Foo

def Bar.newB : Nat := 1
@[deprecated Bar.newB (since := "2026-01-01")]
def Foo.oldB : Nat := 1

-- `open` with explicit names: the hint is relative to the opened namespace.
open Foo (oldF) in
example : oldF 1 = 2 := rfl

-- The replacement is outside the opened namespace: no relative hint.
open Foo (oldB) in
example : oldB = 1 := rfl

open Foo renaming oldF → f in
example : f 1 = 2 := rfl

-- `open … in` terms and tactics.
example : Nat := open Foo (oldF) in oldF 1

example : True := by
  open Foo (oldF) in trivial

-- A double-quoted name.
example : Lean.Name := ``Foo.oldF

/-- Docs of `newF`. -/
def docF : Nat := 0
@[deprecated docF (since := "2026-01-01")]
def oldDoc : Nat := 0

@[inherit_doc oldDoc]
def inheritsDoc : Nat := 0

open Lean PrettyPrinter in
@[app_unexpander Foo.oldF]
def unexpandOldF : Unexpander := fun _ => throw ()

open Lean PrettyPrinter Delaborator in
@[delab app.Foo.oldF]
def delabOldF : Delab := failure

#discr_tree_key Foo.oldF

-- `unfold` acts on occurrences already in the goal.
example : Foo.oldF 1 = 2 := by
  unfold Foo.oldF
  rfl

-- A deprecated constant on a notation's right-hand side is reported once (by the quotation
-- precheck), not again by the generated unexpander.
notation "oldF!" n => Foo.oldF n

def initVal : IO Nat := pure 0
@[deprecated "no replacement" (since := "2026-01-01")]
def oldInit : IO Nat := pure 0

initialize initRef : Nat ← oldInit

-- `[init f]` with a deprecated `f`.
@[deprecated initVal (since := "2026-01-01")]
def oldInitFn : IO Nat := pure 0

@[init oldInitFn]
opaque initX : Nat
