import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): universe levels. The kernel compares levels
up to its own normalization of `max` and `imax` (`imax u 0 = 0`, `imax u (v+1) = max u (v+1)`,
`imax 0 u = imax 1 u = u`, commutativity, absorption, `max u (u+1) = u+1`), and that comparison
decides whether two sorts, and so two types, are one. Below, every ordered pair of a list of level
expressions is compared by the kernel's query (`Kernel.isDefEq`) and by its declaration check (a
definition of type `Sort a → Sort b` whose value is the identity: accepted only when the two
sorts are one type); each verdict table is printed, a row per level.
-/
open Lean

namespace Adv.Levels

def u : Level := .param `u
def v : Level := .param `v
def one : Level := .succ .zero
def plus (l : Level) (n : Nat) : Level := n.repeat .succ l

def levels : Array (String × Level) := #[
  ("0", .zero), ("1", one), ("2", plus .zero 2), ("u", u), ("v", v), ("u+1", .succ u),
  ("v+1", .succ v), ("u+2", plus u 2), ("max u v", .max u v), ("max v u", .max v u),
  ("imax u v", .imax u v), ("imax v u", .imax v u), ("max u (u+1)", .max u (.succ u)),
  ("max (u+1) u", .max (.succ u) u), ("max u v + 1", .succ (.max u v)),
  ("max (u+1) (v+1)", .max (.succ u) (.succ v)), ("imax u 0", .imax u .zero),
  ("imax u 1", .imax u one), ("imax u (v+1)", .imax u (.succ v)),
  ("max u (v+1)", .max u (.succ v)), ("imax 0 u", .imax .zero u), ("imax 1 u", .imax one u),
  ("max 1 u", .max one u), ("max u 0", .max u .zero), ("imax u u", .imax u u),
  ("max u u", .max u u), ("max u (max v 1)", .max u (.max v one)),
  ("max (max 1 v) u", .max (.max one v) u), ("imax (u+1) v", .imax (.succ u) v),
  ("max (imax u v) v", .max (.imax u v) v), ("imax u (imax v 0)", .imax u (.imax v .zero)),
  ("imax u (max v 1)", .imax u (.max v one)), ("max (imax u v) u", .max (.imax u v) u),
  ("imax (max u v) v", .imax (.max u v) v)]

def pad (n : Nat) (s : String) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

/-- Bit `j` of row `i`: whether the kernel takes `Sort lᵢ` for `Sort lⱼ`. -/
def table (query : Expr → Expr → Bool) : MessageData :=
  .joinSep (levels.toList.zipIdx.map fun ((name, a), i) =>
    let row := levels.map fun (_, b) => if query (.sort a) (.sort b) then '1' else '.'
    m!"{pad 2 (toString i)} {pad 18 name} {String.ofList row.toList}") "\n"

def byQuery (env : Environment) (a b : Expr) : Bool :=
  (Kernel.isDefEq env {} a b).toOption == some true

/-- `def d : a → b := fun x => x`, checked by the kernel: accepted exactly when `a` is `b`. -/
def byCheck (env : Environment) (a b : Expr) : Bool :=
  let d := Declaration.defnDecl
    { name := `Adv.Levels.d, levelParams := [`u, `v], type := .forallE `x a b .default,
      value := .lam `x a (.bvar 0) .default, hints := .abbrev, safety := .safe }
  (env.addDeclCore 200000000 512 d none).toOption.isSome

end Adv.Levels

open Adv.Levels

#eval show MetaM Unit from do logInfo (table (byQuery (← getEnv)))

/-- info: the declaration check and the query agree on every pair -/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut bad := #[]
  for (n, a) in levels do
    for (m, b) in levels do
      unless byQuery env (.sort a) (.sort b) == byCheck env (.sort a) (.sort b) do
        bad := bad.push m!"{n} / {m}"
  if bad.isEmpty then logInfo "the declaration check and the query agree on every pair"
  else logInfo m!"they disagree on {bad.toList}"

/-! The same levels at `u, v := 0..2`: `imax` becomes `0` or `max` once its second argument is a
number, and every instance is a number the kernel must compute. -/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut out := #[]
  for (name, l) in levels do
    let mut row := ""
    for i in [0, 1, 2] do
      for j in [0, 1, 2] do
        let s := (Expr.sort l).instantiateLevelParams [`u, `v] [plus .zero i, plus .zero j]
        let val := (List.range 6).find? fun k => byQuery env s (.sort (plus .zero k))
        row := row ++ (match val with | some k => toString k | none => "?")
    out := out.push m!"{pad 18 name} {row}"
  logInfo (.joinSep out.toList "\n")

/-! Types whose universe only `imax` can place: a `∀` into `Prop` is a `Prop` at every level, and a
universe-polymorphic type is instantiated at `Prop`. -/

theorem allProp (α : Sort u) (p : α → Prop) (h : (x : α) → p x) : (x : α) → p x := h
def allSort (α : Sort u) (β : α → Sort v) : Sort (imax u v) := (x : α) → β x
example : allSort.{1, 0} Nat (fun _ => True) = ((_ : Nat) → True) := rfl
example : Type 1 = Sort 2 := rfl
example : (PUnit.{imax 1 0} : Prop) = PUnit.{0} := rfl
theorem punit_prop : (PUnit.unit : PUnit.{0}) = ⟨⟩ := rfl
def liftFn : ULift.{max 1 2, 0} Nat → ULift.{2, 0} Nat := fun x => x

inductive USum (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | inl : α → USum α β
  | inr : β → USum α β
#check @USum.rec
example (α : Prop) (β : Type 3) : USum α β = USum.{0, 4} α β := rfl

/-! Universe checks the elaborator refuses before the kernel sees them. -/

/--
error: Type mismatch
  α
has type
  Type (u + 1)
of sort `Type (u + 2)` but is expected to have type
  Type u
of sort `Type (u + 1)`
-/
#guard_msgs in
example (α : Type (u + 1)) : Type u := α

/--
error: Invalid universe level in constructor `BadU.mk`: Parameter `α` has type
  Type u
at universe level
  u + 2
which is not less than or equal to the inductive type's resulting universe level
  u + 1
-/
#guard_msgs in
inductive BadU : Type u where
  | mk (α : Type u) : BadU

#print axioms allProp
