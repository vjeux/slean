import Lean

/-!
spec 036 FR5: an inductive block's recursors are stored as Lean's kernel builds them
(src/kernel/inductive.cpp: `mk_rec_infos`, `mk_rec_rules`, `declare_recursors`, `infer_implicit`),
term sharing included. That sharing is observable in v4.37: `Meta.Cache.inferType` is a
`BudgetedCache` whose candidate check (`Expr.equalBudgeted`, budget 64) finishes or not depending on
pointer sharing, and a miss mints fresh names. `cases` builds its goals from `T.rec` through
`T.casesOn`. With the checker's maximally shared terms, `cases` on Mathlib's
`LinearAlgebra.FreeProduct.rel` built a goal of 729 distinct nodes against stock's 987, and the
module took one fresh name fewer than stock.

For each recursor this prints the distinct objects and the visits of a walk that enters each object
once, for its type and each rule's right-hand side, and the same for `casesOn`'s type.
-/

open Lean

universe u

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

inductive Rel {α : Type u} (r : α → α → Prop) : α → α → Prop
  | base {a b : α} : r a b → Rel r a b
  | trans {a b c : α} : Rel r a b → Rel r b c → Rel r a c

inductive W (α : Type) (β : α → Type) : Type
  | mk (a : α) (f : β a → W α β) : W α β

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ {n : Nat} : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ {n : Nat} : Even n → Odd (n + 1)
end

structure P (α : Type u) where
  x : α
  y : Nat := 3
  h : y = y := by rfl

unsafe def stats (e : Expr) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut stack := [e]
  let mut visits := 0
  while true do
    match stack with
    | [] => break
    | x :: rest =>
      stack := rest
      visits := visits + 1
      let p := ptrAddrUnsafe x
      if seen.contains p then continue
      seen := seen.insert p
      match x with
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
  return (seen.size, visits)

unsafe def report (n : Name) : CoreM String := do
  let env ← getEnv
  let some (.recInfo r) := env.find? (n ++ `rec) | return s!"{n}: no recursor"
  let casesOn := match env.find? (n ++ `casesOn) with
    | some ci => toString (stats ci.type)
    | none => "-"
  return s!"{n}.rec: type {stats r.type}, rules {r.rules.map (stats ·.rhs)}, casesOn type {casesOn}"

#eval! show CoreM String from report ``Vec
#eval! show CoreM String from report ``Rel
#eval! show CoreM String from report ``W
#eval! show CoreM String from report ``Even
#eval! show CoreM String from report ``Odd
#eval! show CoreM String from report ``P
#eval! show CoreM String from report ``Eq
