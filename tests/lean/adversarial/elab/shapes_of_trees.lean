import Lean
/-!
Functions that make a set or a map of names out of others, called as values, on sets built in many orders: each result as the tree that it
is. Two trees of the same names in another shape are two values. (specs/002-port-structure/spec.md, FR36)
-/
open Lean Std

/-- The tree of a map: `(left key right)`, each value behind its key. -/
def tree {α β : Type} (key : α → String) (val : β → String) : DTreeMap.Internal.Impl α (fun _ => β) → String
  | .leaf => "."
  | .inner n k v l r => s!"({tree key val l} {n}:{key k}{val v} {tree key val r})"
def names (s : NameSet) : String := tree toString (fun _ => "") s.inner.inner.inner
def fvars (s : FVarIdSet) : String := tree (toString ·.name) (fun _ => "") s.inner.inner.inner
def mvars (s : MVarIdSet) : String := tree (toString ·.name) (fun _ => "") s.inner.inner.inner
def mapped (m : NameMap Nat) : String := tree toString (fun v => s!"={v}") m.inner.inner

/-- `f` as a value: what runs is the function itself, not what the compiler makes of its call. -/
@[noinline, nospecialize] def app {α β : Type} (f : α → β) (x : α) : β := f x
@[noinline, nospecialize] def app2 {α β γ : Type} (f : α → β → γ) (x : α) (y : β) : γ := f x y

/-- `n` names in an order that `seed` says, some of them twice. -/
def drawn (seed n : Nat) : List Name := Id.run do
  let mut x := seed * 7919 + 13
  let mut out := []
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := .num (if x / 65536 % 3 == 0 then `a else `b.c) (x / 1024 % 31) :: out
  return out

#eval show IO Unit from do
  for seed in [0:24] do
    let l₁ := drawn seed (seed % 13)
    let l₂ := drawn (seed + 100) (seed * 5 % 17)
    let s := app NameSet.ofList l₁
    let t := app NameSet.ofArray l₂.toArray
    IO.println s!"{seed}: {names s} {names t}"
    IO.println s!"insert {names (app2 NameSet.insert s `x)} {names (app2 NameSet.insert t (.num `a 3))}"
    IO.println s!"append {names (app2 NameSet.append s t)}"
    IO.println s!"union {names (app2 Union.union s t)} append {names (app2 Append.append t s)}"
    IO.println s!"inter {names (app2 Inter.inter s t)} {names (app2 Inter.inter t s)}"
    IO.println s!"sdiff {names (app2 SDiff.sdiff s t)} {names (app2 SDiff.sdiff t s)}"
    for (what, keep) in [("all", fun (_ : Name) => true), ("none", fun _ => false), ("even", fun n => match n with | .num _ i => i % 2 == 0 | _ => false),
        ("`a", fun n => n.getPrefix == `a), ("in", fun n => t.contains n)] do
      IO.println s!"filter {what} {names (app2 NameSet.filter keep s)}"
      let m : NameMap Nat := l₁.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
      IO.println s!"filter {what} {mapped (app2 (NameMap.filter (α := Nat)) (fun n _ => keep n) m)} {mapped (app2 (NameMap.filter (α := Nat)) (fun _ i => i % 3 != 1) m)}"
    let f₁ := l₁.map FVarId.mk
    let f₂ := l₂.map FVarId.mk
    let a := app FVarIdSet.ofList f₁
    let b := app FVarIdSet.ofArray f₂.toArray
    IO.println s!"fvars {fvars a} {fvars b} {fvars (app2 FVarIdSet.union a b)} {fvars (app2 FVarIdSet.union b a)}"
    IO.println s!"mvars {mvars (app MVarIdSet.ofArray (l₂.map MVarId.mk).toArray)}"
    -- (the names that are there with one list of arguments only)
    let calls : Meta.FunInd.SeenCalls := { calls := #[], seen := .ofList (l₁.zipIdx.map fun (n, i) => (n, #[mkNatLit (i % 2)])) }
    IO.println s!"uniques {names (app Meta.FunInd.SeenCalls.uniques calls)}"
