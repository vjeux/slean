module
import all Lean.Meta.Tactic.ExposeNames
import all Lean.Meta.Closure
import all Lean.Elab.MutualDef
import Lean
open Lean Meta
/-!
Local contexts that only a program makes, whose variables lie otherwise than Lean's own ever do. Where several have one place, Lean's sorts
say which comes first, and a place can be any number (spec 002 FR39).
-/
def nat := Lean.mkConst ``Nat
def v (s : Name) := mkFVar ⟨s⟩
def var (i : Nat) (id name : Name) (t : Expr := nat) := LocalDecl.cdecl i ⟨id⟩ name t .default .default
def let' (i : Nat) (id : Name) (t value : Expr) := LocalDecl.ldecl i ⟨id⟩ id t value false .default
def context (ds : List LocalDecl) : LocalContext :=
  { fvarIdToDecl := ds.foldl (fun m d => m.insert d.fvarId d) {}, decls := ds.foldl (fun a d => a.push (some d)) {} }
def tried (x : MetaM String) : MetaM String := do try x catch e => return s!"error: {← e.toMessageData.toString}"

/-! ## Variables at one place, sorted -/
def x (i : Nat) : Name := .num `x i
#eval show MetaM Unit from do
  for (what, at_) in [("each its own", id), ("all the same", fun _ => 0), ("by threes", (· / 3)), ("backwards", (40 - ·)), ("two places", (· % 2)), ("past 2^64", (2 ^ 64 + · % 3))] do
    for n in [0, 1, 2, 3, 7, 12, 20, 33] do
      for (kind, name) in [("one name", fun _ => `a), ("three names", fun i => .num `a (i % 3)), ("hygienic", fun i => .num (.str (.str (.str `a "_@") "M") "_hyg") (i % 4))] do
        withLCtx (context ((List.range n).map fun i => var (at_ i) (x i) (name i))) #[] do
          let sorted := (← sortFVarIds ((Array.range n).map fun i => ⟨x i⟩)).map (·.name)
          let exposed ← tried do return toString ((← getLCtxWithExposedNames).foldl (init := #[]) fun out d => out.push (d.fvarId.name, d.userName))
          IO.println s!"{what}, {n}, {kind}: {sorted}; {exposed}"

/-- By its name: the compiler puts the body where it's called. -/
unsafe def greatestNow : MetaM (LocalContext → Array FVarId → Option FVarId) :=
  evalConst _ (mkPrivateNameCore `Lean.Elab.MutualDef `Lean.Elab.Term.MutualClosure.pickMaxFVar?)
@[implemented_by greatestNow] opaque greatest : MetaM (LocalContext → Array FVarId → Option FVarId)
#eval show MetaM Unit from do
  let greatest ← greatest
  for (what, at_) in [("downwards from 2^64", fun i => 2 ^ 64 + 9 - i), ("downwards from 2^63", (2 ^ 63 + 9 - ·)), ("about 2^63", fun i => 2 ^ 63 + 3 - 2 * i), ("far apart", fun i => 2 ^ (64 * (7 - i)))] do
    withLCtx (context ((List.range 7).map fun i => var (at_ i) (x i) `a)) #[] do
      let xs := (Array.range 7).map fun i => (⟨x i⟩ : FVarId)
      let sorted := (← sortFVarIds xs).map (·.name)
      let l ← getLCtxWithExposedNames
      IO.println s!"{what}: {sorted}; {xs.map fun x => (l.get! x).userName}; {(greatest l xs).map (·.name)}"
-- (one that isn't there is reported by each comparison that asks for it)
#eval show MetaM Unit from do
  let greatest ← greatest
  for n in [0:5] do IO.println s!"{n} unknown: {(greatest (← getLCtx) ((Array.range n).map fun i => ⟨x i⟩)).map (·.name)}"
