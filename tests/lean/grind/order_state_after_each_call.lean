module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Order.Assert
import all Lean.Meta.Tactic.Grind.Order.Internalize
import all Lean.Meta.Tactic.Grind.Order.OrderM
import all Lean.Meta.Tactic.Grind.Order.Types
import all Lean.Meta.Tactic.Grind.Main
/-!
spec 027 FR81: what `grind`'s solver for orders leaves in the goal after each of its steps, as a program finds it there: the program tells it
of an inequality or an equality at a time, that it holds or that it doesn't, and prints the state in between, every field of it: the
nodes, for each node the paths from it and to it in the order of the lists, their last steps, the constraints of each pair, and what's
still to be told. A program also changes the state between two steps, passes the goal around, and does the solver's steps itself.
-/
open Lean Meta Grind Order

meta section

def wt (w : Weight) : String := if w.strict then s!"{w.k}-" else s!"{w.k}"
def cn (c : Cnstr NodeId) : String := s!"{c.u} {match c.kind with | .le => "≤" | .lt => "<"} {c.v} + {c.k}{if c.h?.isSome then " by a proof" else ""}"

/-- The constants that a proof is made of, in order: a proof's own size is told by them. -/
partial def names (e : Expr) : MetaM String := do
  let mut out := #[]
  for n in (← instantiateMVars e).getUsedConstants do
    if (`Lean.Grind.Order).isPrefixOf n then out := out.push (n.replacePrefix `Lean.Grind.Order .anonymous)
  return s!"{out}"

def lists (what : String) (a : PArray (AssocList NodeId α)) (f : α → String) : String := Id.run do
  let mut out := s!"\n    {what}:"
  for l in a.toArray, i in [0:a.size] do
    unless l.isEmpty do out := out ++ s!" {i} → {l.toList.map fun (v, x) => s!"{v}: {f x}"}"
  return out

def state (what : String) (all := false) : GoalM Unit := do
  let s ← Order.get'
  let mut out := s!"{what}: closed {← isInconsistent}"
  for t in s.structs do
    if t.nodes.isEmpty then continue
    out := out ++ s!"\n  order {t.id}: {← t.nodes.toList.mapM fun e => return s!"{← ppExpr e}"}"
    out := out ++ lists "targets" t.targets wt ++ lists "sources" t.sources wt
    out := out ++ lists "last steps" t.proofs fun p => s!"from {p.w} by {wt p.k}"
    let mut of := #[]
    unless all do out := out ++ s!"\n    {t.cnstrs.foldl (fun n _ _ => n + 1) 0} constraints, in the pairs {t.cnstrsOf.foldl (fun n _ cs => n + cs.length) 0}"
    if all then for (e, c) in t.cnstrs do of := of.push s!"\n    {← ppExpr e.expr}: {cn c}"
    out := out ++ String.join (of.qsort (· < ·)).toList
    let mut pairs := #[]
    if all then for ((u, v), cs) in t.cnstrsOf do pairs := pairs.push s!"\n    of {u} and {v}: {cs.map fun (c, _) => cn c}"
    out := out ++ String.join (pairs.qsort (· < ·)).toList
    unless t.propagate.isEmpty do
      out := out ++ s!"\n    to tell: {t.propagate.map fun | .eqTrue _ _ u v k k' => s!"true {u} {v} {wt k} {wt k'}" | .eqFalse _ _ u v k k' => s!"false {u} {v} {wt k} {wt k'}" | .eq u v => s!"{u} = {v}"}"
  IO.println out

unsafe def fromDiskImpl (goal : Grind.Goal) : GrindM Grind.Goal := IO.FS.withTempFile fun _ path => do
  saveModuleData path `goal (unsafeCast goal)
  return unsafeCast (← readModuleData path).1
@[implemented_by fromDiskImpl] opaque fromDisk (goal : Grind.Goal) : GrindM Grind.Goal
unsafe def keepImpl (goal : Grind.Goal) : BaseIO Grind.Goal := Runtime.markPersistent goal
@[implemented_by keepImpl] opaque keep (goal : Grind.Goal) : BaseIO Grind.Goal

/-- What a program can do with a goal between two steps. -/
inductive Between
  | nothing
  /-- It's shared, read on another thread, written to a file, kept for good. -/
  | passed
  /-- The state is another one afterwards. -/
  | changed (f : Struct → Struct)

/-- In a goal with the hypotheses that `facts` gives for the variables of the type `type`: the solver is told of each fact, twice from the
same state, and of the goal's proof when it's closed. -/
def tell (type : Expr) (vars : Nat) (facts : Array Expr → MetaM (List Expr)) (between := Between.nothing) : MetaM Unit := do
  let binders := (Array.range vars).map fun i => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure type)
  withLocalDeclsD binders fun xs => do
  let props := (← facts xs).toArray.map fun p => (`h, fun (_ : Array Expr) => pure p)
  withLocalDeclsD props fun _ => do
    let goal ← mkFreshExprMVar (mkConst ``False)
    let params ← mkDefaultParams { order := false, linarith := false, lia := false, splits := 0 }
    discard <| GrindM.runAtGoal goal.mvarId! params fun goal => GoalM.run' goal do
    withTheReader Grind.Context (fun ctx => { ctx with config.order := true }) do
      for e in (← get).exprs do Order.internalize e none
      state "terms" (all := true)
      for fact in (← get).exprs do
        if (← isInconsistent) then return
        unless fact.isAppOf ``LE.le || fact.isAppOf ``LT.lt || fact.isAppOf ``Eq do continue
        unless (← isEqTrue fact) || (← isEqFalse fact) do continue
        let step : GoalM Unit := do
          if let some (_, a, b) := fact.eq? then processNewEq a b else propagateIneq fact
        let before ← getThe Goal
        step
        state s!"{← ppExpr fact}, {← isEqTrue fact}"
        for p in (← get).toProcess do
          if let .eq a b h _ := p then IO.println s!"    told: {← ppExpr a} is {← ppExpr b} by {← names h}"
        set before
        step
        match between with
        | .nothing => pure ()
        | .changed f => modify' fun s => { s with structs := s.structs.map f }; state "changed" (all := true)
        | .passed =>
          let goal ← getThe Goal
          for (what, other) in [("shared", ShareCommon.shareCommon' goal), ("from a file", ← fromDisk goal), ("kept for good", ← keep goal),
              ("from another thread", (Task.spawn fun _ => { goal with nextIdx := 0 }).get)] do
            set { other with nextIdx := goal.nextIdx }
            step
            state what
            -- the map from terms to their orders made anew: is the term's constraint found, too?
            set { other with nextIdx := goal.nextIdx }
            modify' fun s => { s with exprToStructId := goal.exprs.foldl (init := s.exprToStructId) fun m e => m.insert ⟨e⟩ 0 }
            step
            state s!"{what}, its order known"
          set goal

def le (a b : Expr) := mkAppM ``LE.le #[a, b]
def lt (a b : Expr) := mkAppM ``LT.lt #[a, b]
def plus (a : Expr) (k : Int) : MetaM Expr := do
  let ty ← inferType a
  let n ← mkNumeral ty k.natAbs
  if k < 0 then mkAppM ``HSub.hSub #[a, n] else mkAppM ``HAdd.hAdd #[a, n]
def int := mkConst ``Int
def nat := mkConst ``Nat
def rat := mkConst ``Rat

run_meta tell int 4 fun x => return [← le x[0]! x[1]!, ← lt x[1]! x[2]!, ← le x[2]! x[3]!, mkNot (← le x[3]! (← plus x[0]! (-2)))]
run_meta tell int 4 fun x => return [← le x[2]! x[3]!, ← le x[0]! x[1]!, mkNot (← lt x[2]! x[1]!), ← le x[0]! (← plus x[3]! 7), ← lt x[3]! x[0]!]
run_meta tell nat 3 fun x => return [← le x[0]! (← plus x[1]! 3), ← le (← plus x[1]! 3) x[2]!, ← le x[2]! x[0]!, ← mkEq (← plus x[0]! 1) x[1]!]
run_meta tell rat 3 fun x => return [← lt x[0]! (← plus x[1]! 3), mkNot (← lt x[1]! x[2]!), ← mkEq x[2]! (← plus x[0]! 5), ← le x[0]! x[2]!]
-- an edge into the middle of a chain, with paths on both sides
run_meta tell int 6 fun x => return [← le x[0]! x[1]!, ← le x[1]! x[2]!, ← le x[3]! x[4]!, ← le x[4]! x[5]!, ← le x[0]! (← plus x[5]! 9), ← lt x[2]! x[3]!, ← lt x[1]! (← plus x[4]! (-4))]
-- equal by two paths; and numbers at the end of a word, and past it
run_meta tell int 3 fun x => return [← le x[0]! x[1]!, ← le x[1]! x[2]!, ← le x[2]! x[0]!]
run_meta tell int 3 fun x => return [← le x[0]! (← plus x[1]! (2 ^ 62)), ← lt x[1]! (← plus x[2]! (2 ^ 62 - 1)), ← le x[2]! (← plus x[0]! (-(2 ^ 63))), ← le x[2]! (← plus x[0]! (-(2 ^ 64)))]
-- a program's changes: each list turned round; each entry twice; the paths gone; a node's list with a number that no node has
def turned (l : AssocList Nat α) : AssocList Nat α := l.toList.reverse.toAssocList'
run_meta tell int 5 (fun x => return [← le x[0]! x[1]!, ← le x[2]! x[3]!, ← lt x[1]! x[2]!, ← le x[3]! x[4]!, ← le x[0]! (← plus x[4]! 1)]) (.changed fun s => { s with targets := s.targets.map turned, sources := s.sources.map turned })
run_meta tell int 4 (fun x => return [← le x[0]! x[1]!, ← le x[1]! x[2]!, ← le x[2]! (← plus x[3]! 5), ← le x[0]! x[3]!]) (.changed fun s => { s with targets := s.targets.map fun l => (l.toList ++ l.toList).toAssocList' })
run_meta tell int 4 (fun x => return [← le x[0]! x[1]!, ← le x[1]! x[2]!, ← lt x[2]! x[3]!, ← le x[0]! x[3]!]) (.changed fun s => { s with cnstrsOf := s.cnstrsOf.foldl (fun m uv cs => m.insert uv (cs ++ cs)) {}, propagate := .eq 0 1 :: s.propagate })
run_meta tell int 4 (fun x => return [← le x[0]! x[1]!, ← le x[1]! x[2]!, ← lt x[2]! x[3]!, ← le x[0]! x[3]!]) (.changed fun s => { s with sources := s.sources.map fun l => l.insert (2 ^ 40) { k := 3 }, proofs := s.proofs.modify 0 fun l => l.insert (2 ^ 70) default })
-- goals that a program passes around
run_meta tell int 5 (fun x => return [← le x[0]! x[1]!, ← le x[2]! x[3]!, ← lt x[1]! x[2]!, ← le x[3]! x[4]!, ← le x[0]! (← plus x[4]! 1)]) .passed
run_meta tell nat 3 (fun x => return [← le x[0]! (← plus x[1]! 3), ← le (← plus x[1]! 3) x[2]!, ← le x[2]! x[0]!]) .passed
