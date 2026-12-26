import Lean
/-!
spec 027 FR57: what `whnf` and `whnfCore` make of a `fun` applied to arguments: as many as it has binders, fewer and more; with a body
that is a value, a variable with a value or without, a metavariable, another such term, metadata, a `let`, or something that still
reduces; with `beta` and without; how many names each takes, what it leaves in `Meta`'s cache, where it stops at a limit, and what
`diagnostics` counts. Then many of them within each other's types, each of which the inference of a type asks for.
-/
open Lean Meta

def two : Nat := 2
@[reducible] def R (n : Nat) : Type := Fin n
def text (e : Expr) : MetaM String := return (← ppExpr e).pretty.replace "\n" " "
unsafe def coreByName (e : Expr) : MetaM Expr := do (← evalConst (Expr → MetaM Expr) ``whnfCore) e
/-- `whnfCore e`, the function of that name: in the place of a call the compiler puts what is in it. -/
@[implemented_by coreByName] opaque core (e : Expr) : MetaM Expr
unsafe def sameU (a b : Expr) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by sameU] opaque same (a b : Expr) : Bool

def ask (what : String) (f : Expr → MetaM Expr) (e : Expr) : MetaM String := do
  modify fun s => { s with cache := {}, diag := {} }
  let n := (← getNGen).idx
  let r ← tryCatchRuntimeEx
    (do let r ← f e; return s!"{← text r}{if same r e then ", the same object" else ""}")
    (fun ex => return s!"throws {((← ex.toMessageData.toString).take 60).toString.replace "\n" " "}")
  let taken := (← getNGen).idx - n
  let mut kept := #[]
  for (k, v) in (← get).cache.whnf.toList do kept := kept.push s!"{← text k.expr} ↦ {← text v}"
  let unfolded := ((← get).diag.unfoldCounter.toList.map fun (c, n) => s!"{c} {n}").toArray.qsort (· < ·)
  return s!"{what}: {r}, {taken} names, kept {kept.qsort (· < ·)}, unfolded {unfolded}"

def tell (what : String) (e : Expr) : MetaM Unit := do
  let mut lines := #[s!"{what}: {← text e}"]
  for (name, f) in [("whnf", whnf), ("whnfCore", core), ("whnfR", whnfR),
      ("without beta", fun e => withConfig (fun c => { c with beta := false }) (whnf e)),
      ("whnfCore without beta", fun e => withConfig (fun c => { c with beta := false }) (core e)),
      ("a step from its limit", fun e => withTheReader Core.Context (fun c => { c with maxRecDepth := c.currRecDepth + 1 }) (whnf e)),
      ("at its limit", fun e => withTheReader Core.Context (fun c => { c with maxRecDepth := c.currRecDepth }) (whnf e))] do
    lines := lines.push s!"  {← ask name f e}"
  IO.println ("\n".intercalate lines.toList)

def nat := mkConst ``Nat
def one := mkRawNatLit 1
def l (b : Expr) (t := nat) : Expr := .lam `x t b .default

def everything : MetaM Unit :=
  withLocalDeclD `a nat fun a => withLetDecl `v nat (.app (l (.bvar 0)) a) fun v => do
    let m ← mkFreshExprMVar nat
    let set ← mkFreshExprMVar nat
    set.mvarId!.assign (.app (l (.bvar 0)) one)
    for (what, e) in [
      ("a value", Expr.app (l nat) one),
      ("a sort", .app (l (.sort 0)) one),
      ("its argument", .app (l (.bvar 0)) one),
      ("a variable", .app (l (.bvar 0)) a),
      ("a variable with a value", .app (l (.bvar 0)) v),
      ("a metavariable", .app (l (.bvar 0)) m),
      ("one with a value", .app (l (.bvar 0)) set),
      ("one with a value, applied", .app (l (.app (.bvar 0) one) (.forallE `y nat nat .default)) set),
      ("in itself", .app (l (.app (l (.bvar 0)) (.bvar 0))) a),
      ("two binders", mkApp2 (l (l (.bvar 1))) a one),
      ("one argument for two", .app (l (l (.bvar 1))) a),
      ("two arguments for one", mkApp2 (l (l (.bvar 0))) a one),
      ("a function that comes in", mkApp2 (l (.bvar 0) (.forallE `y nat nat .default)) (l (.bvar 0)) a),
      ("a variable applied", mkApp2 (l (.bvar 0) (.forallE `y nat nat .default)) a one),
      ("metadata at the head", .app (.mdata {} (l (.bvar 0))) a),
      ("metadata inside", .app (l (.mdata {} (.bvar 0))) a),
      ("metadata between the binders", mkApp2 (l (.mdata {} (l (.bvar 1)))) a one),
      ("a let", .app (l (.letE `y nat (.bvar 0) (.bvar 0) false)) a),
      ("a have", .app (l (.letE `y nat (.bvar 0) (.bvar 0) true)) a),
      ("a definition", .app (l (mkConst ``two)) a),
      ("a reducible one", .app (l (.app (mkConst ``R) (.bvar 0))) one),
      ("a constructor", .app (l (.app (mkConst ``Nat.succ) (.bvar 0))) a),
      ("a constructor of a number", .app (l (.app (mkConst ``Nat.succ) (.bvar 0))) one),
      ("a sum", .app (l (mkApp2 (mkConst ``Nat.add) (.bvar 0) one)) one),
      ("a sum with a variable", .app (l (mkApp2 (mkConst ``Nat.add) (.bvar 0) one)) a),
      ("an inductive type", .app (l (.app (mkConst ``Fin) (.bvar 0))) a),
      ("a constant that isn't there", .app (l (.app (mkConst `nobody) (.bvar 0))) a),
      ("a projection", .app (l (.proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (.bvar 0) one))) a),
      ("a ∀", .app (l (.forallE `y (.bvar 0) nat .default) (.sort 1)) nat),
      ("a loose variable", .app (l (.bvar 1)) a),
      ("a function over a loose one", .app (l (.lam `y nat (.bvar 2) .default)) a)] do tell what e

run_meta everything
set_option diagnostics true in
set_option diagnostics.threshold 1000 in
run_meta everything

/-! `∀ x : (∀ y : Nat, (fun z => …) y), Nat`, `n` times in itself: each body is asked for again under each binder around it. -/
def nested (n : Nat) : Expr :=
  n.fold (fun _ _ e => .forallE `x (.forallE `y nat (.app (l e) (.bvar 0)) .default) nat .default) nat
run_meta do logInfo m!"{← inferType (nested 3)}, {← inferType (nested 60)}"
