import Lean
open Lean Meta

/-! What `whnf` makes of `?m b c` where `?m := ?d a` and `?d` has a delayed assignment for `a` and `b` (spec 027
FR20). `whnfCore` takes the value of the head and doesn't look at the whole again: `?d a b c` stays, though
`?d` has all its variables now. `isDefEq` goes on from there with `instantiateMVars`, which saves what a universe
metavariable in `c` stands for. -/

def nat : Expr := mkConst ``Nat
def fn : Nat → Expr
  | 0 => nat
  | n + 1 => .forallE `z nat (fn n) .default

def shape (d : Expr) (e : Expr) : String :=
  let e := e.consumeMData
  if e.getAppFn == d then s!"?d of {e.getAppNumArgs}" else
  if e.getAppFn.isMVar then s!"another of {e.getAppNumArgs}" else
  match e with
  | .lit _ => "a literal"
  | _ => e.ctorName

/-- `?d x₁ … xₙ := ?p`, `?p := fun z => z`; `?m := ?d 1 … 1`, `k` of them; `?m 1 … 1 c`, where `c` is `0` and
forgets `Sort ?l` with `?l := max ?l' ?l'`, `?l' := 0` -/
def case (n k : Nat) (md : Bool) (ask : Expr → Expr → MetaM String) : MetaM String := withoutModifyingState do
  let l' ← mkFreshLevelMVar
  let l ← mkFreshLevelMVar
  assignLevelMVar l'.mvarId! .zero
  assignLevelMVar l.mvarId! (.max l' l')
  let c := Expr.app (.lam `s (.sort (.succ l)) (mkRawNatLit 0) .default) (.sort l)
  let one := mkRawNatLit 1
  let d ← mkFreshExprSyntheticOpaqueMVar (fn (n + 1))
  withLocalDeclsD (Array.replicate n (`x, fun _ => pure nat)) fun xs => do
    let p ← mkFreshExprSyntheticOpaqueMVar (fn 1)
    p.mvarId!.assign (.lam `z nat (.bvar 0) .default)
    assignDelayedMVar d.mvarId! xs p.mvarId!
  let m ← mkFreshExprMVar (fn (n + 1 - k))
  m.mvarId!.assign (mkAppN d (Array.replicate k one))
  let e := .app (mkAppN m (Array.replicate (n - k) one)) c
  let r ← ask d (if md then .mdata {} e else e)
  let kept ← getLevelMVarAssignment? l.mvarId!
  return s!"{r}{if kept.any (·.isZero) then ", ?l kept as 0" else ""}"

run_meta do
  let zero := mkRawNatLit 0
  let asks : List (String × (Expr → Expr → MetaM String)) := [
    ("whnfCore", fun d e => return shape d (← whnfCore e)),
    ("whnf", fun d e => return shape d (← whnf e)),
    ("whnfR", fun d e => return shape d (← whnfR e)),
    ("whnfD", fun d e => return shape d (← whnfD e)),
    ("whnfI", fun d e => return shape d (← whnfI e)),
    ("isDefEq 0", fun _ e => return toString (← isDefEq e zero)),
    ("isDefEq 1", fun _ e => return toString (← isDefEq e (mkRawNatLit 1))),
    ("0 isDefEq", fun _ e => return toString (← isDefEq zero e)),
    ("isDefEq itself with another argument", fun _ e => return toString (← isDefEq e (.app e.consumeMData.appFn! zero))),
    ("isDefEq succ", fun _ e => return toString (← isDefEq (mkNatSucc e) (mkNatSucc zero))),
    ("isDefEq ?x", fun d e => do
      let x ← mkFreshExprMVar nat
      let r ← isDefEq x e
      return s!"{r}, {shape d (← getExprMVarAssignment? x.mvarId!).get!}"),
    ("kabstract 0", fun d e => return shape d (← kabstract e zero)),
    ("evalNat", fun _ e => return toString (← evalNat e)),
    ("reduce", fun d e => return shape d (← reduce e))]
  for (what, ask) in asks do
    for (n, k) in [(1, 1), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)] do
      let r ← case n k false ask
      let r' ← case n k true ask
      IO.println s!"{what}, {k} of {n}: {r}{if r == r' then "" else s!"; under metadata {r'}"}"
