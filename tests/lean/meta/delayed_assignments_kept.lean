import Lean
open Lean Meta

/-! What Meta's questions leave as the values of assigned metavariables where delayed assignments are inside
(spec 027 FR58). `instantiateMVars` saves a value as its first pass leaves it, a delayed assignment in place,
and what it puts in for a delayed assignment is saved for no metavariable but a pending one that isn't known
yet. -/

def f (n : Nat) : Nat := n + 2
def g (n m : Nat) : Nat := n + 2 * m
opaque h : Nat → Nat

def shown (e : Expr) (names : List (MVarId × String)) : String :=
  let e := e.replace fun
    | .mvar id => some (.const (.mkSimple ((names.lookup id).getD "?other")) [])
    | .fvar _ => some (.const `w [])
    | _ => none
  toString e

/-- `fun w => p` for a metavariable `p` with `w` in its context: the delayed metavariable, applied under the
binder, and `p` -/
def under (ty : Expr → MetaM Expr) (k : Expr → Expr → MetaM α) : MetaM (Expr × Expr × α) := do
  withLocalDeclD `w (mkConst ``Nat) fun w => do
    let p ← mkFreshExprSyntheticOpaqueMVar (← ty w)
    let l ← mkLambdaFVars #[w] p
    let r ← k w p
    return (l.bindingBody!.getAppFn, p, r)

/-- asks `?x =?= t`, and prints `?x`'s value and what is kept of the others -/
def ask (what : String) (t : Expr) (ms : List (MVarId × String)) : MetaM Unit := do
  for way in ["isDefEq", "instantiateMVars", "whnf", "whnfCore", "inferType", "kabstract", "reduce"] do
    withoutModifyingState do
      let x ← mkFreshExprMVar (← inferType t)
      let ms := (x.mvarId!, "?x") :: ms
      let r : String ← try
          match way with
          | "isDefEq" => discard <| isDefEq x t; pure (shown (← getExprMVarAssignment? x.mvarId!).get! ms)
          | "instantiateMVars" => pure (shown (← instantiateMVars t) ms)
          | "whnf" => pure (shown (← whnf t) ms)
          | "whnfCore" => pure (shown (← whnfCore t) ms)
          | "inferType" => pure (shown (← inferType t) ms)
          | "kabstract" => pure (shown (← kabstract t (mkConst ``Nat.zero)) ms)
          | _ => pure (shown (← reduce t) ms)
        catch e => pure s!"throws {((← e.toMessageData.toString).take 70).toString.replace "\n" " "}"
      let kept ← ms.filterMapM fun (id, s) => do
        let some v ← getExprMVarAssignment? id | return none
        return some s!"{s} := {shown v ms}"
      IO.println s!"{what}, {way}: {r}; kept {kept}"

run_meta do
  let nat := mkConst ``Nat
  let nn ← mkArrow nat nat
  let one := mkRawNatLit 1
  let two := mkRawNatLit 2
  -- `?p := fun y => g w y`, `?d` with one argument more than variables
  let (d, p, _) ← under (fun _ => pure nn) fun w p => do
    p.mvarId!.assign (.lam `y nat (mkApp2 (mkConst ``g) w (.bvar 0)) .default)
  ask "one argument too many" (mkApp2 d one two) [(d.mvarId!, "?d"), (p.mvarId!, "?p")]
  -- an argument that goes away
  let a ← mkFreshExprMVar nat
  let (d, p, _) ← under (fun _ => pure nat) fun _ p => p.mvarId!.assign two
  let ms := [(d.mvarId!, "?d"), (p.mvarId!, "?p"), (a.mvarId!, "?a")]
  ask "an argument that goes away" (.app d a) ms
  ask "an argument that goes away, in a function's" (.app (mkConst ``f) (.app d a)) ms
  -- one inside another, all assigned
  let (d, p, (d', p')) ← under (fun _ => pure nat) fun w p => do
    let p' ← mkFreshExprSyntheticOpaqueMVar nat
    let l ← mkLambdaFVars #[w] p'
    p'.mvarId!.assign (.app (mkConst ``f) w)
    p.mvarId!.assign (.app (mkConst ``h) (.app l.bindingBody!.getAppFn w))
    return (l.bindingBody!.getAppFn, p')
  let ms := [(d.mvarId!, "?d"), (p.mvarId!, "?p"), (d'.mvarId!, "?d'"), (p'.mvarId!, "?p'")]
  ask "one inside another" (.app d one) ms
  ask "one inside another, under a binder" (.lam `z nat (.app d (.bvar 0)) .default) ms
  -- the outer one not yet known: its value holds an unassigned metavariable beside a known delayed one
  let b ← mkFreshExprMVar nat
  let (d, p, (d', p')) ← under (fun _ => pure nat) fun w p => do
    let p' ← mkFreshExprSyntheticOpaqueMVar nat
    let l ← mkLambdaFVars #[w] p'
    p'.mvarId!.assign (.app (mkConst ``f) w)
    p.mvarId!.assign (mkApp2 (mkConst ``g) (.app l.bindingBody!.getAppFn w) b)
    return (l.bindingBody!.getAppFn, p')
  let ms := [(d.mvarId!, "?d"), (p.mvarId!, "?p"), (d'.mvarId!, "?d'"), (p'.mvarId!, "?p'"), (b.mvarId!, "?b")]
  ask "one known inside one that isn't" (.app d one) ms
  -- through a metavariable that is assigned
  let m ← mkFreshExprMVar nn
  m.mvarId!.assign (.lam `z nat (.app d (.bvar 0)) .default)
  ask "through an assigned one" (.app m two) (ms ++ [(m.mvarId!, "?m")])
  ask "through an assigned one, not applied" m (ms ++ [(m.mvarId!, "?m")])

/-! `?m := fun w => ?k w`, `?k` a known delayed assignment: which question keeps `?m`'s value as it is. -/

def chain (use : Expr → Expr → MetaM Unit) : MetaM Unit := do
  let nat := mkConst ``Nat
  let fn ← mkArrow nat nat
  let (k, inner) ← withLocalDeclD `w nat fun w => do
    let inner ← mkFreshExprSyntheticOpaqueMVar nat
    let l ← mkLambdaFVars #[w] inner
    inner.mvarId!.assign (.app (mkConst ``f) w)
    return (l, inner)
  let m ← mkFreshExprMVar fn (userName := `m)
  m.mvarId!.assign k
  use m inner

def tell (what : String) (e : Expr) : MetaM Unit := do
  let raw := e.replace fun | .mvar _ => some (.const `meta []) | _ => none
  IO.println s!"{what}: {raw}"

def askFirst (name : String) (first : Expr → Expr → MetaM Unit) : MetaM Unit :=
    withoutModifyingState <| chain fun m inner => do
  try first m inner catch e => IO.println s!"{name} throws {(← e.toMessageData.toString).take 60}"
  let some v ← getExprMVarAssignment? m.mvarId! | throwError "not assigned"
  tell s!"after {name}: the value kept" v

run_meta do
  let nat := mkConst ``Nat
  let one := mkNatLit 1
  askFirst "isDefEq 1 1" fun _ _ => discard <| isDefEq one one
  askFirst "isDefEq Nat Bool" fun _ _ => discard <| isDefEq nat (mkConst ``Bool)
  askFirst "isDefEq m m" fun m _ => discard <| isDefEq m m
  askFirst "isDefEq m f" fun m _ => discard <| isDefEq m (mkConst ``f)
  let eta := .lam `x nat (.app (mkConst ``f) (.bvar 0)) .default
  askFirst "isDefEq m (fun x => f x)" fun m _ => discard <| isDefEq m eta
  askFirst "isDefEq m Nat.succ" fun m _ => discard <| isDefEq m (mkConst ``Nat.succ)
  askFirst "isDefEq (m 1) (f 1)" fun m _ => discard <| isDefEq (.app m one) (.app (mkConst ``f) one)
  askFirst "isDefEq (m 1) 3" fun m _ => discard <| isDefEq (.app m one) (mkNatLit 3)
  askFirst "isDefEq (m 1) 4" fun m _ => discard <| isDefEq (.app m one) (mkNatLit 4)
  askFirst "isDefEq (succ (m 1)) (succ 3)" fun m _ => discard <| isDefEq (mkNatSucc (.app m one)) (mkNatSucc (mkNatLit 3))
  askFirst "isDefEq ?x m" fun m _ => do discard <| isDefEq (← mkFreshExprMVar (← mkArrow nat nat)) m
  askFirst "isDefEq ?x (m 1)" fun m _ => do discard <| isDefEq (← mkFreshExprMVar nat) (.app m one)
  askFirst "whnf (m 1)" fun m _ => discard <| whnf (.app m one)
  askFirst "kabstract (m 1) 1" fun m _ => discard <| kabstract (.app m one) one
  askFirst "kabstract Nat Bool" fun _ _ => discard <| kabstract nat (mkConst ``Bool)
  askFirst "synthInstance? (Inhabited Nat)" fun _ _ => discard <| synthInstance? (mkApp (mkConst ``Inhabited [1]) nat)
