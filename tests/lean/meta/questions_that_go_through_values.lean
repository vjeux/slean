import Lean

/-! `instantiateMVars e` keeps the values of the metavariables in `e` as it leaves them. Whoever reads one later without
`instantiateMVars` sees whether somebody went through it. Two kinds of questions do so though they come to nothing:

- `match_expr e with` in `MetaM` instantiates `e` first where a metavariable is its head (`instantiateMVarsIfMVarApp`), one
  without a value, too, which no pattern matches;
- a type class search instantiates its goal before it looks at it, and can end stuck, with an exception. -/

open Lean Meta

def twice (n : Nat) : Nat := n + n

/-- What's asked with `?f (twice ?x)`, of the type `type`: `?x` stands for `twice ?y`, and `?y` for 3. Does anybody go through
`?x`'s value? -/
def after (what : String) (type : Expr) (function : Option Expr) (ask : Expr → MetaM String) : MetaM Unit := do
  let nat := mkConst ``Nat
  let x ← mkFreshExprMVar nat
  let y ← mkFreshExprMVar nat
  y.mvarId!.assign (mkNatLit 3)
  x.mvarId!.assign (mkApp (mkConst ``twice) y)
  let f ← mkFreshExprMVar (← mkArrow nat type)
  if let some function := function then f.mvarId!.assign function
  let said ← try ask (mkApp f (mkApp (mkConst ``twice) x)) catch _ => pure "throws"
  let some v ← getExprMVarAssignment? x.mvarId! | throwError "no value"
  logInfo m!"{what}: {said}, and x's value {if v.hasExprMVar then "is as it was" else "was gone through"}"

def headOf (e : Expr) : String := if e.getAppFn.isMVar then "a metavariable's" else s!"{e.getAppFn}"

run_meta do
  let true' := mkConst ``True
  let nat := mkConst ``Nat
  let yes := Expr.lam `n nat (mkApp2 (mkConst ``eq_true) true' (mkConst ``trivial)) .default
  let no := Expr.lam `n nat (mkApp2 (mkConst ``eq_false) (mkConst ``False) (mkConst ``not_false)) .default
  let trivial' := Expr.lam `n nat (mkConst ``trivial) .default
  let eqTrue ← mkEq true' true'
  let eqFalse ← mkEq (mkConst ``False) (mkConst ``False)
  for (called, function) in [("no value", none), ("a value", some yes)] do
    after s!"mkOfEqTrue, {called}" eqTrue function fun h => return headOf (← mkOfEqTrue h)
  for (called, function) in [("no value", none), ("a value", some no)] do
    after s!"mkOfEqFalse, {called}" eqFalse function fun h => return headOf (← mkOfEqFalse h)
  for (called, function) in [("no value", none), ("a value", some trivial')] do
    after s!"mkEqTrue, {called}" true' function fun h => return headOf (← mkEqTrue h)
  for (called, function) in [("no value", none), ("a value", some (mkConst ``twice))] do
    after s!"getNatValue?, {called}" nat function fun e => return s!"{← getNatValue? e}"
    after s!"evalNat, {called}" nat function fun e => return s!"{← (evalNat e).run}"
    after s!"isDefEq with a number, {called}" nat function fun e => return s!"{← isDefEq e (mkNatLit 2)}"

/-! What ends stuck, and what doesn't. -/

run_meta do
  let nat := mkConst ``Nat
  let prop := mkSort 0
  let decidable (of : Expr → Expr) (e : Expr) := mkApp (mkConst ``Decidable) (of e)
  let goals : List (String × Expr × (Expr → Expr)) :=
    [("e", prop, decidable id), ("¬e", prop, decidable mkNot), ("¬¬e", prop, decidable fun e => mkNot (mkNot e)),
      ("e ∧ True", prop, decidable fun e => mkAnd e (mkConst ``True)),
      ("e ∨ False", prop, decidable fun e => mkOr e (mkConst ``False)),
      ("e → False", prop, decidable fun e => mkForall `h .default e (mkConst ``False)),
      ("5 = e", nat, decidable fun e => mkApp3 (mkConst ``Eq [1]) nat (mkNatLit 5) e),
      ("Fin (e + 1)", nat, fun e => mkApp (mkConst ``Inhabited [1]) (mkApp (mkConst ``Fin) (mkNatSucc e))),
      ("Fin e", nat, fun e => mkApp (mkConst ``Inhabited [1]) (mkApp (mkConst ``Fin) e)),
      ("Add of a type e", mkSort 1, fun e => mkApp (mkConst ``Add [0]) e)]
  for (called, type, goal) in goals do
    let asks : List (String × (Expr → MetaM String)) :=
      [("synthInstance?", fun e => return s!"{(← synthInstance? (goal e)).isSome}"),
        ("trySynthInstance", fun e => return match ← trySynthInstance (goal e) with
          | .some _ => "some"
          | .none => "none"
          | .undef => "undef"),
        ("getInstances", fun e => return s!"{(← SynthInstance.getInstances (goal e)).size != 0}"),
        ("synthPending", fun e => do
          let i ← mkFreshExprMVar (goal e) .synthetic
          return s!"{← Meta.synthPending i.mvarId!}"),
        ("isDefEq with a search inside", fun e => do
          let i ← mkFreshExprMVar (goal e) .synthetic
          return s!"{← isDefEq i (← mkFreshExprMVar (goal e))}")]
    for (what, ask) in asks do
      after s!"{called}: {what}" type none ask

/-! The same in a comparison that ends stuck in a search: what it assigned is put back, what was gone through stays so. -/

run_meta withNewMCtxDepth do
  let nat := mkConst ``Nat
  for (called, config) in [("as it is", id), ("stuck throws", fun c : Meta.Config => { c with isDefEqStuckEx := true })] do
    withConfig config do
      let ofNat (a i : Expr) := mkApp3 (mkConst ``OfNat.ofNat [0]) a (mkRawNatLit 2) i
      let sum (e : Expr) : MetaM Expr := do
        let i ← mkFreshExprMVar (mkApp3 (mkConst ``HAdd [0, 0, 0]) nat nat nat) .synthetic
        return mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat i e (ofNat nat (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 2)))
      after s!"{called}: isDefEq of sums" nat none fun e => do return s!"{← isDefEq (← sum e) (← sum (mkNatLit 7))}"
      after s!"{called}: isDefEq of a sum and a number" nat none fun e => do return s!"{← isDefEq (← sum e) (mkNatLit 7)}"
      after s!"{called}: whnf of a match" nat none fun e => do
        let some t ← unfoldDefinition? (mkApp (mkConst ``Nat.pred) e) | return "nothing"
        return headOf (← whnf t)
      after s!"{called}: kabstract" nat none fun e => do return s!"{(← kabstract (← sum e) e).hasLooseBVars}"
