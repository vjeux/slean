-- min-lean: 4.37.0 `reduceSmartUnfoldingCond?` is new there
import Lean

/-! Lean 4.37.0's `reduceSmartUnfoldingCond?` begins with `match_expr e`, which in `MetaM` instantiates `e` first where a metavariable
is its head: the metavariables in it that have a value get that gone through, too, and keep it so. `smartUnfoldingReduce?` asks it for
each application of a definition's smart unfolding that isn't in a marked `match`. Whoever reads a metavariable's value without
`instantiateMVars` sees it. -/

open Lean Meta

def twice (n : Nat) : Nat := n + n

/-- `n` stands beside the `match`. -/
def beside (n : Nat) (k : Nat) : Nat :=
  n + match k with
    | 0 => 0
    | k + 1 => beside n k

/-- `n` stands in a branch of it only. -/
def inside (n : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => n
  | k + 1 => inside n k + 1

/-- `n` stands under an `if`, in the branch that's taken or in the other one. -/
def under (n : Nat) (b : Bool) (k : Nat) : Nat :=
  (bif b then n else 1) + match k with
    | 0 => 0
    | k + 1 => under n b k

/-- What's asked with `?f (twice ?x)`: `?x` stands for `twice ?y`, and `?y` for 3. Does anybody go through `?x`'s value? -/
def after (what : String) (function : Option Expr) (of : Expr → Expr) (ask : Expr → MetaM Expr) : MetaM Unit := do
  let nat := mkConst ``Nat
  let x ← mkFreshExprMVar nat
  let y ← mkFreshExprMVar nat
  y.mvarId!.assign (mkNatLit 3)
  x.mvarId!.assign (mkApp (mkConst ``twice) y)
  let f ← mkFreshExprMVar (← mkArrow nat nat)
  if let some function := function then f.mvarId!.assign function
  let r ← ask (of (mkApp f (mkApp (mkConst ``twice) x)))
  let some v ← getExprMVarAssignment? x.mvarId! | throwError "no value"
  let head := if r.getAppFn.isMVar then "a metavariable's" else s!"{r.getAppFn}"
  logInfo m!"{what}: {head}, and x's value {if v.hasExprMVar then "is as it was" else "was gone through"}"

run_meta do
  let nat := mkConst ``Nat
  let one := mkNatSucc (mkConst ``Nat.zero)
  let ofs : List (String × (Expr → Expr)) :=
    [("beside", fun e => mkApp2 (mkConst ``beside) e one),
      ("inside", fun e => mkApp2 (mkConst ``inside) e one),
      ("under, taken", fun e => mkApp3 (mkConst ``under) e (mkConst ``true) one),
      ("under, not taken", fun e => mkApp3 (mkConst ``under) e (mkConst ``false) one),
      ("beside, stuck", fun e => mkApp2 (mkConst ``beside) e (mkConst ``Nat.zero |> mkApp (mkConst ``twice))),
      ("beside, the match's own", fun e => mkApp2 (mkConst ``beside) one e)]
  let functions := [("no value", none), ("twice", some (mkConst ``twice)),
    ("a lambda", some (.lam `n nat (mkApp (mkConst ``twice) (.bvar 0)) .default))]
  let asks : List (String × (Expr → MetaM Expr)) :=
    [("unfoldDefinition?", fun e => return (← unfoldDefinition? e).getD e),
      ("whnfR", whnfR),
      ("whnfCore", whnfCore),
      ("whnf", whnf),
      ("isDefEq", fun e => return toExpr (← isDefEq e (mkNatLit 100))),
      ("without smart unfolding", fun e => withOptions (smartUnfolding.set · false) (return (← unfoldDefinition? e).getD e))]
  for (which, of) in ofs do
    for (called, function) in functions do
      for (what, ask) in asks do
        after s!"{which}, {called}: {what}" function of ask
