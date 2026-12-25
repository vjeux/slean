import Lean
/-!
spec 023 FR119: the pieces of what `mkAppM`, `mkEqSymm`, `mkCongr`, … say of a term that doesn't fit.
-/
open Lean Meta
/-- the pieces of a message, as they stand in it -/
partial def pieces : MessageData → String
  | .ofFormatWithInfos f => s!"{repr f.fmt.pretty}"
  | .compose a b => s!"({pieces a} ++ {pieces b})"
  | .nest n a => s!"nest {n} {pieces a}"
  | .group a => s!"group {pieces a}"
  | .tagged n a => s!"tag {n} {pieces a}"
  | .withContext _ a => s!"ctx {pieces a}"
  | .withNamingContext _ a => s!"naming {pieces a}"
  | .ofLazy .. => "…"
  | .ofGoal _ => "goal"
  | .ofWidget _ a => s!"widget {pieces a}"
  | .trace .. => "trace"
  | .ofOriginatingSyntax _ a => s!"syntax {pieces a}"
def say (what : String) (x : MetaM Expr) : MetaM Unit := do
  let r ← try let r ← x; pure s!"{r}" catch | .error _ m => pure s!"error: {pieces m}" | e => pure s!"internal {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"
run_meta do
  let nat := mkConst ``Nat
  let nn ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `f nn fun f => do
    let n := mkNatLit 2
    say "mkEqSymm" (mkEqSymm x)
    say "mkEqTrans" (mkEqTrans x x)
    say "mkEqTrans" (mkEqTrans (← mkEqRefl x) (← mkEqRefl n))
    say "mkHEqSymm" (mkHEqSymm x)
    say "mkHEqTrans" (mkHEqTrans x x)
    say "mkEqOfHEq" (mkEqOfHEq x)
    say "mkHEqOfEq" (mkHEqOfEq x)
    say "mkCongrArg" (mkCongrArg f x)
    say "mkCongrArg" (mkCongrArg x (← mkEqRefl x))
    say "mkCongrFun" (mkCongrFun x x)
    say "mkCongrFun" (mkCongrFun (← mkEqRefl x) x)
    say "mkCongr" (mkCongr x x)
    say "mkCongr" (mkCongr (← mkEqRefl x) (← mkEqRefl x))
    say "mkEqNDRec" (mkEqNDRec x x x)
    say "mkEqNDRec" (mkEqNDRec x x (← mkEqRefl x))
    say "mkEqRec" (mkEqRec x x x)
    say "mkEqRec" (mkEqRec x x (← mkEqRefl x))
    say "mkEqMP" (mkEqMP x x)
    say "mkEqMPR" (mkEqMPR x x)
    say "mkNoConfusion" (mkNoConfusion x x)
    say "mkNoConfusion" (mkNoConfusion x (← mkEqRefl f))
    say "mkProjection" (mkProjection x `fst)
    say "mkProjection" (mkProjection (← mkAppM ``Prod.mk #[x, x]) `foo)
    say "mkAppM" (mkAppM ``Nat.add #[x, x, x])
    say "mkAppM" (mkAppM ``Nat.add #[f])
    say "mkAppM" (mkAppM ``Nat.rec #[])
    say "mkAppM" (mkAppM `nowhere #[])
    say "mkAppM'" (mkAppM' x #[x])
    say "mkAppM'" (mkAppM' f #[f])
    say "mkAppM'" (mkAppM' f #[x, x])
    say "mkAppOptM" (mkAppOptM ``Nat.add #[some x, some x, some x])
    say "mkAppOptM" (mkAppOptM ``Nat.add #[none, some f])
    say "mkAppOptM" (mkAppOptM ``id #[none, none])
    say "mkAppOptM'" (mkAppOptM' f #[some x, some x])
    say "mkAppOptM'" (mkAppOptM' f #[some f])
    say "mkDecide" (mkDecide x)
    say "mkListLit" (mkListLit nat [f])
    say "mkFunExt" (mkFunExt x)
    say "mkPropExt" (mkPropExt x)
    say "mkOfEqTrue" (mkOfEqTrueCore x x |> pure)
    say "mkAbsurd" (mkAbsurd x x x)
    say "mkLetCongr" (mkLetCongr x x)
    say "mkLetValCongr" (mkLetValCongr x x)
    say "mkImpCongr" (mkImpCongr x x)
    say "mkForallCongr" (mkForallCongr x)
    say "mkAdd" (mkAdd f f)
    say "mkLT" (mkLT f f)
    say "mkLe" (mkLE x f)
