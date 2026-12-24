import Lean
/-! Where `letToHave` must leave a `let`, called by name and by `simp`: the rest needs its value, or has a goal in it, which may still need
whatever it is given. What it says of a term that has no `let`, and of a `let` that doesn't type-check. -/
open Lean Meta
def cfg : Simp.Config := { zeta := false, zetaDelta := false, beta := false, eta := false, iota := false, proj := false, decide := false, failIfUnchanged := false }
def both (what : String) (e : Expr) : MetaM Unit := do
  let kinds (e : Expr) : Array (Name × Bool) := Id.run do
    let mut out := #[]
    let mut todo := #[e]
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      match e with
      | .letE n t v b nd => out := out.push (n, nd); todo := todo ++ #[b, v, t]
      | .app f a => todo := todo ++ #[a, f]
      | .lam _ t b _ | .forallE _ t b _ => todo := todo ++ #[b, t]
      | .mdata _ b | .proj _ _ b => todo := todo.push b
      | _ => pure ()
    return out
  let said (e : Expr) := ", ".intercalate ((kinds e).toList.map fun (n, nd) => s!"{if nd then "have" else "let"} {n}")
  let r ← letToHave e
  let s ← simp e (← Simp.mkContext cfg)
  IO.println s!"{what}: {said e} ⇒ {said r}{if r == s.1.expr then "" else s!"; by simp {said s.1.expr}"}"
run_meta do
  let nat := mkConst ``Nat
  let two := mkNatLit 2
  let goal := mkFreshExprMVar nat .syntheticOpaque
  let lets (xs : Array Expr) (e : Expr) := mkLetFVars (usedLetOnly := false) xs e
  withLetDecl `α (mkSort 1) nat fun α => do
    both "a variable's type" (← lets #[α] (← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (mkNatAdd x two)))
    both "a variable's type, not needed" (← lets #[α] (← withLocalDeclD `x α fun x => mkLambdaFVars #[x] x))
    withLocalDeclD `x α fun x => do
      both "a goal under it" (← lets #[α] (← mkLambdaFVars #[x] (← goal)))
      let y ← withLetDecl `y α x fun y => do lets #[y] (← goal)
      both "a goal under it and another" (← lets #[α] (← mkLambdaFVars #[x] y))
  withLetDecl `n nat two fun n => do
    both "a goal" (← lets #[n] (← goal))
    both "a goal beside it" (← lets #[n] (mkNatAdd n (← withLetDecl `m nat n fun m => do lets #[m] (← goal))))
    let fin := mkApp (mkConst ``Fin) n
    -- `f`'s type names `n`, and the goal gets `f` alone
    let g ← withLocalDeclD `f fin fun f => do
      let e ← withLetDecl `h fin f fun h => do lets #[h] (← goal)
      mkLambdaFVars #[f] e
    both "a goal, by a type that names it" (← lets #[n] g)
    both "by a proof" (← lets #[n] (← mkDecideProof (← mkEq n two)))
    both "none" (mkNatAdd two two)
  let m ← goal
  both "a goal outside" (mkLet `n nat two m)
  -- a goal under `let y : β := z`, for any `β`, which gets `x : α` for `y`: that it can need `α`, `x`'s type says
  let rec last : Expr → Expr | .lam _ _ b _ | .letE _ _ _ b _ => last b | e => e.getAppFn
  let d := last (← withLocalDeclD `β (mkSort 1) fun β => withLocalDeclD `z β fun z => withLetDecl `y β z fun y => do
    mkLambdaFVars #[β, z, y] (← goal))
  withLetDecl `α (mkSort 1) nat fun α => withLocalDeclD `x α fun x => do
    both "a goal, by a variable's type alone" (← lets #[α] (← mkLambdaFVars #[x] (mkApp3 d α x x)))
set_option trace.Meta.letToHave true in
run_meta do
  let nat := mkConst ``Nat
  discard <| letToHave (mkNatAdd (mkNatLit 1) (mkNatLit 2))
  discard <| letToHave (mkLambda `x .default nat (mkLet `n nat (mkNatLit 2) (mkNatAdd (mkBVar 0) (mkBVar 1)) true))
  discard <| letToHave (mkLambda `x .default nat (mkLet `n nat (mkNatLit 2) (mkNatAdd (mkBVar 0) (mkBVar 1))))
-- `let n := 2; let x : t := v; x + n`, by name and by `simp`: the same errors, where `simp` had one of slean's own
run_meta do
  let nat := mkConst ``Nat
  let three := mkNatLit 3
  let bad := #[
    ("a value of another type", nat, mkStrLit "a"), ("another", mkConst ``Bool, three), ("a type that is none", three, three),
    ("no function", nat, mkApp three three), ("an argument of another type", nat, mkApp (mkConst ``Nat.succ) (mkStrLit "a")),
    ("a projection of no structure", nat, .proj ``Nat 0 three), ("a field that isn't there", nat, .proj ``Prod 2 three),
    ("a structure that isn't there", nat, .proj `Nowhere 0 three)]
  for (what, t, v) in bad do
    let e := mkLet `n nat (mkNatLit 2) (mkLet `x t v (mkNatAdd (.bvar 0) (.bvar 1)))
    let say (r : MetaM Expr) := try return m!"{← r}" catch ex => return ex.toMessageData
    logInfo m!"{what}, by name: {← say (letToHave e)}"
    logInfo m!"{what}, by simp: {← say do return (← simp e (← Simp.mkContext cfg)).1.expr}"
