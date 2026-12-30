import Lean
/-! A block of unsafe definitions: `f`'s check has to unfold `g`, whose value has a metavariable, and whose own turn comes later. `g` is `K`'s rule on a proof whose type has it:
Lean's kernel leaves the proof as it is there, wherever in the type's index the metavariable stands. (By kernel-perf.) -/
open Lean Meta
axiom h {α : Type} (x : α) : x = x
def kind : Except Kernel.Exception Environment → String
  | .ok _ => "ok"
  | .error e => match e with
    | .appTypeMismatch .. => "appTypeMismatch" | .declHasMVars _ n _ => s!"declHasMVars {n}" | .declTypeMismatch .. => "declTypeMismatch"
    | .unknownConstant _ n => s!"unknownConstant {n}" | .other m => s!"other: {m}" | .declHasFVars .. => "declHasFVars" | _ => "another"
run_meta do
  let env ← getEnv
  let nat := mkConst ``Nat
  let m : Expr := .mvar ⟨`m⟩
  let fnT : Expr := .forallE `x nat nat .default
  let cast (T a : Expr) := mkAppN (mkConst ``Eq.rec [1, 1]) #[T, a, mkLambda `b .default T (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) T (a.liftLooseBVars 0 1) (mkBVar 0)) nat), mkNatLit 5, a, mkApp2 (mkConst ``h) T a]
  let letT (b : Expr) : Expr := .letE `y nat (mkNatLit 1) b false
  for (what, T, a) in [("the index itself", nat, m), ("in a function", fnT, mkLambda `x .default nat m), ("in a function's domain", .forallE `x nat nat .default, mkLambda `x .default (mkApp (mkLambda `t .default nat nat) m) (mkBVar 0)),
      ("behind a let", nat, letT m), ("in an application", nat, mkApp (mkConst ``Nat.succ) m), 
      ("for a variable that nobody reads", nat, mkApp (mkLambda `y .default nat (mkNatLit 1)) m), ("in a function's text around a number", fnT, mkLambda `x .default nat (mkApp (mkLambda `y .default nat (mkNatLit 1)) m)),
      ("under metadata", nat, .mdata ⟨[(`k, .ofNat 1)]⟩ m), ("a number", nat, mkNatLit 1), ("a function without one", fnT, mkLambda `x .default nat (mkBVar 0))] do
    let g : DefinitionVal := { name := `g, levelParams := [], type := nat, value := cast T a, hints := .regular 1, safety := .unsafe, all := [`f, `g] }
    let five := mkApp3 (mkConst ``Eq [1]) nat (mkNatLit 5) (mkNatLit 5)
    let f : DefinitionVal := { name := `f, levelParams := [], type := nat, value := mkApp (mkLambda `p .default five (mkNatLit 0)) (mkApp2 (mkConst ``Eq.refl [1]) nat (mkConst `g)), hints := .regular 1, safety := .unsafe, all := [`f, `g] }
    IO.println s!"{what}: {kind (env.addDeclCore 0 1000 (.mutualDefnDecl [f, g]) none)}"
