import Lean
/-!
spec 027 FR43: what a file can still say of an imported constant after it was asked about: a `_sunfold` body, matcher info, a
class, its reducibility, a name that hides it.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"

def nat := mkConst ``Nat

-- a `_sunfold` for an imported constant
run_meta do
  let e := mkApp (mkConst ``Nat.pred) (mkNatLit 3)
  let fact := mkApp2 (mkConst ``Nat.sub) (mkNatLit 7) (← mkFreshExprMVar nat)
  tell "before" do return s!"{← ppExpr (← whnfCore e)} {← ppExpr (← whnf e)} {← ppExpr ((← unfoldDefinition? e).getD e)}"
  tell "before 2" do return s!"{(← whnf fact).getAppFn}"
  let v := mkLambda `n .default nat (mkNatLit 40)
  addDecl <| .defnDecl { name := ``Nat.pred ++ `_sunfold, levelParams := [], type := ← mkArrow nat nat, value := v, hints := .abbrev, safety := .safe }
  tell "after" do return s!"{← ppExpr (← whnfCore e)} {← ppExpr (← whnf e)} {← ppExpr ((← unfoldDefinition? e).getD e)}"
  tell "after, another term" do
    let e := mkApp (mkConst ``Nat.pred) (mkNatLit 4)
    return s!"{← ppExpr (← whnfCore e)} {← ppExpr (← whnf e)} {← ppExpr ((← unfoldDefinition? e).getD e)}"

-- an imported constant called a matcher by this file
run_meta do
  let e (n : Nat) := mkApp (mkConst ``Nat.pred) (mkNatLit n)
  tell "matcher before" do return s!"{(← getMatcherInfo? ``Nat.pred).isSome} {← ppExpr (← whnfCore (e 5))} {← ppExpr (← whnfR (e 5))}"
  modifyEnv fun env => Match.Extension.addMatcherInfo env ``Nat.pred
    { numParams := 0, numDiscrs := 1, altInfos := #[], uElimPos? := none, discrInfos := #[{}], overlaps := {} }
  tell "matcher after" do return s!"{(← getMatcherInfo? ``Nat.pred).isSome} {← ppExpr (← whnfCore (e 6))} {← ppExpr (← whnfR (e 6))}"

-- an imported structure registered as a class by this file
structure Own where x : Nat
run_meta do
  let ty := mkApp (mkConst ``Option [0]) nat
  tell "class before" do return s!"{← isClass? ty} {(← synthInstance? ty).isSome}"
  match addClass (← getEnv) ``Option with
  | .ok env => setEnv env
  | .error e => IO.println s!"no class: {← e.toString}"
  tell "class after" do
    withLocalDecl `i .instImplicit ty fun _ => return s!"{← isClass? ty} {(← synthInstance? ty).isSome}"

-- an imported constant's reducibility, attributes set here
run_meta do
  let a := mkConst ``Nat.lt_irrefl
  let e := mkApp2 (mkConst ``Nat.lt) (mkNatLit 1) (mkNatLit 2)
  let f := mkApp2 (mkConst ``Nat.le) (mkNatLit 2) (mkNatLit 2)
  tell "reducible before" do return s!"{(← whnfR e).getAppFn} {← withReducible <| isDefEq e f} {a}"
  setReducibilityStatus ``Nat.lt .reducible
  tell "reducible after" do return s!"{(← whnfR e).getAppFn} {← withReducible <| isDefEq e f}"
  setReducibilityStatus ``Nat.lt .irreducible
  tell "irreducible after" do return s!"{(← whnfR e).getAppFn} {← withReducible <| isDefEq e f} {← isDefEq e f}"

-- printed names: a name that was free is taken
namespace N
def val : Nat := 1
end N
open N in
run_meta do
  tell "printed before" do return s!"{← ppExpr (mkConst ``N.val)}"
  addDecl <| .defnDecl { name := `val, levelParams := [], type := nat, value := mkNatLit 2, hints := .abbrev, safety := .safe }
  tell "printed after" do return s!"{← ppExpr (mkConst ``N.val)} {← ppExpr (mkConst `val)}"

-- a local variable of the same name
open N in
run_meta do
  tell "printed" do return s!"{← ppExpr (mkConst ``N.val)}"
  withLocalDeclD `val nat fun x => do
    tell "printed under a variable" do return s!"{← ppExpr (mkConst ``N.val)} {← ppExpr x}"
  tell "printed again" do return s!"{← ppExpr (mkConst ``N.val)}"
