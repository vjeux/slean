import Lean
/-!
spec 027 FR43: a constant asked about before it exists: `Meta`'s cache keeps `whnf`'s answer for it. And an imported inductive
type that this file registers as a structure.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat

run_meta do
  let ty := mkApp (mkConst ``Squash [1]) nat
  let ask (w : String) : MetaM Unit := tell w do
    withLocalDeclD `x (mkApp (mkConst ``Nonempty [1]) nat) fun x => do
      return s!"{isStructure (← getEnv) ``Nonempty} {(← whnfCore (.proj ``Nonempty 0 x)).isProj} {ty.isApp}"
  ask "before"
  modifyEnv fun env => registerStructure env { structName := ``Nonempty, fields := #[{ fieldName := `val, projFn := `Nonempty.val, subobject? := none, binderInfo := .default, autoParam? := none }] }
  ask "after"

-- `whnf` of a constant that isn't there yet
run_meta do
  let c := mkConst `later
  tell "not there" do return s!"{← ppExpr (← whnf c)}"
  addDecl <| .defnDecl { name := `later, levelParams := [], type := nat, value := mkNatLit 2, hints := .abbrev, safety := .safe }
  tell "there" do return s!"{← ppExpr (← whnf c)} {← ppExpr (← whnfCore c)} {← isDefEq c (mkNatLit 2)} {← ppExpr (← whnf (mkApp (mkLambda `x .default nat (.bvar 0)) c))}"

-- the same inside a larger closed term, and for a name the first question never named
run_meta do
  let c := mkConst `later2
  let e := mkApp2 (mkConst ``Nat.add) c (mkNatLit 1)
  tell "not there" do return s!"{(← whnf e).getAppFn}"
  addDecl <| .defnDecl { name := `later2, levelParams := [], type := nat, value := mkNatLit 2, hints := .abbrev, safety := .safe }
  tell "there" do return s!"{← ppExpr (← whnf e)} {← ppExpr (← whnf c)} {← isDefEq e (mkNatLit 3)}"
