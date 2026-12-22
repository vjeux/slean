import Lean
/-!
spec 027 FR43: a structure of this file, asked about before Lean calls it one, after a rollback, and declared again in another
way.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat

/-- `structure St where (a : Nat) (b : Nat)`, or with the fields swapped, or an inductive type only. -/
def declare (fields : List Name) (asStructure : Bool) : MetaM Unit := do
  let st := mkConst `St
  let ty := fields.foldr (fun f t => mkForall f .default nat t) st
  addDecl <| .inductDecl [] 0 [{ name := `St, type := mkSort 1, ctors := [{ name := `St.mk, type := ty }] }] false
  for (f, i) in fields.zipIdx do
    let v := mkLambda `s .default st (.proj `St i (.bvar 0))
    addDecl <| .defnDecl { name := `St ++ f, levelParams := [], type := ← mkArrow st nat, value := v, hints := .abbrev, safety := .safe }
    setReducibilityStatus (`St ++ f) .reducible
    modifyEnv fun env => addProjectionFnInfo env (`St ++ f) `St.mk 0 i false
  if asStructure then
    modifyEnv fun env => registerStructure env { structName := `St, fields := fields.toArray.map fun f => { fieldName := f, projFn := `St ++ f, subobject? := none, binderInfo := .default, autoParam? := none } }

def ask (w : String) : MetaM Unit := tell w do
  withLocalDeclD `x (mkConst `St) fun x => withLocalDeclD `y (mkConst `St) fun y => do
    let a (e : Expr) := mkApp (mkConst `St.a) e
    let b (e : Expr) := mkApp (mkConst `St.b) e
    let mk (p q : Expr) := mkApp2 (mkConst `St.mk) p q
    let m ← mkFreshExprMVar nat
    let n ← mkFreshExprMVar nat
    let p ← mkFreshExprMVar (mkConst `St)
    let r1 ← isDefEq x (mk (a x) (b x))
    let r2 ← isDefEq x (mk (b x) (a x))
    let r3 ← isDefEq x (mk m n)
    let r4 ← isDefEq (a p) (mkNatLit 3)
    let r5 ← whnfR (a (mk (mkNatLit 1) (mkNatLit 2)))
    let r6 ← whnfCore (.proj `St 0 (mk (mkNatLit 1) (mkNatLit 2)))
    let r7 ← isDefEq (a x) (a y)
    let r8 ← whnf (mkApp (mkConst `St.a) x)
    return s!"{isStructure (← getEnv) `St} {r1} {r2} {r3} {← ppExpr (← instantiateMVars m)} {r4} {← ppExpr (← instantiateMVars p)} {← ppExpr r5} {← ppExpr r6} {r7} {← ppExpr r8}"

run_meta do
  let s ← saveState
  for (what, fs, asSt) in [("a structure", [`a, `b], true), ("fields the other way", [`b, `a], true), ("only an inductive type", [`a, `b], false), ("again a structure", [`a, `b], true)] do
    declare fs asSt
    ask what
    ask (what ++ ", again")
    s.restore
  declare [`a, `b] false
  ask "inductive"
  modifyEnv fun env => registerStructure env { structName := `St, fields := #[`a, `b].map fun f => { fieldName := f, projFn := `St ++ f, subobject? := none, binderInfo := .default, autoParam? := none } }
  ask "called a structure after"
  modifyEnv fun env => registerStructure env { structName := `St, fields := #[`b, `a].map fun f => { fieldName := f, projFn := `St ++ f, subobject? := none, binderInfo := .default, autoParam? := none } }
  ask "called another structure"
