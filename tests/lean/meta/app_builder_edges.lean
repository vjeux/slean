import Lean
/-!
spec 027 FR67: `mkNoConfusion` where an equation's sides are other constructors than its type says, and where the inductive type hasn't got
the constructions that it goes by, or another one under their name; and at which transparency `mkAppM` and `mkAppOptM` compare a type.
-/
open Lean Meta

def ask (x y : Expr) (ty? : Option Expr := none) : MetaM Unit := do
  try
    let eq ← match ty? with
      | some ty => pure (mkApp3 (mkConst ``Eq [1]) ty x y)
      | none => mkEq x y
    withLocalDeclD `h eq fun h => do IO.println s!"{← ppExpr (← mkNoConfusion (mkConst ``False) h)}"
  catch ex => IO.println s!"threw: {← ex.toMessageData.toString}"

-- the number of a constructor tells them apart, not its name
run_meta
  for (x, y) in [(mkConst ``true, mkNatLit 0), (mkConst ``false, mkNatLit 0), (mkConst ``true, mkNatLit 7), (mkNatLit 7, mkConst ``true),
      (mkNatLit 7, mkNatLit 0), (mkNatLit 7, mkNatLit 7), (mkConst ``true, mkConst ``true)] do
    ask x y (← inferType x)

-- made by hand, without `ctorIdx` and `noConfusion`, and with a number for one of them
run_meta do
  let t := mkConst `T
  addDecl <| .inductDecl [] 0 [{ name := `T, type := mkSort 1, ctors := [{ name := `T.a, type := t },
    { name := `T.b, type := .forallE `n (mkConst ``Nat) t .default }, { name := `T.c, type := .forallE `x t t .default }] }] false
  addDecl <| .defnDecl { name := `T.b.noConfusion, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, hints := .abbrev, safety := .safe }
def b (n : Nat) := mkApp (mkConst `T.b) (mkNatLit n)
run_meta ask (b 1) (b 2)
run_meta ask (mkApp (mkConst `T.c) (b 1)) (mkApp (mkConst `T.c) (b 2))
run_meta ask (mkConst `T.a) (b 2)
run_meta ask (mkConst `T.a) (mkConst `T.a)

@[irreducible] def Hidden := Nat
def Plain := Nat
@[reducible] def Seen := Nat
run_meta
  for t in [TransparencyMode.none, .reducible, .instances, .implicit, .default, .all] do
    for ty in [``Hidden, ``Plain, ``Seen] do
      withLocalDeclD `x (mkConst ty) fun x => do
        let said (e : MetaM Expr) : MetaM String := withTransparency t <| try return s!"{← ppExpr (← e)}" catch _ => return "threw"
        IO.println s!"{repr t} {ty}: {← said (mkAppOptM ``Nat.succ #[some x])}, {← said (mkAppM ``Nat.succ #[x])}"
