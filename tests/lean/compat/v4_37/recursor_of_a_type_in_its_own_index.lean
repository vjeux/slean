import Lean

/-!
spec 036 FR5: the recursor of an unsafe type a constructor of which takes the type itself for an index.
Lean's kernel takes such an argument for no recursive one (`is_valid_ind_app`, src/kernel/inductive.cpp:
its last loop), so that the constructor's case has no induction hypothesis for it. slean builds the stored
recursors a second time, for their sharing (`inductive_recursor_sharing.lean`), and did so without that
rule: the recursor in the environment was another than the one its kernel had checked. A safe type's
constructor of this shape is refused before.
-/

open Lean

def nat := mkConst ``Nat

/-- `inductive T : Type → Type 1`, with the constructors `cs`. -/
def block (cs : List (Name × Expr)) (isUnsafe : Bool) : Declaration :=
  let ctors : List Constructor := cs.map fun (n, type) => { name := `T ++ n, type }
  .inductDecl [] 0 [{ name := `T, type := .forallE `a (mkSort 1) (mkSort 2) .default, ctors }] isUnsafe

axiom small : Type 1 → Type
def at' (a : Expr) := mkApp (mkConst `T) a
/-- `T (small (T Nat))` -/
def inside := at' (mkApp (mkConst ``small) (at' nat))
def arrow (a b : Expr) := Expr.forallE `x a b .default

run_meta do
  let shapes : List (String × List (Name × Expr)) := [
    ("itself", [(`mk, arrow inside (at' nat))]),
    ("a function to it", [(`mk, arrow (arrow nat inside) (at' nat))]),
    ("beside a recursive argument", [(`mk, arrow (at' nat) (arrow inside (at' nat)))]),
    ("in one of two constructors", [(`l, arrow inside (at' nat)), (`r, arrow (at' nat) (at' (arrow nat nat)))]),
    ("for no other index", [(`mk, arrow (at' (mkApp (mkConst ``List [0]) nat)) (at' nat))])]
  for (what, cs) in shapes do
    for isUnsafe in [true, false] do
      let safety := if isUnsafe then "unsafe" else "safe"
      match (← getEnv).addDeclCore 200000000 10000 (block cs isUnsafe) none with
      | .error e => IO.println s!"{what}, {safety}: {← (e.toMessageData {}).toString}"
      | .ok env =>
        let some (.recInfo r) := env.find? `T.rec | IO.println s!"{what}, {safety}: no recursor"
        IO.println s!"{what}, {safety}: {r.type}"
        for rule in r.rules do IO.println s!"  {rule.ctor}, {rule.nfields} fields: {rule.rhs}"
