import Lean

/-! spec 014 FR80: no declaration of an inductive type replaces a constant. Each name one declares or may
declare is taken by an axiom before it, in turn: the declaration is refused for the names it declares, and
leaves the axiom as it was for the others. -/

open Lean

inductive L (α : Type) where
  | nil : L α
  | cons : α → L α → L α

run_meta do
  let env ← getEnv
  let (T, U) := (mkConst `T, mkConst `U)
  let arrow (a b : Expr) := mkForall `x .default a b
  let list (a : Expr) := mkApp (mkConst ``L) a
  let type (name : Name) (ctors : List (Name × Expr)) : InductiveType :=
    { name, type := mkSort 1, ctors := ctors.map fun (name, type) => { name, type } }
  let names := [`T, `T.a, `T.b, `T.rec, `T.rec_1, `T.rec_2, `T.rec_3, `U, `U.a, `U.rec, `U.rec_1, `T.casesOn]
  for (label, types) in [
      ("plain", [type `T [(`T.a, T), (`T.b, arrow T T)]]),
      ("nested", [type `T [(`T.a, arrow (list (list T)) T)]]),
      ("mutual", [type `T [(`T.a, T), (`T.b, arrow U T)], type `U [(`U.a, arrow T U)]])] do
    for isUnsafe in [false, true] do
      let mut (refused, changed) := (#[], #[])
      for n in names do
        let ax : Declaration := .axiomDecl { name := n, levelParams := [], type := mkConst ``Nat, isUnsafe := false }
        let .ok taken := env.addDeclCore 0 1000 ax none | throwError "no axiom {n}"
        match taken.addDeclCore 0 1000 (.inductDecl [] 0 types isUnsafe) none with
        | .ok after => unless after.find? n matches some (.axiomInfo _) do changed := changed.push n
        | .error (.alreadyDeclared _ m) => refused := refused.push (if m == n then n else n ++ m)
        | .error e => throwError e.toMessageData {}
      IO.println s!"{label}, unsafe {isUnsafe}: refused {refused}, changed {changed}"
