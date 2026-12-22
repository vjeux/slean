import Lean
open Lean

/-! Every name an inductive declaration makes, taken by an axiom before it. -/
inductive L (α : Type) where
  | nil : L α
  | cons : α → L α → L α

def add (label : String) (env : Environment) (d : Declaration) (names : List Name) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 d none with
  | .ok e =>
    -- nothing the environment had may have changed
    let changed := names.filter fun n => match env.find? n, e.find? n with
      | some a, some b => a.type != b.type || a.isAxiom != b.isAxiom
      | some _, none => true
      | none, _ => false
    IO.println s!"{label}: accept, changed {changed}, declared {names.filter (e.contains ·)}"
  | .error x => IO.println s!"{label}: reject, {((← (x.toMessageData {}).toString).splitOn "\n").head!}"

run_meta do
  let env ← getEnv
  let T := mkConst `T
  let U := mkConst `U
  let arrow (a b : Expr) := mkForall `x .default a b
  let plain : List InductiveType := [{ name := `T, type := mkSort 1, ctors := [{ name := `T.a, type := T }, { name := `T.b, type := arrow T T }] }]
  let nested : List InductiveType := [{ name := `T, type := mkSort 1, ctors := [{ name := `T.a, type := arrow (mkApp (mkConst ``L) (mkApp (mkConst ``L) T)) T }] }]
  let mutual' : List InductiveType := [
    { name := `T, type := mkSort 1, ctors := [{ name := `T.a, type := T }, { name := `T.b, type := arrow U T }] },
    { name := `U, type := mkSort 1, ctors := [{ name := `U.a, type := arrow T U }] }]
  let ax (n : Name) : Declaration := .axiomDecl { name := n, levelParams := [], type := mkConst ``Nat, isUnsafe := false }
  let all := [`T, `T.a, `T.b, `T.rec, `T.rec_1, `T.rec_2, `T.rec_3, `U, `U.a, `U.rec, `U.rec_1, `T.casesOn]
  for (l, tys) in [("plain", plain), ("nested", nested), ("mutual", mutual')] do
    for uns in [false, true] do
      add s!"{l} {uns} nothing taken" env (.inductDecl [] 0 tys uns) all
      for n in all do
        match env.addDeclCore 200000000 10000 (ax n) none with
        | .ok e => add s!"{l} {uns} {n} taken" e (.inductDecl [] 0 tys uns) all
        | .error _ => IO.println "no axiom"
