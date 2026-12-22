import Lean

/-!
spec 027 FR14: `whnfCore` unfolds a definition at an application's head only when it is an
auxiliary recursor (`isAuxDef`), and the answer for an imported constant may come from a
per-thread memo. Imported auxiliary recursors (`Nat.casesOn`, `Nat.recOn`, `Eq.ndrec`), one of the
current module (`T.casesOn`), and imported definitions that are not (`id`, `Nat.add`), each
reduced again and again, give reference Lean's results.
-/

inductive T where
  | a
  | b

open Lean Elab Term Meta in
#eval show TermElabM Unit from do
  let ss : List Term := [
      ← `(Nat.casesOn (motive := fun _ => Nat) (5 : Nat) 1 (fun n => n)),
      ← `(Nat.recOn (motive := fun _ => Nat) (2 : Nat) 7 (fun _ r => r + 1)),
      ← `(T.casesOn (motive := fun _ => Nat) T.b 1 2),
      ← `(@Eq.ndrec Nat 3 (fun _ => Nat) 4 3 rfl),
      ← `(id (5 : Nat)),
      ← `(Nat.add 2 3)
    ]
  let es ← ss.mapM fun (s : Term) => elabTerm s none
  for _ in [0:3] do
    for e in es do
      logInfo m!"{← whnfCore e}"
