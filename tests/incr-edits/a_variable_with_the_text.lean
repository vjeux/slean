-- spec 043 FR2: a `variable`'s syntax has the file's whole text with it, and a command below an edit that's elaborated again is given it with the new one, also where the edit moves
-- nothing (the two versions of the first proof have one length).
import Lean
open Lean Elab Command

theorem first (n : Nat) : n + 0 = n := by
  exact rfl

elab "keeps " n:ident : command => do
  let vs := (← getScope).varDecls
  liftCoreM do
    let value := mkMData (KVMap.empty.insert `here (.ofSyntax vs[0]!)) (mkNatLit 1)
    addDecl <| .defnDecl { name := n.getId, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }

variable (k : Nat)

keeps one

theorem last (n : Nat) : n + 0 = n := rfl
-- incr-edits: next version (spliced)
-- spec 043 FR2: a `variable`'s syntax has the file's whole text with it, and a command below an edit that's elaborated again is given it with the new one, also where the edit moves
-- nothing (the two versions of the first proof have one length).
import Lean
open Lean Elab Command

theorem first (n : Nat) : n + 0 = n := by
  apply rfl

elab "keeps " n:ident : command => do
  let vs := (← getScope).varDecls
  liftCoreM do
    let value := mkMData (KVMap.empty.insert `here (.ofSyntax vs[0]!)) (mkNatLit 1)
    addDecl <| .defnDecl { name := n.getId, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }

variable (k : Nat)

keeps one

theorem last (n : Nat) : n + 0 = n := rfl
