-- spec 043 FR28: a constant or an option can hold a syntax that the parser made, and that has the file's whole text with it: a command that leaves one is elaborated again below every
-- edit, also below one that moves nothing (the two versions of the first proof have one length). Up to Lean 4.35 `f.eq_def` of a function by well-founded recursion holds its recursive
-- calls' syntax by itself.
import Lean
open Lean Elab Command

theorem first (n : Nat) : n + 0 = n := by
  exact rfl

theorem second (n : Nat) : n + 0 = n := rfl

def halves (n : Nat) : Nat :=
  if h : n = 0 then 0 else halves (n / 2) + 1

elab "keeps " n:ident t:term : command => liftCoreM do
  let value := mkMData (KVMap.empty.insert `here (.ofSyntax t)) (mkNatLit 1)
  addDecl <| .defnDecl { name := n.getId, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }

keeps one (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
-- incr-edits: next version (spliced)
-- spec 043 FR28: a constant or an option can hold a syntax that the parser made, and that has the file's whole text with it: a command that leaves one is elaborated again below every
-- edit, also below one that moves nothing (the two versions of the first proof have one length). Up to Lean 4.35 `f.eq_def` of a function by well-founded recursion holds its recursive
-- calls' syntax by itself.
import Lean
open Lean Elab Command

theorem first (n : Nat) : n + 0 = n := by
  apply rfl

theorem second (n : Nat) : n + 0 = n := rfl

def halves (n : Nat) : Nat :=
  if h : n = 0 then 0 else halves (n / 2) + 1

elab "keeps " n:ident t:term : command => liftCoreM do
  let value := mkMData (KVMap.empty.insert `here (.ofSyntax t)) (mkNatLit 1)
  addDecl <| .defnDecl { name := n.getId, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }

keeps one (1 + 1)

theorem last (n : Nat) : n + 0 = n := rfl
