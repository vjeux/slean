import Lean
/-!
spec 027 FR43: a definition of this file marked an auxiliary recursor, and one made by `noConfusion`, after it was asked about.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat
def twice (n : Nat) : Nat := n + n
def thrice (n : Nat) : Nat := n + n + n

def ask (w : String) (c : Name) (k : Nat) : MetaM Unit := tell w do
  let e := mkApp (mkConst c) (mkNatLit k)
  return s!"{isAuxRecursor (← getEnv) c} {isNoConfusion (← getEnv) c} {(← whnfCore e).getAppFn} {(← whnfR e).getAppFn} {(← withTransparency .none <| whnfCore e).getAppFn}"

run_meta do
  ask "before" ``twice 1
  modifyEnv (markAuxRecursor · ``twice)
  ask "after" ``twice 1
  ask "after, another term" ``twice 2
  ask "before" ``thrice 1
  modifyEnv (markNoConfusion · ``thrice default)
  ask "after" ``thrice 1
  ask "after, another term" ``thrice 2

run_meta do
  let s ← saveState
  addDecl <| .defnDecl { name := `later, levelParams := [], type := ← mkArrow nat nat, value := mkLambda `n .default nat (mkNatLit 1), hints := .abbrev, safety := .safe }
  ask "a new one, before" `later 1
  modifyEnv (markAuxRecursor · `later)
  ask "a new one, after" `later 1
  s.restore
  addDecl <| .defnDecl { name := `later, levelParams := [], type := ← mkArrow nat nat, value := mkLambda `n .default nat (mkNatLit 1), hints := .abbrev, safety := .safe }
  ask "a new one, not marked" `later 1
