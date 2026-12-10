import Lean
open Lean Meta

/-! Monad MetaM and Alternative MetaM, which the module holds as globals (spec 002 FR16), through
code generic in the monad, against Lean: pure/bind/map/seq/seqLeft/seqRight order of effects,
failure and orElse's backtracking. -/

def countM [Monad m] (xs : List Nat) (f : Nat → m Nat) : m Nat := xs.foldlM (fun acc x => return acc + (← f x)) 0
def seqs [Monad m] (log : String → m Unit) : m (Nat × Nat) := do
  let a ← (fun x y => x + y) <$> (log "a" *> pure 1) <*> (log "b" *> pure 2)
  let b ← (log "c" *> pure 10) <* log "d"
  return (a, b)
def alt [Monad m] [Alternative m] (x : m Nat) : m Nat := x <|> pure 42

#eval show MetaM Unit from do
  IO.println s!"{← countM [1, 2, 3] (fun x => return x * 2)}"
  IO.println s!"{← seqs (fun s => IO.println s)}"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let r ← alt (do m.mvarId!.assign (mkNatLit 7); failure)
  IO.println s!"{r} {← m.mvarId!.isAssigned}"
  let r2 ← alt (pure 3)
  IO.println s!"{r2}"
  try
    let _ : Nat ← failure
  catch ex => IO.println (← ex.toMessageData.toString)
