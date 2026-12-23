-- min-lean: 4.36.0 (before, a function given more arguments than it takes is kept while it runs, and what it holds copied)
import Lean
open Lean Meta Elab
/-!
As `ir/continuations_own_what_they_hold.lean`, in the monads of elaborators and tactics, and with the
functions of `Lean.Meta` that take a continuation (spec 002 FR34): an array handed to `bind`, `map` or a
continuation alone is changed in place. `dbgTraceIfShared` says "copied" where something else holds it.
-/
/-- An array nobody else holds. -/
@[noinline] def fresh (n : Nat) : Array Nat := (Array.range n).push n
@[noinline] def add (v : Nat) (xs : Array Nat) : Array Nat := (dbgTraceIfShared "  copied" xs).push v
section
variable {m : Type → Type} [Monad m]
@[noinline, nospecialize] def viaBind (n : Nat) (xs : Array Nat) : m (Array Nat) := pure n >>= fun v => pure (add v xs)
@[noinline, nospecialize] def viaMap (n : Nat) (xs : Array Nat) : m (Array Nat) := (add · xs) <$> pure n
@[noinline, nospecialize] def viaSeq (n : Nat) (xs : Array Nat) : m (Array Nat) := pure (add · xs) <*> pure n
@[noinline, nospecialize] def viaSeqRight (n : Nat) (xs : Array Nat) : m (Array Nat) := pure n *> pure (add n xs)
@[noinline, nospecialize] def viaSeqLeft (n : Nat) (xs : Array Nat) : m (Array Nat) := pure (add n xs) <* pure n
@[noinline, nospecialize] def viaFor (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let mut ys := xs
  for i in [0:n] do ys := add i ys
  return ys
@[noinline, nospecialize] def viaState (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let act : StateT (Array Nat) m Unit := do for i in [0:n] do modify (add i)
  return (← act.run xs).2
@[noinline, nospecialize] def viaExcept (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let act : ExceptT Nat m (Array Nat) := tryCatch (throw n) fun e => pure (add e xs)
  match ← act.run with | .ok ys => return ys | .error _ => return #[]
end
abbrev Step := {m : Type → Type} → [Monad m] → Nat → Array Nat → m (Array Nat)
def steps : List (String × Step) := [("bind", viaBind), ("map", viaMap), ("seq", viaSeq), ("seqRight", viaSeqRight), ("seqLeft", viaSeqLeft),
  ("for", viaFor), ("StateT", viaState), ("ExceptT", viaExcept)]
def say (monad step : String) (xs : Array Nat) : IO Unit := IO.println s!"{monad}, {step}: {xs}"
def monads (n : Nat) : Tactic.TacticM Unit := do
  for (step, f) in steps do
    IO.eprintln step
    say "CoreM" step (← (f (m := CoreM) n (fresh n)))
    say "MetaM" step (← (f (m := MetaM) n (fresh n)))
    say "TermElabM" step (← (f (m := TermElabM) n (fresh n)))
    say "TacticM" step (← (f (m := Tactic.TacticM) n (fresh n)))
    say "CommandElabM" step (← liftCommandElabM (f (m := Command.CommandElabM) n (fresh n)))
/-- What a tactic does with a state of its own. -/
abbrev M := StateT (Array Nat) MetaM
/-- Runs `act` on a state nobody else holds. -/
def run (step : String) (n : Nat) (act : M Unit) : MetaM Unit := do
  IO.eprintln step
  let ((), xs) ← act.run (fresh n)
  say "StateT over MetaM" step xs
def nat : Expr := mkConst ``Nat
def continuations (n : Nat) : MetaM Unit := do
  let e ← mkFreshExprMVar nat
  let pi := mkForall `x .default nat (mkForall `y .default nat nat)
  let fn := mkLambda `x .default nat (mkLambda `y .default nat (mkBVar 0))
  run "withLocalDeclD" n do for i in [0:n] do withLocalDeclD `x nat fun _ => modify (add i)
  run "withLetDecl" n do for i in [0:n] do withLetDecl `x nat (mkNatLit 1) fun _ => modify (add i)
  run "forallTelescope" n do for i in [0:n] do forallTelescope pi fun xs _ => modify (add (i + xs.size))
  run "forallTelescopeReducing" n do for i in [0:n] do forallTelescopeReducing pi fun xs _ => modify (add (i + xs.size))
  run "lambdaTelescope" n do for i in [0:n] do lambdaTelescope fn fun xs _ => modify (add (i + xs.size))
  run "withMVarContext" n do for i in [0:n] do e.mvarId!.withContext do modify (add i)
  run "withNewMCtxDepth" n do for i in [0:n] do withNewMCtxDepth do modify (add i)
  run "withTransparency" n do for i in [0:n] do withReducible do modify (add i)
  run "withRef" n do for i in [0:n] do withRef (mkAtom "x") do modify (add i)
  run "withTraceNode" n do for i in [0:n] do withTraceNode `x (fun _ => return m!"x") do modify (add i)
  run "tryCatch" n do for i in [0:n] do try throwError "x" catch _ => modify (add i)
  run "tryFinally" n do for i in [0:n] do try modify (add i) finally pure ()
  run "liftMetaM" n do for i in [0:n] do let k ← liftMetaM (pure i); modify (add k)
  run "transform" n do discard <| Meta.transform (m := M) fn (pre := fun e => do modify (add 1); return .continue e)
  run "forEachExpr" n do discard <| Meta.forEachExpr (m := M) fn fun _ => modify (add 1)
  run "forEach" n do fn.forEach (m := M) fun _ => modify (add 1)
run_cmd Command.liftTermElabM do
  -- (a number the compiler does not know)
  let n := (← IO.monoMsNow) % 1 + 3
  let goal ← mkFreshExprMVar (mkConst ``True)
  discard <| Tactic.run goal.mvarId! (monads n)
  continuations n
