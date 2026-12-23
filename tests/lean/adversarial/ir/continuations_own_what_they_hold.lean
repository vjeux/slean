-- min-lean: 4.36.0 (before, a function given more arguments than it takes is kept while it runs, and what it holds copied)
import Std.Data.HashMap
import Std.Data.TreeMap
/-!
A function passed to `bind`, `map`, `seq` or a handler is called once and then given up, so what it holds is its
own: an array it changes is changed in place. Where the callee keeps the function while it runs, the array has two
owners, each step of a loop copies it, and a loop of n steps takes n² time. `dbgTraceIfShared` says which it is.
-/
/-- An array nobody else holds. -/
@[noinline] def fresh (n : Nat) : Array Nat := (Array.range n).push n
@[noinline] def add (v : Nat) (xs : Array Nat) : Array Nat := (dbgTraceIfShared "  copied" xs).push v
section
variable {m : Type → Type} [Monad m]
@[noinline, nospecialize] def viaBind (n : Nat) (xs : Array Nat) : m (Array Nat) := pure n >>= fun v => pure (add v xs)
@[noinline, nospecialize] def viaMap (n : Nat) (xs : Array Nat) : m (Array Nat) := (add · xs) <$> pure n
@[noinline, nospecialize] def viaMapConst (n : Nat) (xs : Array Nat) : m (Array Nat) := (add n ·) <$> Functor.mapConst xs (pure n)
@[noinline, nospecialize] def viaSeq (n : Nat) (xs : Array Nat) : m (Array Nat) := pure (add · xs) <*> pure n
@[noinline, nospecialize] def viaSeqArg (n : Nat) (xs : Array Nat) : m (Array Nat) := pure (add n) <*> pure xs
@[noinline, nospecialize] def viaSeqLazy (n : Nat) (xs : Array Nat) : m (Array Nat) := Seq.seq (pure (add n)) fun _ => pure (add n xs)
@[noinline, nospecialize] def viaSeqRight (n : Nat) (xs : Array Nat) : m (Array Nat) := SeqRight.seqRight (pure n) fun _ => pure (add n xs)
@[noinline, nospecialize] def viaSeqLeft (n : Nat) (xs : Array Nat) : m (Array Nat) := pure (add n xs) <* pure n
@[noinline, nospecialize] def viaFor (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let mut ys := xs
  for i in [0:n] do ys := add i ys
  return ys
@[noinline, nospecialize] def viaForList (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let mut ys := xs
  for i in List.range n do ys := add i ys
  return ys
@[noinline, nospecialize] def viaForArray (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let mut ys := xs
  for i in Array.range n do ys := add i ys
  return ys
@[noinline, nospecialize] def viaWhile (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let mut ys := xs
  let mut i := n
  while i > 0 do ys := add i ys; i := i - 1
  return ys
@[noinline, nospecialize] def viaListFold (n : Nat) (xs : Array Nat) : m (Array Nat) := (List.range n).foldlM (fun xs i => pure (add i xs)) xs
@[noinline, nospecialize] def viaListFoldr (n : Nat) (xs : Array Nat) : m (Array Nat) := (List.range n).foldrM (fun i xs => pure (add i xs)) xs
@[noinline, nospecialize] def viaArrayFold (n : Nat) (xs : Array Nat) : m (Array Nat) := (Array.range n).foldlM (fun xs i => pure (add i xs)) xs
@[noinline, nospecialize] def viaArrayFoldr (n : Nat) (xs : Array Nat) : m (Array Nat) := (Array.range n).foldrM (fun i xs => pure (add i xs)) xs
@[noinline, nospecialize] def viaNatFold (n : Nat) (xs : Array Nat) : m (Array Nat) := Nat.foldM n (fun i _ xs => pure (add i xs)) xs
@[noinline, nospecialize] def viaHashFold (n : Nat) (xs : Array Nat) : m (Array Nat) :=
  (Std.HashMap.ofList [(n, n), (n + 1, n)]).foldM (fun xs k _ => pure (add k xs)) xs
@[noinline, nospecialize] def viaTreeFold (n : Nat) (xs : Array Nat) : m (Array Nat) :=
  (Std.TreeMap.ofList [(n, n), (n + 1, n)]).foldlM (fun xs k _ => pure (add k xs)) xs
@[noinline, nospecialize] def viaModify (n : Nat) (xs : Array Nat) : m (Array Nat) := (·.2) <$> (modify (add n) : StateT (Array Nat) m Unit).run xs
@[noinline, nospecialize] def viaModifyGet (n : Nat) (xs : Array Nat) : m (Array Nat) :=
  (·.2) <$> (modifyGet (fun s => ((), add n s)) : StateT (Array Nat) m Unit).run xs
@[noinline, nospecialize] def viaStateLoop (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let act : StateT (Array Nat) m Unit := do for i in [0:n] do modify (add i)
  return (← act.run xs).2
@[noinline, nospecialize] def viaReader (n : Nat) (xs : Array Nat) : m (Array Nat) :=
  ((do return add (← read) xs) : ReaderT Nat m (Array Nat)).run n
@[noinline, nospecialize] def viaExcept (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let act : ExceptT Nat m (Array Nat) := tryCatch (throw n) fun e => pure (add e xs)
  match ← act.run with | .ok ys => return ys | .error _ => return #[]
@[noinline, nospecialize] def viaOption (n : Nat) (xs : Array Nat) : m (Array Nat) := do
  let act : OptionT m (Array Nat) := failure <|> pure (add n xs)
  return (← act.run).getD #[]
end
abbrev Step := {m : Type → Type} → [Monad m] → Nat → Array Nat → m (Array Nat)
def steps : List (String × Step) := [("bind", viaBind), ("map", viaMap), ("mapConst", viaMapConst), ("seq", viaSeq), ("seq's argument", viaSeqArg),
  ("seq, delayed", viaSeqLazy), ("seqRight", viaSeqRight), ("seqLeft", viaSeqLeft), ("for, range", viaFor), ("for, list", viaForList), ("for, array", viaForArray),
  ("while", viaWhile), ("List.foldlM", viaListFold), ("List.foldrM", viaListFoldr), ("Array.foldlM", viaArrayFold), ("Array.foldrM", viaArrayFoldr), ("Nat.foldM", viaNatFold),
  ("HashMap.foldM", viaHashFold), ("TreeMap.foldlM", viaTreeFold), ("StateT modify", viaModify), ("StateT modifyGet", viaModifyGet), ("StateT loop", viaStateLoop),
  ("ReaderT", viaReader), ("ExceptT handler", viaExcept), ("OptionT orElse", viaOption)]
@[noinline] def say (monad step : String) (act : Unit → Array Nat) : IO Unit := do
  IO.eprintln s!"{monad}, {step}"
  IO.println s!"{monad}, {step}: {act ()}"
def main : IO Unit := do
  -- (a number the compiler does not know)
  let n := (← IO.monoMsNow) % 1 + 3
  for (step, f) in steps do
    say "Id" step fun _ => (f (m := Id) n (fresh n)).run
    say "Option" step fun _ => (f (m := Option) n (fresh n)).getD #[]
    say "Except" step fun _ => match f (m := Except String) n (fresh n) with | .ok a => a | _ => #[]
    say "StateM" step fun _ => ((f (m := StateM Nat) n (fresh n)).run 0).1
    say "ReaderM" step fun _ => (f (m := ReaderM Nat) n (fresh n)).run 0
    say "EStateM" step fun _ => match (f (m := EStateM String Nat) n (fresh n)).run 0 with | .ok a _ => a | _ => #[]
    say "ExceptT" step fun _ => match (f (m := ExceptT String Id) n (fresh n)).run.run with | .ok a => a | _ => #[]
    say "OptionT" step fun _ => (f (m := OptionT Id) n (fresh n)).run.run.getD #[]
    say "StateRefT" step fun _ => match unsafe unsafeIO ((f (m := StateRefT Nat IO) n (fresh n)).run 0) with | .ok (a, _) => a | _ => #[]
    say "ExceptT over StateM" step fun _ => match ((f (m := ExceptT String (StateM Nat)) n (fresh n)).run.run 0).1 with | .ok a => a | _ => #[]
    IO.eprintln s!"IO, {step}"
    let xs ← f (m := IO) n (fresh n)
    IO.println s!"IO, {step}: {xs}"
#eval main
