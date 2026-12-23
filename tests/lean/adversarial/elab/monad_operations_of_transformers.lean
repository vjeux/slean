/-
Every operation a function that is generic over its monad asks of it, in order, written down by a
`Monad` that keeps no law, for `OptionT`, `ExceptT`, `StateT`, `ReaderT` and continuation stacks (spec 002 FR36).
Compiled code has such a function made for its own monad; these are called as they are.
-/
import Lean
import Std.Data.HashMap
import Std.Data.TreeMap
open Lean Std
/-- A `Monad` that writes down every operation: no law holds. -/
structure Log (α : Type) where
  log : String
  val : α
instance : Monad Log where
  pure x := ⟨"p", x⟩
  bind x f := let y := f x.val; ⟨s!"b({x.log},{y.log})", y.val⟩
  map f x := ⟨s!"m({x.log})", f x.val⟩
  mapConst a x := ⟨s!"c({x.log})", a⟩
  seq f x := let y := x (); ⟨s!"s({f.log},{y.log})", f.val y.val⟩
  seqLeft x y := let y := y (); ⟨s!"l({x.log},{y.log})", x.val⟩
  seqRight x y := let y := y (); ⟨s!"r({x.log},{y.log})", y.val⟩
def t (s : String) (a : α) : Log α := ⟨s, a⟩
class Tick (M : Type → Type) where
  tick {α : Type} : String → α → M α
instance : Tick Log := ⟨t⟩
export Tick (tick)
instance : MonadFinally Log where
  tryFinally' x f := let y := f (some x.val); ⟨s!"f({x.log},{y.log})", (x.val, y.val)⟩
def say [ToString α] (w : String) (x : Log α) : IO Unit := IO.println s!"{w}: {x.val} {x.log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩
instance [ToString α] [ToString β] : ToString (Except α β) := ⟨fun | .ok a => s!"ok {a}" | .error e => s!"error {e}"⟩

set_option linter.unusedVariables false
def l3 := [1, 2, 3]
def a3 := #[1, 2, 3]
set_option linter.unusedVariables false
@[noinline, nospecialize] def ev (n : Nat) : Bool := n % 2 == 0
section
-- transformers over an unspecialized base
@[noinline, nospecialize] def optT {M : Type → Type} [Monad M] [Tick M] (k : Nat) : OptionT M Nat := do
  let a ← (tick "a" k : M Nat)
  let b ← ((if k == 1 then failure else pure 5) <|> (liftM (tick "alt" 7 : M Nat)) : OptionT M Nat)
  let c ← (fun x => x + 1) <$> (tick "c" b : M Nat)
  if k == 2 then failure
  let d ← tryCatch (ε := Unit) (if k == 3 then failure else pure 1) (fun _ => (tick "h" 9 : M Nat))
  let _ ← (pure 3 : OptionT M Nat) <* (tick "z" 1 : M Nat)
  let e ← (pure (· + 1) <*> (tick "y" 1 : M Nat) : OptionT M Nat)
  return a + b + c + d + e
@[noinline, nospecialize] def excT {M : Type → Type} [Monad M] [Tick M] [MonadFinally M] (k : Nat) : ExceptT String M Nat := do
  let a ← (tick "a" k : M Nat)
  let b ← ((if k == 1 then throw "one" else pure 5) <|> (liftM (tick "alt" 7 : M Nat)) : ExceptT String M Nat)
  let c ← (fun x => x + 1) <$> (tick "c" b : M Nat)
  let d ← tryCatch (if k == 3 then throw "three" else pure 1) (fun e => (tick s!"h{e}" 9 : M Nat))
  if k == 2 then throw "two"
  let e ← ExceptT.adapt (fun s => s ++ "!") (if k == 4 then throw "four" else (tick "ad" 2 : M Nat))
  let _ ← (pure 3 : ExceptT String M Nat) <* (tick "z" 1 : M Nat)
  let g ← (pure (· + 1) <*> (tick "y" 1 : M Nat) : ExceptT String M Nat)
  let o ← observing (ε := String) (if k == 5 then throw "five" else (tick "ob" 2 : M Nat) : ExceptT String M Nat)
  let f ← try (tick "t" 1 : M Nat) finally discard <| (tick "fin" 1 : M Nat)
  return a + b + c + d + e + f + g + (match o with | .ok a => a | .error _ => 100)
@[noinline, nospecialize] def stT {M : Type → Type} [Monad M] [Tick M] (k : Nat) : StateT Nat M Nat := do
  let a ← (tick "a" k : M Nat)
  modify (· + 1)
  let b ← get
  let c ← (fun x => x + 1) <$> (tick "c" b : M Nat)
  let d ← modifyGet fun s => (s * 2, s + 3)
  set (a + b)
  let _ ← (pure 3 : StateT Nat M Nat) <* (tick "z" 1 : M Nat)
  let e ← (pure (· + 1) <*> (tick "y" 1 : M Nat) : StateT Nat M Nat)
  let g ← getModify (· + 7)
  let mut s := 0
  for x in [1, 2, 3] do
    if x == k then break
    s := s + (← (tick s!"{x}" x : M Nat))
    modify (· * 2)
  return a + b + c + d + e + g + s
@[noinline, nospecialize] def rdT {M : Type → Type} [Monad M] [Tick M] (k : Nat) : ReaderT Nat M Nat := do
  let a ← (tick "a" k : M Nat)
  let b ← read
  let c ← withReader (· + 1) do return (← read) + (← (tick "c" b : M Nat))
  let _ ← (pure 3 : ReaderT Nat M Nat) <* (tick "z" 1 : M Nat)
  let e ← (pure (· + 1) <*> (tick "y" 1 : M Nat) : ReaderT Nat M Nat)
  let f ← (fun x => x + 1) <$> (tick "f" 1 : M Nat)
  return a + b + c + e + f
@[noinline, nospecialize] def cps {M : Type → Type} [Monad M] [Tick M] (k : Nat) : ExceptCpsT String M Nat := do
  let a ← (tick "a" k : M Nat)
  let d ← tryCatch (if k == 3 then throw "three" else pure 1) (fun e => (tick s!"h{e}" 9 : M Nat))
  if k == 2 then throw "two"
  return a + d
@[noinline, nospecialize] def scps {M : Type → Type} [Monad M] [Tick M] (k : Nat) : StateCpsT Nat M Nat := do
  let a ← (tick "a" k : M Nat)
  modify (· + 1)
  let b ← get
  return a + b
@[noinline, nospecialize] def stack {M : Type → Type} [Monad M] [Tick M] (k : Nat) : ReaderT Nat (StateT Nat (ExceptT String M)) Nat := do
  let r ← read
  let mut s := 0
  for x in [0:4] do
    if x == k then throw s!"at {x}"
    s := s + (← (tick s!"{x}" x : M Nat))
    set (s + r)
  tryCatch (do set 99; throw "in") (fun e => do return s + e.length + (← get))
@[noinline, nospecialize] def ctl {M : Type → Type} [Monad M] [Tick M] (k : Nat) : StateT Nat (ExceptT String M) Nat := do
  controlAt M fun run => do
    let r ← run (do set 5; if k == 1 then throw "x" else pure k)
    let _ ← (tick "after" 1 : M Nat)
    pure r
def trans : IO Unit := do
  for k in [0:7] do
    IO.println s!"k = {k}"
    say "OptionT" (optT (M := Log) k).run
    say "ExceptT" (excT (M := Log) k).run
    say "StateT" ((stT (M := Log) k).run 10)
    say "ReaderT" ((rdT (M := Log) k).run 10)
    say "ExceptCpsT" (cps (M := Log) k).run
    say "StateCpsT" ((scps (M := Log) k).run 10)
    say "stack" (((stack (M := Log) k).run 10).run 3).run
    say "control" ((ctl (M := Log) k).run 3).run
instance : ToString Unit := ⟨fun _ => "()"⟩
#eval trans
end
-- numbers, ranges, options, booleans
@[noinline, nospecialize] def nums {M : Type → Type} [Monad M] [Tick M] (n : Nat) : List (String × M Nat) := [
  ("Nat.forM", (fun _ => 0) <$> n.forM fun i _ => tick s!"{i}" ⟨⟩),
  ("Nat.forRevM", do n.forRevM fun i _ => tick s!"{i}" ⟨⟩; return 0),
  ("Nat.foldM", n.foldM (fun i _ s => tick s!"{i}" (s * 2 + i)) 1),
  ("Nat.foldRevM", n.foldRevM (fun i _ s => tick s!"{i}" (s * 2 + i)) 1),
  ("Nat.anyM", (·.toNat) <$> n.anyM fun i _ => tick s!"{i}" (i == 2)),
  ("Nat.allM", (·.toNat) <$> n.allM fun i _ => tick s!"{i}" (i != 2)),
  ("range", do let mut s := 0; for i in [1:n:2] do { s := s * 2 + (← tick s!"{i}" i) }; return s),
  ("range ... ", do let mut s := 0; for i in (1...n) do { s := s * 2 + (← tick s!"{i}" i) }; return s),
  ("range *...", do let mut s := 0; for i in (*...n) do { if i == 2 then break; s := s * 2 + (← tick s!"{i}" i) }; return s),
  ("range forM", do ForM.forM [0:n] fun i => tick s!"{i}" ⟨⟩; return 1),
  ("while", do let mut s := 0; while s < n do { s := s + (← tick s!"{s}" 1) }; return s),
  ("repeat", do let mut s := 0; repeat { s := s + (← tick s!"{s}" 1); if s ≥ n then break }; return s),
  ("Option.forM", do (if n == 2 then none else some n).forM fun i => tick s!"{i}" ⟨⟩; return 1),
  ("Option.mapM", (·.getD 7) <$> (if n == 2 then none else some n).mapM fun i => tick s!"{i}" i),
  ("Option.bindM", (·.getD 7) <$> Option.bindM (fun i => tick s!"{i}" (some i)) (if n == 2 then none else some n)),
  ("Option.getDM", (if n == 2 then none else some n).getDM (tick "d" 5)),
  ("Option.elimM", Option.elimM (tick "o" (if n == 2 then none else some n)) (tick "n" 1) (fun x => tick "s" x)),
  ("Option.sequence", (·.getD 7) <$> (if n == 2 then none else some (tick "q" n)).sequence),
  ("Option.forIn", do let mut s := 0; for x in (if n == 2 then none else some n) do { s := s + (← tick "x" x) }; return s),
  ("andM", (·.toNat) <$> andM (tick "a" (n == 1)) (tick "b" true)),
  ("orM", (·.toNat) <$> orM (tick "a" (n == 1)) (tick "b" true)),
  ("notM", (·.toNat) <$> notM (tick "a" (n == 1))),
  ("<&&>", (·.toNat) <$> (tick "a" (n == 1) <&&> tick "b" true)),
  ("<||>", (·.toNat) <$> (tick "a" (n == 1) <||> tick "b" true)),
  ("when", do { if ← tick "c" (n == 1) then { tick "w" ⟨⟩ }; return 3 }),
  ("unless", do { unless ← tick "u" (n == 1) do { tick "x" ⟨⟩ }; return 3 }),
  ("discard", do discard (tick "a" n); Functor.discard (tick "b" n); return 1),
  ("ifM", do if (← tick "a" n) = 2 then tick "2" 5 else tick "z" 0),
  ("nested", do let x := (← tick "a" n) + (← tick "b" 1); return x),
  ("join", do let x ← joinM (tick "a" (tick "b" n)); return x),
  ("kleisli", ((fun x => tick "f" (x + 1)) >=> (fun x => tick "g" (x * 2))) n),
  ("kleisli left", ((fun x => tick "f" (x + 1)) <=< (fun x => tick "g" (x * 2))) n)]
where joinM {M : Type → Type} [Monad M] (x : M (M Nat)) : M Nat := x >>= id
#eval show IO Unit from do for n in [0:5] do for (w, x) in nums (M := Log) n do say s!"{n} {w}" x
