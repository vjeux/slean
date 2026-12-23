/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23): effects. References, exceptions, state and reader
stacks, `finally`, early exits out of `try`, laziness and tasks: the order effects happen in, what a
handler sees of the state changed before the exception, which effects a failed action keeps, how
often a thunk runs, what tasks read from shared references. Output is the program's own, so an
effect dropped, repeated or reordered shows.
-/

/-! Exceptions and state: which changes survive depends on the order of the transformers. -/

abbrev StateInside := ExceptT String (StateM (Nat × List Nat))
abbrev StateOutside := StateT (Nat × List Nat) (Except String)

@[noinline] def tick (k : Nat) : StateInside Unit := do
  modify fun (n, l) => (n + k, n :: l)
  if k == 5 then throw s!"five at {(← get).1}"
@[noinline] def runInside (ks : List Nat) : Except String Nat × (Nat × List Nat) :=
  let act : StateInside Nat := do
    let mut caught := 0
    for k in ks do
      try tick k
      catch e =>
        caught := caught + 1
        modify fun (n, l) => (n + e.length, l)
        if caught > 1 then throw (e ++ "!")
      finally modify fun (n, l) => (n + 1, l)
    return caught
  act.run.run (0, [])
@[noinline] def runOutside (ks : List Nat) : Except String (Nat × (Nat × List Nat)) :=
  let act : StateOutside Nat := do
    for k in ks do
      try
        modify fun (n, l) => (n + k, n :: l)
        if k == 5 then throw "five"
      catch _ => modify fun (n, l) => (n * 2, l)
      if (← get).1 > 60 then throw s!"over {(← get).1}"
    return ks.length
  act.run (1, [])

/-! `ReaderT`, `OptionT` and `StateT` over `IO`, with `return`, `break` and `continue` inside `try`. -/

def walk (n : Nat) : ReaderT Nat (StateT (List String) IO) Nat := do
  let limit ← read
  for i in [0:n] do
    try
      if i % 4 == 1 then continue
      if i == limit then break
      if i == limit + 3 then return 1000
      if i % 4 == 3 then throw (IO.userError s!"bad {i}")
      modify (s!"{i}" :: ·)
      IO.println s!"step {i}"
    catch e => modify (toString e :: ·)
    finally IO.println s!"after {i}"
  let r ← withReader (· * 2) read
  return r
def pickEven (xs : Array Nat) (i : Nat) : OptionT (StateM Nat) Nat := do
  let some x := xs[i]? | failure
  modify (· + x)
  guard (x % 2 == 0)
  if x == 4 then modify (· * 10)
  return x + (← get)
@[noinline] def tryAll (xs : Array Nat) : List (Option Nat × Nat) :=
  (List.range 5).map fun i => ((pickEven xs i <|> pickEven xs (i + 1)).run).run 1

/-! References: `take` and `swap`, `modifyGet`, aliasing, and references of references. -/

def refs : IO Unit := do
  let r ← IO.mkRef (some #[1, 2, 3])
  let alias := r
  alias.modify (·.map (·.push 4))
  let xs ← r.swap none
  IO.println s!"{xs} {← alias.get}"
  r.set xs
  let n ← r.modifyGet fun o => (o.map Array.size, o.map (·.pop))
  let rr ← IO.mkRef r
  (← rr.get).modify (·.map (·.reverse))
  IO.println s!"{n} {← r.get} {← r.ptrEq alias} {← rr.modifyGet fun x => (0, x)}"
  let big ← IO.mkRef (2^64 : Nat)
  for i in [0:3] do big.modify (· * 2^i + i)
  let small ← IO.mkRef (0 : UInt8)
  for _ in [0:300] do small.modify (· + 1)
  IO.println s!"{← big.get} {← small.get}"

/-! Pure state: `ST` references that never leave. -/

def pureSum (xs : List Nat) : Nat := runST fun σ => do
  let r : ST.Ref σ Nat ← ST.mkRef 0
  for x in xs do r.modify (· + x * x)
  let s : ST.Ref σ Nat ← ST.mkRef (← r.get)
  s.modify (· + 1)
  return (← r.get) * 1000 + (← s.get)

/-! Laziness: a thunk runs once, and only if asked. -/

def lazy (n : Nat) : IO Unit := do
  let count ← IO.mkRef 0
  let t : Thunk Nat := Thunk.mk fun _ => dbgTrace "thunk runs" fun _ => n
  let u := t.map (· + 1)
  count.modify (· + 1)
  IO.println s!"before {← count.get}"
  IO.println s!"{t.get} {t.get} {u.get} {u.get}"

/-! Tasks: results in order, state shared by atomic updates, chained and collected. -/

def tasks : IO Unit := do
  let ts := (List.range 20).map fun i => Task.spawn fun _ => (List.range (i * 100)).foldl (· + ·) i
  IO.println s!"{ts.map Task.get}"
  let r ← IO.mkRef 0
  let ws ← (List.range 8).mapM fun i => IO.asTask (do for _ in [0:500] do r.modify (· + i))
  for w in ws do IO.ofExcept (← IO.wait w)
  IO.println s!"{← r.get}"
  let chain := ts.foldl (fun (acc : Task Nat) t => acc.bind fun a => t.map (a + ·)) (Task.pure 7)
  let failing ← IO.asTask (prio := .dedicated) (throw (IO.userError "in a task") : IO Nat)
  let collected ← IO.mapTasks (fun xs => return xs.length) ts
  IO.println s!"{chain.get} {match failing.get with | .ok n => toString n | .error e => toString e} {(collected.get).toOption}"
  let p ← IO.Promise.new (α := List Nat)
  let waiter := p.result?.map fun o => (o.map (·.map (· + 1))).getD []
  p.resolve [1, 2, 3]
  IO.println s!"{waiter.get}"

/-! Order of evaluation: arguments, `do` lines and `let`s with traces. -/

@[noinline] def say (s : String) (x : α) : α := dbgTrace s fun _ => x
@[noinline] def three (a b c : Nat) : Nat := a * 100 + b * 10 + c
def order (n : Nat) : IO Unit := do
  IO.println s!"{three (say "a" n) (say "b" (n + 1)) (say "c" (n + 2))}"
  let x := say "x" (n * 5)
  IO.println "between"
  IO.println s!"{x + x}"
  let act := fun (s : String) => do IO.print s; return s.length
  IO.println s!"{(← act "p") + (← act "qq") * (← act "rrr")}"
  if (← act "s") == 1 && (← act "t") == 2 || (← act "u") == 1 then IO.println "yes" else IO.println "no"

def main : IO Unit := do
  IO.println s!"{repr (runInside [1, 2, 3])} {repr (runInside [1, 5, 2])} {repr (runInside [5, 1, 5, 7])} {repr (runInside [])}"
  IO.println s!"{repr (runOutside [1, 5, 3])} {repr (runOutside [5, 5, 30, 40])}"
  for (n, l) in [(0, 3), (6, 10), (9, 2), (12, 7)] do
    let (r, log) ← (walk n l).run []
    IO.println s!"{r} {log}"
  IO.println s!"{tryAll #[2, 3, 4, 6]}"
  refs
  IO.println s!"{pureSum []} {pureSum [1, 2, 3]}"
  lazy 42
  tasks
  order 1
  try throw (IO.userError "last") finally IO.println "finally"

#eval try main catch e => IO.println s!"main threw {e}"
