/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): `do` notation. What a `do` block stands for,
and what it does when run: mutable variables through branches, loops, `try` and nested blocks, early
`return`, `break` and `continue` at every depth, `for` over several and unusual ranges, `unless`,
`repeat`, `while`, pattern `let`s with alternatives, `←` lifted out of terms, the monads it is lifted
into, results that are thrown away, and the errors for what may not stand where it does.
-/

/-! Mutation. -/

def swapLoop (n : Nat) : Nat × Nat := Id.run do
  let mut (a, b) := (0, 1)
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return (a, b)
def shadowInBranch (c : Bool) : Nat := Id.run do
  let mut x := 1
  if c then
    let mut y := 10
    y := y + 1
    x := y
  else
    x := x + 5
  x := x * 2
  return x
def shadowOther (n : Nat) : Nat := Id.run do
  let mut x := n
  let x' := x
  x := x + 1
  let y := x * 10
  return y + x'
def nestedAction (n : Nat) : Nat := Id.run do
  let mut x := n
  let y ← do
    x := x + 1
    pure (x * 2)
  return x * 100 + y
def mutFields : List Nat := Id.run do
  let mut p := (1, 2, 3)
  p := { p with fst := 5 }
  p := (p.1, 7, p.2.2)
  let mut arr := #[1, 2, 3]
  arr := arr.set! 1 9
  arr := arr.push p.1
  let mut st : Nat × Array Nat := (0, arr)
  st := { st with snd := st.2.push 4 }
  return st.2.toList
def typedMut : Int := Id.run do
  let mut x : Int := 0
  x := 5
  x := x - 7
  return x
#eval (swapLoop 10, shadowInBranch true, shadowInBranch false, shadowOther 3, nestedAction 1, mutFields, typedMut)
#print shadowInBranch
#print nestedAction

/-! Loops and jumps. -/

def breaks (n : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [0:n] do
    if i == 2 then continue
    for j in [i:n] do
      if j > i + 2 then break
      if (i + j) % 2 == 0 then continue
      out := (i * 10 + j) :: out
    if i == 5 then break
  return out
def returnsFromInside (xs : List (List Nat)) (t : Nat) : Option (Nat × Nat) := Id.run do
  let mut i := 0
  for row in xs do
    let mut j := 0
    for x in row do
      if x == t then return some (i, j)
      j := j + 1
    i := i + 1
  return none
def ranges : List (List Nat) := Id.run do
  let mut a := []
  for i in [0:10:3] do a := i :: a
  let mut b := []
  for i in [5:2] do b := i :: b
  for i in [3:4] do b := i :: b
  let mut c := []
  for i in [:3] do c := i :: c
  let mut d := []
  for h : i in [1:4] do d := (i + (if i < 4 then 0 else 100)) :: d
  return [a, b, c, d]
def zipped (xs : List Nat) (ys : Array Nat) : List Nat := Id.run do
  let mut out := []
  for x in xs, y in ys, i in [0:2] do out := (x * 100 + y * 10 + i) :: out
  return out
def withMembership (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for h : x in xs do
    have : x ∈ xs := h
    s := s + x
  return s
def whiles (n : Nat) : Nat × Nat := Id.run do
  let mut n := n
  let mut steps := 0
  while n != 1 do
    n := if n % 2 == 0 then n / 2 else 3 * n + 1
    steps := steps + 1
    if steps > 200 then break
  let mut k := 0
  repeat
    k := k + 2
    unless k < 7 do break
  return (steps, k)
def whileLet (xs : List Nat) : Nat := Id.run do
  let mut xs := xs
  let mut s := 0
  while let x :: rest := xs do
    s := s * 10 + x
    xs := rest
  return s
def deadCode (n : Nat) : Nat := Id.run do
  for i in [0:n] do
    if i > 3 then
      return i
      break
    else
      continue
  return 99
#eval (breaks 7, returnsFromInside [[1, 2], [3, 4, 5]] 5, returnsFromInside [[1]] 5, ranges, zipped [1, 2, 3] #[4, 5, 6], withMembership [1, 2, 3])
#eval (whiles 27, whileLet [1, 2, 3], deadCode 2, deadCode 10)

/-! Exceptions and state. -/

abbrev M := StateT Nat (ExceptT String Id)
def go (x : M α) (s : Nat) : Except String (α × Nat) := (x.run s).run
def tryIt (fail : Bool) : M Nat := do
  let mut x := 1
  try
    x := 2
    set 10
    if fail then throw "no"
    modify (· + 1)
  catch e =>
    x := x + e.length
  return x
def tryReturn (n : Nat) : M Nat := do
  try
    if n == 0 then return 100
    if n == 1 then throw "one"
    modify (· + n)
  catch
    | "one" => return 200
    | e => throw (e ++ "!")
  finally
    modify (· * 2)
  return 300
def tryInLoop (xs : List Nat) : M (List Nat) := do
  let mut out := []
  for x in xs do
    try
      if x == 0 then continue
      if x == 9 then break
      if x % 2 == 0 then throw s!"{x}"
      out := x :: out
    catch e => out := e.length * 1000 :: out
  return out
def lifts : StateT Nat (ExceptT String Id) Nat := do
  let x := (← get) + (← (do set 5; get)) * 10
  if (← get) == 5 && x > 0 then modify (· + 1)
  let f := fun y => y + x
  return f (← get)
#eval (go (tryIt true) 0, go (tryIt false) 0)
#eval [go (tryReturn 0) 1, go (tryReturn 1) 1, go (tryReturn 5) 1]
#eval go (tryInLoop [1, 0, 2, 3, 4, 9, 5]) 0
#eval lifts.run 3
#print lifts

/-! Patterns, alternatives and results. -/

def letElse (x : Option (Nat × Nat)) : Nat := Id.run do
  let some (a, b) := x | return 0
  let (c, d) := (b, a)
  let 5 := c | return c * 10 + d
  return 1
def letElseBind (x : Option Nat) : Except String Nat := do
  let some y ← pure x | throw "none"
  let some z := some y | throw "never"
  return y + z
def matchInDo (x : Nat) : Id String := do
  let mut s := ""
  match x with
  | 0 => s := "zero"
  | 1 => return "one"
  | n + 2 =>
    s := toString n
    if let some k := [10, 20][n]? then s := s ++ s!" {k}"
  s ++ "!"
def ifChain (a b : Option Nat) : Id Nat := do
  if let some x := a then return x
  else if let some y := b then
    if y > 5 then return y
  if h : 0 < 1 then return 1 else return 2
def unusedResult : IO Unit := do
  pure 5
def discards : IO Unit := do
  let _ ← pure 5
  discard <| pure 6
  _ ← pure 7
def lastIsLet : IO Unit := do
  let x := 5
def emptyBranch (b : Bool) : IO Unit := do
  if b then
    IO.println "yes"
def ifNoElse (b : Bool) : IO Nat := do
  if b then
    pure 5
def havesAndLets (n : Nat) : Id Nat := do
  have h : n = n := rfl
  let rec go : Nat → Nat | 0 => n | k + 1 => go k
  let f (x : Nat) := x + n
  let ⟨a, b⟩ := (f 1, go 2)
  return a + b
#eval (letElse none, letElse (some (1, 2)), letElse (some (1, 5)), letElseBind (some 3), letElseBind none)
#eval ([0, 1, 2, 3, 5].map fun x => (matchInDo x).run, (ifChain none (some 3)).run, (ifChain none (some 8)).run, (havesAndLets 4).run)

/-! What may not stand where it does. -/

def shadowsMut (c : Bool) : Nat := Id.run do
  let mut x := 1
  if c then
    let mut x := 10
    x := x + 1
  return x
def shadowsMutByLet (n : Nat) : Nat := Id.run do
  let mut x := n
  let x := x * 10
  return x
def shadowsMutByFor : Nat := Id.run do
  let mut x := 0
  for x in [0:3] do pure ()
  return x
def shadowsMutByFun : Nat := Id.run do
  let mut x := 0
  x := (fun x => x + 1) x
  return match x with | 0 => 1 | x => x
def noMut : Nat := Id.run do
  let x := 1
  x := 2
  return x
def mutInLambda : Nat := Id.run do
  let mut x := 1
  let f := fun (_ : Unit) => do x := 2; pure ()
  return x
def breakOutside : IO Unit := do break
def continueInTry : IO Unit := do
  for _ in [0:3] do
    try continue catch _ => break
def returnType : IO Nat := do return "s"
def wrongMonad : IO Nat := do
  let x ← some 5
  return x
def liftUnderLambda : IO (Nat → Nat) := do return fun x => x + (← pure 1)
def notIterable : IO Unit := do for x in 5 do IO.println s!"{x}"
def mutType : Nat := Id.run do
  let mut x := 1
  x := "s"
  return x
def reassignOuter (x : Nat) : Nat := Id.run do
  x := 5
  return x
def undefinedMut : Nat := Id.run do
  y := 5
  return 1
#eval show IO Unit from do
  let mut r ← IO.mkRef 0
  for i in [0:5] do r.modify (· + i)
  println! "{← r.get}"
#eval (do let x ← [1, 2, 3].head?; let y ← [4].head?; guard (x < y); return x + y : Option Nat)
#eval (do guard false; return 1 : Option Nat)
#check (do let x ← get; set (x + 1) : StateM Nat Unit)
#check do let x ← some 1; return x + 1
#check fun (m : Type → Type) [Monad m] (x : m Nat) => do let y ← x; return y + 1
