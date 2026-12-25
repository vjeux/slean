import Lean
/-!
spec 023 FR93: what the old `do` elaborator (`backward.do.legacy`) makes of every element, and of loops first of all. It turns `repeat` into
`for _ in Loop.mk do …`, and `while` and `repeat … until` into `repeat`. The parts of a `for` have changed with Lean's versions, and slean's port for
v4.33.1 made one of a later version's: the loop's body was looked for where the word `do` stands, so each `while` and `repeat` ran without its
body, for ever or not at all, and nothing said so. (Until Dec 25, 2026.) Lean's own tests have no loop of this kind with the option on.
-/
set_option backward.do.legacy true
set_option linter.unusedVariables false

section Values

def whileLoop (n : Nat) : Nat := Id.run do
  let mut i := 0
  while i < n do
    i := i + 1
  return i

def repeatBreak (n : Nat) : Nat := Id.run do
  let mut i := 0
  repeat
    i := i + 1
    if i ≥ n then break
  return i

def repeatUntil (n : Nat) : Nat := Id.run do
  let mut i := 0
  repeat
    i := i + 2
  until i ≥ n
  return i

def whileProof (n : Nat) (a : Array Nat) : Nat := Id.run do
  let mut i := 0
  let mut s := 0
  while h : i < a.size do
    s := s + a[i]
    i := i + 1
    if s > n then return s * 100
  return s

def whileLet (n : Nat) : Nat := Id.run do
  let mut o := some n
  let mut s := 0
  while let some k := o do
    s := s + k
    o := if k = 0 then none else some (k - 1)
  return s

def whileLetArrow (n : Nat) : StateM Nat Nat := do
  let mut s := 0
  let next : StateM Nat (Option Nat) := modifyGet fun k => (if k = 0 then none else some k, k - 1)
  set n
  while let some k ← next do
    if k = 3 then continue
    s := s * 10 + k
  return s

def loopInALoop (n : Nat) : Nat × Nat := Id.run do
  let mut i := 0
  let mut s := 0
  while i < n do
    i := i + 1
    let mut j := i
    repeat
      if j = 0 then break
      j := j - 1
      if j % 2 = 1 then continue
      s := s + j
    for k in [:i] do
      if k = 3 then return (s, 1000 + k)
      s := s + 1
  return (s, i)

def forOverTwo (xs ys : List Nat) : List (Nat × Nat) := Id.run do
  let mut r := []
  for x in xs, y in ys do
    if x = 2 then continue
    r := (x, y) :: r
  return r

def forOverThree (xs : List Nat) (ys : Array Nat) : Nat := Id.run do
  let mut r := 0
  for x in xs, y in ys, z in [1:10:3] do
    r := r + x * y + z
  return r

def forProof (xs : List Nat) : Nat := Id.run do
  let mut r := 0
  for h : x in xs do
    r := r + x + (if x ∈ xs then 1 else 0)
  return r

def forPattern (xs : List (Nat × Nat)) : Nat := Id.run do
  let mut (r, s) := (0, 1)
  for (x, y) in xs do
    (r, s) := (r + x * s, s + y)
    unless r < 20 do break
  return r * 100 + s

example : whileLoop 5 = 5 := by native_decide
example : repeatBreak 7 = 7 := by native_decide
example : repeatUntil 3 = 4 := by native_decide
example : whileProof 9 #[1, 2, 3] = 6 ∧ whileProof 2 #[1, 2, 3] = 300 := by native_decide
example : whileLet 4 = 10 := by native_decide
example : loopInALoop 2 = (3, 2) ∧ loopInALoop 6 = (13, 1003) := by native_decide
example : forOverTwo [1, 2, 3, 4] [5, 6, 7] = [(3, 7), (1, 5)] := rfl
example : forProof [1, 2, 3] = 9 := rfl
example : forPattern [(1, 2), (3, 4), (5, 6), (7, 8)] = 4513 := by decide
#eval (whileLoop 5, repeatBreak 7, repeatUntil 3, whileProof 9 #[1, 2, 3], whileProof 2 #[1, 2, 3], whileLet 4, loopInALoop 2, loopInALoop 6)
#eval (whileLetArrow 5).run 0
#eval (forOverTwo [1, 2, 3, 4] [5, 6, 7], forOverThree [1, 2, 3, 4, 5] #[7, 8, 9, 10], forProof [1, 2, 3], forPattern [(1, 2), (3, 4), (5, 6), (7, 8)])

end Values

section Terms

set_option pp.all true
#print whileLoop
#print repeatBreak
#print repeatUntil
#print whileProof
#print whileLet
#print whileLetArrow
#print loopInALoop
#print forOverTwo
#print forOverThree
#print forProof
#print forPattern

end Terms

section Refused

def one : Nat := Id.run do
  let mut i := 0
  repeat
    i := 1
    break
  return i

/- The loop changes `i`: no proof that it doesn't. -/
theorem one_is_zero : one = 0 := rfl
theorem one_is_zero' : one = 0 := by simp [one]
theorem whileLoop_is_zero : whileLoop 5 = 0 := by unfold whileLoop; rfl
example : one = 0 := by native_decide

/- An error in each part of each loop. -/
def e1 : IO Unit := do while bad do pure ()
def e2 : IO Unit := do while true do bad
def e3 : IO Unit := do repeat bad
def e4 : IO Unit := do
  repeat
    pure bad
  until true
def e5 : IO Unit := do
  repeat pure ()
  until bad
def e6 : IO Unit := do while h : bad do pure ()
def e7 : IO Unit := do while let some x := bad do pure x
def e8 : IO Unit := do while let some x ← bad do pure x
def e9 : IO Unit := do while let some x := some () do bad x
def e10 : IO Unit := do for x in bad do pure ()
def e11 : IO Unit := do for x in [1], y in bad do pure ()
def e12 : IO Unit := do for x in [1], y in [2] do bad x y
def e13 : IO Unit := do for h : x in [1], h' : y in [2] do pure ()
def e14 : IO Unit := do
  while true do
    break
    pure ()
def e15 : IO Unit := do
  break
def e16 : IO Unit := do
  let i := 0
  while i < 3 do i := i + 1
def e17 (i : Nat) : IO Nat := do
  while i < 3 do
    let i := "a"
    return i
  return i

end Refused

section Others

def every (n : Nat) (o : Option Nat) (e : Lean.Expr) : ExceptT String (StateM (List Nat)) Nat := do
  let say (k : Nat) : ExceptT String (StateM (List Nat)) Nat := do modify (k :: ·); return k + 1
  let a := n
  let mut b ← say a
  have c : Nat := b + 1
  let rec go : Nat → Nat
    | 0 => c
    | k + 1 => go k + 1
  let mut (d, f) := (go 2, a)
  (d, f) := (f, d)
  (d, _) ← pure (d + 1, ())
  b := b + (← say d) + (← say (← say f))
  let some g := o | return b
  let (h, _) ← pure (g, b)
  if h = 0 then
    b := b + 1
  else if let some k := o then
    b := b + k
  else if hb : b = 1 then
    throw "one"
  else
    discard <| say 9
  unless b < 100 do
    return b
  match b, o with
  | 0, _ => b := 1
  | k + 1, some 7 | k, some 8 => b := k
  | _, _ => pure ()
  match_expr (meta := false) e with
  | Nat.succ m => if m.isLit then b := b + 1000
  | Nat => b := b + 2000
  | _ => b := b + 3000
  try
    if b > 2500 then throw "large"
    b := b + 1
  catch
    | "small" => b := 0
    | e => b := b + e.length
  try
    discard <| say b
  catch _ => pure ()
  finally discard <| say 77
  do
    let b' := b
    if b' = 5 then return 5
  let r ← do
    let mut r := 0
    for i in [:3] do
      if i = 2 then break
      r := r + i + b
    pure r
  let s ← if r > 3 then say r else pure 4
  assert! s < 100000
  debug_assert! s < 100000
  for i in [1, 2, 3] do
    try
      if i = 2 then continue
      if i = 3 then return s + i
      discard <| say i
    catch _ => break
  return s

def show' (n : Nat) (o : Option Nat) (e : Lean.Expr) : IO Unit := do
  let (r, l) := Id.run ((every n o e).run.run [])
  match r with
  | .ok a => println! "{a} {l}"
  | .error e => println! "error {e} {l}"

#eval do
  let nat := Lean.mkConst ``Nat
  for n in [0, 1, 4, 200], o in [none, some 0, some 7, some 8] do
    for e in [nat, Lean.mkApp (.const ``Nat.succ []) (Lean.mkRawNatLit 3), .bvar 0] do
      show' n o e
set_option pp.all true in
#print every

end Others

section Macros

syntax "forever " doSeq : doElem
syntax "times " term:max " do " doSeq : doElem
macro_rules
  | `(doElem| forever $s) => `(doElem| repeat $s)
  | `(doElem| times $n do $s) => `(doElem| while (← get) < $n do
      modify (· + 1)
      do $s)

def byMacros (n : Nat) : StateM Nat (List Nat) := do
  let mut l := []
  times n do
    if (← get) = 2 then continue
    l := (← get) :: l
  forever
    l := 0 :: l
    if l.length > 6 then break
  return l
#eval (byMacros 4).run 0

/- The loops as Lean's macros give them, before any elaborator. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let c := mkIdent `c
  let s := mkIdent `s
  let loops := #[
    ← `(doElem| while $c do $s:term),
    ← `(doElem| while h : $c do $s:term),
    ← `(doElem| while let some x := $c do $s:term),
    ← `(doElem| while let some x ← $c do $s:term),
    ← `(doElem| repeat $s:term
          until $c),
    ← `(doElem| repeat $s:term),
    ← `(doElem| for x in $c, y in $c do $s:term),
    ← `(doElem| for h : x in $c do $s:term)]
  for l in loops do
    logInfo m!"{l.raw.getKind}: {l.raw.getNumArgs}"
    if let some t ← liftMacroM (Macro.expandMacro? l) then
      logInfo m!"{t}"

end Macros
