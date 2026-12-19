/-! spec 027 FR20: the native engine reads the declarations of a question's free variables
(their metavariables and universe metavariables) through closures it keeps from one question to
the next while each declaration is the same object. In a `do` block every `let` makes a new local
context whose earlier declarations are the same objects, so the closures stand; a hypothesis whose
type changes (`change … at`, `replace`) is a new declaration, read again. -/

def chain (n : Nat) : IO (List String) := do
  let x0 ← pure (n + 1)
  let x1 := [x0, x0 * 2].map (· + 1) |>.foldl (· + ·) 0
  let x2 : Nat := if x1 % 2 == 0 then x1 / 2 else 3 * x1 + 1
  let x3 ← pure (Array.range (x2 % 7) |>.foldl (· + ·) x2)
  let x4 := (Option.some x3).map (· * 3) |>.getD 0
  let x5 ← pure (x4 + 5)
  let x6 := [x5, x5 * 2].map (· + 6) |>.foldl (· + ·) 0
  let x7 : Nat := if x6 % 2 == 0 then x6 / 2 else 3 * x6 + 1
  let x8 ← pure (Array.range (x7 % 7) |>.foldl (· + ·) x7)
  let x9 := (Option.some x8).map (· * 3) |>.getD 0
  let x10 ← pure (x9 + 10)
  let x11 := [x10, x10 * 2].map (· + 11) |>.foldl (· + ·) 0
  let x12 : Nat := if x11 % 2 == 0 then x11 / 2 else 3 * x11 + 1
  let x13 ← pure (Array.range (x12 % 7) |>.foldl (· + ·) x12)
  let x14 := (Option.some x13).map (· * 3) |>.getD 0
  let x15 ← pure (x14 + 15)
  let x16 := [x15, x15 * 2].map (· + 16) |>.foldl (· + ·) 0
  let x17 : Nat := if x16 % 2 == 0 then x16 / 2 else 3 * x16 + 1
  let x18 ← pure (Array.range (x17 % 7) |>.foldl (· + ·) x17)
  let x19 := (Option.some x18).map (· * 3) |>.getD 0
  let x20 ← pure (x19 + 20)
  let x21 := [x20, x20 * 2].map (· + 21) |>.foldl (· + ·) 0
  let x22 : Nat := if x21 % 2 == 0 then x21 / 2 else 3 * x21 + 1
  let x23 ← pure (Array.range (x22 % 7) |>.foldl (· + ·) x22)
  let x24 := (Option.some x23).map (· * 3) |>.getD 0
  let x25 ← pure (x24 + 25)
  let x26 := [x25, x25 * 2].map (· + 26) |>.foldl (· + ·) 0
  let x27 : Nat := if x26 % 2 == 0 then x26 / 2 else 3 * x26 + 1
  let x28 ← pure (Array.range (x27 % 7) |>.foldl (· + ·) x27)
  let x29 := (Option.some x28).map (· * 3) |>.getD 0
  let x30 ← pure (x29 + 30)
  let x31 := [x30, x30 * 2].map (· + 31) |>.foldl (· + ·) 0
  let x32 : Nat := if x31 % 2 == 0 then x31 / 2 else 3 * x31 + 1
  let x33 ← pure (Array.range (x32 % 7) |>.foldl (· + ·) x32)
  let x34 := (Option.some x33).map (· * 3) |>.getD 0
  let x35 ← pure (x34 + 35)
  let x36 := [x35, x35 * 2].map (· + 36) |>.foldl (· + ·) 0
  let x37 : Nat := if x36 % 2 == 0 then x36 / 2 else 3 * x36 + 1
  let x38 ← pure (Array.range (x37 % 7) |>.foldl (· + ·) x37)
  let x39 := (Option.some x38).map (· * 3) |>.getD 0
  let x40 ← pure (x39 + 40)
  return [toString x10, toString x20, toString x30, toString x40, s!"{x40 % 1000}"]

#eval chain 3

example (n : Nat) (h : n + 0 = 2) (h' : n = 2 → True) : True := by
  change n = 2 at h
  replace h : 2 = n := h.symm
  exact h' h.symm

example (α : Type u) [Inhabited α] (xs : List α) (h : xs ≠ []) : xs.head? ≠ none := by
  have k : xs.length ≠ 0 := by simpa using h
  change xs.length ≠ 0 at k
  cases xs with
  | nil => exact absurd rfl h
  | cons a as => simp
