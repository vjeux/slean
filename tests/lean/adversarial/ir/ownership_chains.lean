/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23, FR68): who owns a value, far from where it is
used. An optimizer decides that a value is held once, or where its fields lie, by following it
through calls, loops and constructors; an analysis that stops early, or that treats a returned
argument as new, updates a value still in use or reads the wrong bytes. Here a value goes through
twelve functions that only pass it on (each with ten other branches, so none is inlined), through
loops that take a structure, read some fields and return the structure itself beside a new pair,
through loop state whose type depends on a flag, and through structures nested in many pairs; the
caller still holds the value, updates what came back, and prints both.
-/

inductive P where
  | empty
  | mk (a b : Nat)
  deriving Repr
@[noinline] def mkP (n : Nat) : P := .mk n (n + 10)

/-! A chain of twelve functions that return their argument, for a constructor, an array, a string
and a structure of scalars. -/

mutual
def a01 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 1 else
  if k == 200 then .mk (k + 2) 1 else
  if k == 300 then .mk (k + 3) 1 else
  if k == 400 then .mk (k + 4) 1 else
  if k == 500 then .mk (k + 5) 1 else
  if k == 600 then .mk (k + 6) 1 else
  if k == 700 then .mk (k + 7) 1 else
  if k == 800 then .mk (k + 8) 1 else
  if k == 900 then .mk (k + 9) 1 else
  if k == 1000 then .mk (k + 10) 1 else
  a02 k p
def a02 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 2 else
  if k == 200 then .mk (k + 2) 2 else
  if k == 300 then .mk (k + 3) 2 else
  if k == 400 then .mk (k + 4) 2 else
  if k == 500 then .mk (k + 5) 2 else
  if k == 600 then .mk (k + 6) 2 else
  if k == 700 then .mk (k + 7) 2 else
  if k == 800 then .mk (k + 8) 2 else
  if k == 900 then .mk (k + 9) 2 else
  if k == 1000 then .mk (k + 10) 2 else
  a03 k p
def a03 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 3 else
  if k == 200 then .mk (k + 2) 3 else
  if k == 300 then .mk (k + 3) 3 else
  if k == 400 then .mk (k + 4) 3 else
  if k == 500 then .mk (k + 5) 3 else
  if k == 600 then .mk (k + 6) 3 else
  if k == 700 then .mk (k + 7) 3 else
  if k == 800 then .mk (k + 8) 3 else
  if k == 900 then .mk (k + 9) 3 else
  if k == 1000 then .mk (k + 10) 3 else
  a04 k p
def a04 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 4 else
  if k == 200 then .mk (k + 2) 4 else
  if k == 300 then .mk (k + 3) 4 else
  if k == 400 then .mk (k + 4) 4 else
  if k == 500 then .mk (k + 5) 4 else
  if k == 600 then .mk (k + 6) 4 else
  if k == 700 then .mk (k + 7) 4 else
  if k == 800 then .mk (k + 8) 4 else
  if k == 900 then .mk (k + 9) 4 else
  if k == 1000 then .mk (k + 10) 4 else
  a05 k p
def a05 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 5 else
  if k == 200 then .mk (k + 2) 5 else
  if k == 300 then .mk (k + 3) 5 else
  if k == 400 then .mk (k + 4) 5 else
  if k == 500 then .mk (k + 5) 5 else
  if k == 600 then .mk (k + 6) 5 else
  if k == 700 then .mk (k + 7) 5 else
  if k == 800 then .mk (k + 8) 5 else
  if k == 900 then .mk (k + 9) 5 else
  if k == 1000 then .mk (k + 10) 5 else
  a06 k p
def a06 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 6 else
  if k == 200 then .mk (k + 2) 6 else
  if k == 300 then .mk (k + 3) 6 else
  if k == 400 then .mk (k + 4) 6 else
  if k == 500 then .mk (k + 5) 6 else
  if k == 600 then .mk (k + 6) 6 else
  if k == 700 then .mk (k + 7) 6 else
  if k == 800 then .mk (k + 8) 6 else
  if k == 900 then .mk (k + 9) 6 else
  if k == 1000 then .mk (k + 10) 6 else
  a07 k p
def a07 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 7 else
  if k == 200 then .mk (k + 2) 7 else
  if k == 300 then .mk (k + 3) 7 else
  if k == 400 then .mk (k + 4) 7 else
  if k == 500 then .mk (k + 5) 7 else
  if k == 600 then .mk (k + 6) 7 else
  if k == 700 then .mk (k + 7) 7 else
  if k == 800 then .mk (k + 8) 7 else
  if k == 900 then .mk (k + 9) 7 else
  if k == 1000 then .mk (k + 10) 7 else
  a08 k p
def a08 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 8 else
  if k == 200 then .mk (k + 2) 8 else
  if k == 300 then .mk (k + 3) 8 else
  if k == 400 then .mk (k + 4) 8 else
  if k == 500 then .mk (k + 5) 8 else
  if k == 600 then .mk (k + 6) 8 else
  if k == 700 then .mk (k + 7) 8 else
  if k == 800 then .mk (k + 8) 8 else
  if k == 900 then .mk (k + 9) 8 else
  if k == 1000 then .mk (k + 10) 8 else
  a09 k p
def a09 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 9 else
  if k == 200 then .mk (k + 2) 9 else
  if k == 300 then .mk (k + 3) 9 else
  if k == 400 then .mk (k + 4) 9 else
  if k == 500 then .mk (k + 5) 9 else
  if k == 600 then .mk (k + 6) 9 else
  if k == 700 then .mk (k + 7) 9 else
  if k == 800 then .mk (k + 8) 9 else
  if k == 900 then .mk (k + 9) 9 else
  if k == 1000 then .mk (k + 10) 9 else
  a10 k p
def a10 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 10 else
  if k == 200 then .mk (k + 2) 10 else
  if k == 300 then .mk (k + 3) 10 else
  if k == 400 then .mk (k + 4) 10 else
  if k == 500 then .mk (k + 5) 10 else
  if k == 600 then .mk (k + 6) 10 else
  if k == 700 then .mk (k + 7) 10 else
  if k == 800 then .mk (k + 8) 10 else
  if k == 900 then .mk (k + 9) 10 else
  if k == 1000 then .mk (k + 10) 10 else
  a11 k p
def a11 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 11 else
  if k == 200 then .mk (k + 2) 11 else
  if k == 300 then .mk (k + 3) 11 else
  if k == 400 then .mk (k + 4) 11 else
  if k == 500 then .mk (k + 5) 11 else
  if k == 600 then .mk (k + 6) 11 else
  if k == 700 then .mk (k + 7) 11 else
  if k == 800 then .mk (k + 8) 11 else
  if k == 900 then .mk (k + 9) 11 else
  if k == 1000 then .mk (k + 10) 11 else
  a12 k p
def a12 (k : Nat) (p : P) : P :=
  if k == 100 then .mk (k + 1) 12 else
  if k == 200 then .mk (k + 2) 12 else
  if k == 300 then .mk (k + 3) 12 else
  if k == 400 then .mk (k + 4) 12 else
  if k == 500 then .mk (k + 5) 12 else
  if k == 600 then .mk (k + 6) 12 else
  if k == 700 then .mk (k + 7) 12 else
  if k == 800 then .mk (k + 8) 12 else
  if k == 900 then .mk (k + 9) 12 else
  if k == 1000 then .mk (k + 10) 12 else
  p
end
mutual
def b01 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 1] else
  if k == 200 then #[k + 2, 1] else
  if k == 300 then #[k + 3, 1] else
  if k == 400 then #[k + 4, 1] else
  if k == 500 then #[k + 5, 1] else
  if k == 600 then #[k + 6, 1] else
  if k == 700 then #[k + 7, 1] else
  if k == 800 then #[k + 8, 1] else
  if k == 900 then #[k + 9, 1] else
  if k == 1000 then #[k + 10, 1] else
  b02 k xs
def b02 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 2] else
  if k == 200 then #[k + 2, 2] else
  if k == 300 then #[k + 3, 2] else
  if k == 400 then #[k + 4, 2] else
  if k == 500 then #[k + 5, 2] else
  if k == 600 then #[k + 6, 2] else
  if k == 700 then #[k + 7, 2] else
  if k == 800 then #[k + 8, 2] else
  if k == 900 then #[k + 9, 2] else
  if k == 1000 then #[k + 10, 2] else
  b03 k xs
def b03 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 3] else
  if k == 200 then #[k + 2, 3] else
  if k == 300 then #[k + 3, 3] else
  if k == 400 then #[k + 4, 3] else
  if k == 500 then #[k + 5, 3] else
  if k == 600 then #[k + 6, 3] else
  if k == 700 then #[k + 7, 3] else
  if k == 800 then #[k + 8, 3] else
  if k == 900 then #[k + 9, 3] else
  if k == 1000 then #[k + 10, 3] else
  b04 k xs
def b04 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 4] else
  if k == 200 then #[k + 2, 4] else
  if k == 300 then #[k + 3, 4] else
  if k == 400 then #[k + 4, 4] else
  if k == 500 then #[k + 5, 4] else
  if k == 600 then #[k + 6, 4] else
  if k == 700 then #[k + 7, 4] else
  if k == 800 then #[k + 8, 4] else
  if k == 900 then #[k + 9, 4] else
  if k == 1000 then #[k + 10, 4] else
  b05 k xs
def b05 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 5] else
  if k == 200 then #[k + 2, 5] else
  if k == 300 then #[k + 3, 5] else
  if k == 400 then #[k + 4, 5] else
  if k == 500 then #[k + 5, 5] else
  if k == 600 then #[k + 6, 5] else
  if k == 700 then #[k + 7, 5] else
  if k == 800 then #[k + 8, 5] else
  if k == 900 then #[k + 9, 5] else
  if k == 1000 then #[k + 10, 5] else
  b06 k xs
def b06 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 6] else
  if k == 200 then #[k + 2, 6] else
  if k == 300 then #[k + 3, 6] else
  if k == 400 then #[k + 4, 6] else
  if k == 500 then #[k + 5, 6] else
  if k == 600 then #[k + 6, 6] else
  if k == 700 then #[k + 7, 6] else
  if k == 800 then #[k + 8, 6] else
  if k == 900 then #[k + 9, 6] else
  if k == 1000 then #[k + 10, 6] else
  b07 k xs
def b07 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 7] else
  if k == 200 then #[k + 2, 7] else
  if k == 300 then #[k + 3, 7] else
  if k == 400 then #[k + 4, 7] else
  if k == 500 then #[k + 5, 7] else
  if k == 600 then #[k + 6, 7] else
  if k == 700 then #[k + 7, 7] else
  if k == 800 then #[k + 8, 7] else
  if k == 900 then #[k + 9, 7] else
  if k == 1000 then #[k + 10, 7] else
  b08 k xs
def b08 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 8] else
  if k == 200 then #[k + 2, 8] else
  if k == 300 then #[k + 3, 8] else
  if k == 400 then #[k + 4, 8] else
  if k == 500 then #[k + 5, 8] else
  if k == 600 then #[k + 6, 8] else
  if k == 700 then #[k + 7, 8] else
  if k == 800 then #[k + 8, 8] else
  if k == 900 then #[k + 9, 8] else
  if k == 1000 then #[k + 10, 8] else
  b09 k xs
def b09 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 9] else
  if k == 200 then #[k + 2, 9] else
  if k == 300 then #[k + 3, 9] else
  if k == 400 then #[k + 4, 9] else
  if k == 500 then #[k + 5, 9] else
  if k == 600 then #[k + 6, 9] else
  if k == 700 then #[k + 7, 9] else
  if k == 800 then #[k + 8, 9] else
  if k == 900 then #[k + 9, 9] else
  if k == 1000 then #[k + 10, 9] else
  b10 k xs
def b10 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 10] else
  if k == 200 then #[k + 2, 10] else
  if k == 300 then #[k + 3, 10] else
  if k == 400 then #[k + 4, 10] else
  if k == 500 then #[k + 5, 10] else
  if k == 600 then #[k + 6, 10] else
  if k == 700 then #[k + 7, 10] else
  if k == 800 then #[k + 8, 10] else
  if k == 900 then #[k + 9, 10] else
  if k == 1000 then #[k + 10, 10] else
  b11 k xs
def b11 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 11] else
  if k == 200 then #[k + 2, 11] else
  if k == 300 then #[k + 3, 11] else
  if k == 400 then #[k + 4, 11] else
  if k == 500 then #[k + 5, 11] else
  if k == 600 then #[k + 6, 11] else
  if k == 700 then #[k + 7, 11] else
  if k == 800 then #[k + 8, 11] else
  if k == 900 then #[k + 9, 11] else
  if k == 1000 then #[k + 10, 11] else
  b12 k xs
def b12 (k : Nat) (xs : Array Nat) : Array Nat :=
  if k == 100 then #[k + 1, 12] else
  if k == 200 then #[k + 2, 12] else
  if k == 300 then #[k + 3, 12] else
  if k == 400 then #[k + 4, 12] else
  if k == 500 then #[k + 5, 12] else
  if k == 600 then #[k + 6, 12] else
  if k == 700 then #[k + 7, 12] else
  if k == 800 then #[k + 8, 12] else
  if k == 900 then #[k + 9, 12] else
  if k == 1000 then #[k + 10, 12] else
  xs
end

structure Q where
  n : UInt32
  xs : Array Nat
  s : String
  x : Float
  deriving Repr, Inhabited
mutual
def c01 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c02 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c02 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c03 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c03 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c04 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c04 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c05 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c05 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c06 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c06 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c07 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c07 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c08 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c08 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c09 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c09 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  let (r, m) := c10 k q
  if m > 1000 then (q, m) else (r, m + 1)
def c10 (k : Nat) (q : Q) : Q × Nat :=
  if k == 100 then ({ q with n := 1 }, k) else
  if k == 200 then ({ q with n := 2 }, k) else
  if k == 300 then ({ q with n := 3 }, k) else
  if k == 400 then ({ q with n := 4 }, k) else
  if k == 500 then ({ q with n := 5 }, k) else
  if k == 600 then ({ q with n := 6 }, k) else
  if k == 700 then ({ q with n := 7 }, k) else
  if k == 800 then ({ q with n := 8 }, k) else
  if k == 900 then ({ q with n := 9 }, k) else
  if k == 1000 then ({ q with n := 10 }, k) else
  (q, k + 1)
end

@[noinline] def runA (n : Nat) : P × P :=
  let p := mkP n
  let q := match a01 0 p with | .empty => P.empty | .mk _ b => P.mk 999 b
  (p, q)
@[noinline] def runB (n : Nat) : Array Nat × Array Nat × Array Nat :=
  let xs := (Array.range 5).map (· + n)
  let ys := (b01 n xs).setIfInBounds 0 999
  let zs := (b01 300 xs).push 1
  (xs, ys, zs)
@[noinline] def runC (n : Nat) : Q × Q × Nat :=
  let q : Q := { n := n.toUInt32, xs := #[n], s := toString n, x := n.toFloat }
  let (r, m) := c01 0 q
  (q, { r with xs := r.xs.push 7, s := r.s ++ "!", n := r.n + 1 }, m)

/-! Loops that take a structure and return it, beside a pair built from some of its fields. -/

@[noinline] def scan (q : Q) (k : Nat) (acc : Nat × UInt32) : Q × Nat × UInt32 :=
  match k with
  | 0 => (q, acc)
  | k + 1 => scan q k (acc.1 + q.xs.getD k 0, acc.2 * 3 + q.n)
@[noinline] def scanStop (q : Q) (k : Nat) (best : Option (Nat × Q)) : Q × Option (Nat × Q) :=
  match k with
  | 0 => (q, best)
  | k + 1 =>
    if q.xs.getD k 0 > 50 then (q, some (k, q))
    else if k % 3 == 0 then scanStop { q with n := q.n + 1 } k (some (k, q))
    else scanStop q k best
@[noinline] def usesScan (n : Nat) : List (List Nat) := Id.run do
  let q : Q := { n := 3, xs := (Array.range n).map (· * 9), s := "q", x := 0.5 }
  let (r, a, b) := scan q n (0, 1)
  let r' := { r with xs := r.xs.push 1000, n := r.n + b }
  let (t, best) := scanStop q (n + 2) none
  let t' := { t with xs := t.xs.setIfInBounds 0 77 }
  let u := match best with | some (k, u) => { u with xs := u.xs.push k } | none => default
  return [q.xs.toList, r.xs.toList, r'.xs.toList, t.xs.toList, t'.xs.toList, u.xs.toList, [a, b.toNat, q.n.toNat, r'.n.toNat, t.n.toNat, u.n.toNat]]

/-! Loop state whose type depends on a flag. -/

abbrev AccOf : Bool → Type | true => Array Nat | false => Nat × Float
@[noinline] def stepAcc (c : Bool) (s : AccOf c) (i : Nat) : AccOf c :=
  match c, s with | true, xs => xs.push i | false, (n, f) => (n + i, f * 0.5 + i.toFloat)
@[noinline] def runAcc (c : Bool) (n : Nat) (s : AccOf c) : AccOf c × List Nat := Id.run do
  let mut s := s
  let mut log := []
  for i in [0:n] do
    let old := s
    s := stepAcc c s i
    log := (match c, old with | true, xs => xs.size | false, (m, _) => m) :: log
  return (s, log)
@[noinline] def tailAcc (c : Bool) (n : Nat) (s : AccOf c) : AccOf c := match n with | 0 => s | n + 1 => if n % 5 == 4 then tailAcc c n s else tailAcc c n (stepAcc c s n)
@[noinline] def showAcc (c : Bool) (s : AccOf c) : String := match c, s with | true, xs => toString xs | false, p => toString p

def main (args : List String) : IO Unit := do
  let z := args.length
  IO.println s!"{repr (runA (42 + z))} {repr (runA (7 + z))}"
  IO.println s!"{runB (3 + z)} {repr (runC (5 + z))}"
  for n in [0, 1, 5, 9] do IO.println s!"{usesScan (n + z)}"
  for c in [true, false] do
    let s : AccOf c := match c with | true => #[100 + z] | false => (z, 1.5)
    let (t, log) := runAcc c (6 + z) s
    IO.println s!"{showAcc c s} {showAcc c t} {log} {showAcc c (tailAcc c (12 + z) t)} {showAcc c t}"

#eval main []
