/-!
spec 036 FR3: Lean v4.37.0's `%[…]` list literal (`listTreeLit`), elaborated by
`Lean.Elab.Term.elabListLitAux`: the elements elaborated at the element type (unified with the
expected type when there is one, coercions inserted) and consed as a tree of `let`s, a run of 8
elements or more split in half with its second half bound first, so a long literal stays shallow.
A `[…]` literal of 32 elements or more expands to it. (v4.36's `%[a, b | tail]` was a macro.)
-/

def big : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- info: 40 -/
#guard_msgs in #eval big.length

/--
info: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
 32, 33, 34, 35, 36, 37, 38, 39]
-/
#guard_msgs in #eval big

example : big = List.range 40 := by decide

/-- info: [1, 2, 3] -/
#guard_msgs in #eval (%[1, 2, 3] : List Nat)

/-- info: [] -/
#guard_msgs in #eval (%[] : List Nat)

/-- info: [1, 2, 3] : List Nat -/
#guard_msgs in #check %[1, 2, 3]

example : %[1, 2, 3] = [1, 2, 3] := rfl

/--
info: let x := [5, 6, 7, 8, 9];
0 :: 1 :: 2 :: 3 :: 4 :: x : List Nat
-/
#guard_msgs in #check (%[0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat)

/--
info: let x := [4, 5, 6, 7];
0 :: 1 :: 2 :: 3 :: x : List Nat
-/
#guard_msgs in #check (%[0, 1, 2, 3, 4, 5, 6, 7] : List Nat)

/-- info: [0, 1, 2, 3, 4, 5, 6] : List Nat -/
#guard_msgs in #check (%[0, 1, 2, 3, 4, 5, 6] : List Nat)

/-- info: [↑1, 2] : List Int -/
#guard_msgs in #check (%[(1 : Nat), 2] : List Int)

/--
error: Type mismatch
  "a"
has type
  String
but is expected to have type
  Nat
---
info: [sorry] : List Nat
-/
#guard_msgs in #check (%["a"] : List Nat)
