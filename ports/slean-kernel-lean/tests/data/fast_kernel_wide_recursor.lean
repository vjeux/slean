/-! A recursion on a type of 40 constructors, by `decide +kernel` (spec 014 FR44): its recursor has
42 binders before its major premise and 40 rules, more than a step of a recursion reads off the
recursor itself, and its `casesOn` binds 42 lambdas at once. A number to every constructor and
back for each one, as rattle's x86-model's `Sysno.decode` proofs do, and a wrong claim. -/

inductive E where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17 | c18 | c19
  | c20 | c21 | c22 | c23 | c24 | c25 | c26 | c27 | c28 | c29
  | c30 | c31 | c32 | c33 | c34 | c35 | c36 | c37 | c38 | c39
  deriving DecidableEq

def E.numbers : List (Nat × E) :=
  [(0, .c0), (1, .c1), (2, .c2), (3, .c3), (4, .c4), (5, .c5), (6, .c6), (7, .c7),
   (8, .c8), (9, .c9), (10, .c10), (11, .c11), (12, .c12), (13, .c13), (14, .c14), (15, .c15),
   (16, .c16), (17, .c17), (18, .c18), (19, .c19), (20, .c20), (21, .c21), (22, .c22), (23, .c23),
   (24, .c24), (25, .c25), (26, .c26), (27, .c27), (28, .c28), (29, .c29), (30, .c30), (31, .c31),
   (32, .c32), (33, .c33), (34, .c34), (35, .c35), (36, .c36), (37, .c37), (38, .c38), (39, .c39)]

def E.decode (k : Nat) : Option E := numbers.lookup k

def E.number (e : E) : Nat := ((numbers.find? (·.2 == e)).map (·.1)).getD 0

example (e : E) : E.decode e.number = some e := by
  cases e <;> decide +kernel

example : E.number .c37 = 36 := by decide +kernel
