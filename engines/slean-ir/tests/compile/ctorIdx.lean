/-!
Test various edge cases of efficient computation of `ctorIdx`.

Lean v4.36.0's test without its checks of the compiler's trace, which stock Lean v4.34.1 prints otherwise:
what slean-ir runs here is the compiled program.
-/

inductive Test where
  | a
  | b (n : Nat)
  | c
  | d (n m : Nat)
  | e

def test1 : Nat := Test.a.ctorIdx

def test2 : Nat := (Test.b 11).ctorIdx

def test3 (v : Test) : Nat := v.ctorIdx

inductive Enum where
  | one
  | two
  | three

def test4 : Nat := Enum.one.ctorIdx

def test5 : Nat := Enum.three.ctorIdx

def test6 (v : Enum) : Nat := v.ctorIdx

structure Trivial where
  enum : Enum
  h : True

def test7 (t : Trivial) : Nat := t.ctorIdx

def test8 (n : Nat) : Nat := n.ctorIdx

def test9 : Nat := Nat.zero |>.ctorIdx


def test10 : Nat := Nat.succ .zero |>.ctorIdx

def main : IO Unit := do
  let values : Array Test := #[
    .a,
    .b 37,
    .c,
    .d 42 11,
    .e
  ]

  check Test.ctorIdx values

  let enumValues : Array Enum := #[
    .one,
    .two,
    .three
  ]

  check Enum.ctorIdx enumValues

  let natValues : Array Nat := #[
    0,
    37
  ]

  check Nat.ctorIdx natValues

  let intValues : Array Int := #[
    0,
    -1
  ]

  check Int.ctorIdx intValues
where
  @[noinline, nospecialize]
  check {α : Type} (toCtorIdx : α → Nat) (values : Array α) : IO Unit :=
    for h : idx in 0...values.size do
      if idx != toCtorIdx values[idx] then
        throw <| .userError s!"Value at {idx} is wrong"
