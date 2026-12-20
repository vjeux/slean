-- spec 027 FR33: `let` and `have` elaborated natively (typed, untyped, dependent zeta,
-- nondependent `have`, nested with `fun`, shadowing, and unused-variable warnings).
set_option linter.unusedVariables true

def letSimple (n : Nat) : Nat :=
  let a := n + 1
  a + a

def letTyped (n : Nat) : Nat :=
  let a : Nat := n + 2
  let b : Nat := a * 3
  b + 1

def letShadow (n : Nat) : Nat :=
  let x := n + 1
  let x := x + 2
  x

def letInFun : Nat → Nat :=
  fun n =>
    let k := n + 1
    k + n

def letDependent : Fin 2 :=
  let n := 1
  ⟨n, by decide⟩

theorem haveBasic (p : Prop) (hp : p) : p :=
  have h : p := hp
  h

theorem haveAnon (p : Prop) (hp : p) : p :=
  have : p := hp
  this

def letUnused (n : Nat) : Nat :=
  let unused := n + 1
  n

theorem haveUnused (p : Prop) (hp : p) : p :=
  have hUnused : p := hp
  hp

#eval (letSimple 3, letTyped 3, letShadow 3, letInFun 3, letDependent.val, letUnused 5)
