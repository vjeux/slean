-- spec 027 FR35: native dotted identifier notation `.ctor` / `.ctor args` / `@.ctor` / `.ctor.{u}`.

def dotOptSome (n : Nat) : Option Nat := .some (n + 1)
def dotOptNone : Option Nat := .none
def dotList : List Nat := .cons 1 (.cons 2 .nil)
def dotExceptOk : Except String Nat := .ok 42
def dotExceptErr : Except String Nat := .error "boom"
def dotProd : Prod Nat Bool := .mk 7 .true
def dotExplicit : Option Nat := @.some Nat 9
def dotArrow : Nat → Option Nat := .some
def dotUniv : Option Nat := .some.{0} 3

abbrev MyOpt (α : Type) := Option α
def dotAlias : MyOpt Nat := .some 5

theorem dotRfl (n : Nat) : n + 0 = n := .refl n

#eval (dotOptSome 4, dotOptNone, dotList, dotExceptOk, dotExceptErr, dotProd, dotExplicit, dotArrow 2, dotUniv, dotAlias)
