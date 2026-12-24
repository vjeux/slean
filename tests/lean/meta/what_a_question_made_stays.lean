import Lean
/-!
spec 027 FR47. What a question has made once stays that object for it, whatever it reads later: for `both f y` the type of `f` is made
first and is the implicit argument; then the declaration of `y` is read, whose type is an equal term, another object.
-/
open Lean Meta
set_option Elab.async false
unsafe def sameImpl (a b : Expr) : Bool := ptrEq a b
@[implemented_by sameImpl] opaque same (a b : Expr) : Bool
axiom N : Type
def level : Nat → Level | 0 => .zero | n + 1 => .succ (level n)
@[noinline] def aSort (n i : Nat) : Expr := if i > 99 then .bvar 0 else .sort (level n)
def both {α : Sort u} (_ _ : α) : Nat := 0
run_meta do
  let n := mkConst ``N
  for (times, u) in [(0, 10), (1, 20), (2, 30)] do
    let f (i : Nat) := Expr.lam `x n (aSort u i) .default
    for i in [0:times] do discard <| inferType (f i)
    let ty := Expr.forallE `x n (aSort (u + 1) 3) .default
    withLocalDeclD `y ty fun y => do
      let g := f 7
      let r ← mkAppM ``both #[g, y]
      let α := r.appFn!.appFn!.appArg!
      IO.println s!"{times} times made before: the argument is y's type {same α ty}, the type of `f` {same α (← inferType g)}"
      let g := f 8
      let r ← mkAppM ``both #[y, g]
      let α := r.appFn!.appFn!.appArg!
      IO.println s!"  the other way round: y's type {same α ty}, the type of `f` {same α (← inferType g)}"
