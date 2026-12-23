import Lean
open Lean
set_option linter.unusedVariables false

/-! spec 014 FR29: which names the bound variables of an answer have. Lean's kernel takes two terms that
differ in them alone for one: the first it reduces decides the names of both, also where the second is
only met while a comparison or a recursor's major premise is reduced. Each function below computes by
`Acc.rec`, stuck on `p`, with a motive whose variable names the function. -/

def R : Unit → Unit → Prop := fun _ _ => False
def f1 (p : Acc R ()) : Nat := Acc.rec (motive := fun by1 _ => Nat) (fun _ _ _ => 0) p
abbrev f2 (p : Acc R ()) : Nat := Acc.rec (motive := fun by2 _ => Nat) (fun _ _ _ => 0) p
def f3 (p : Acc R ()) : Nat := Acc.rec (motive := fun by3 _ => Nat) (fun _ _ _ => 0) p
def next (p : Acc R ()) : Nat := Nat.succ (f1 p)
def wrap (n : Nat) : Nat := n
abbrev wrap' (n : Nat) : Nat := n
def pick (b : Bool) (x y : Nat) : Nat := match b with
  | true => x
  | false => y
def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false
axiom same : ∀ a b : Nat, a = b
structure Two where
  a : Nat
  b : Nat

run_meta do
  let env ← getEnv
  let (nat, unit) := (mkConst ``Nat, mkConst ``Unit)
  let p := mkFVar ⟨`p⟩
  let lctx := ({} : LocalContext).mkLocalDecl ⟨`p⟩ `p (mkApp3 (mkConst ``Acc [1]) unit (mkConst ``R) (mkConst ``Unit.unit))
  let c (n : Name) (xs : Array Expr) := mkAppN (mkConst n) xs
  let names (e : Expr) := [1, 2, 3].filter fun k => (e.find? fun
    | .lam n .. => n == .mkSimple s!"by{k}"
    | _ => false).isSome
  let ask (l : String) (e : Expr) : CoreM Unit := do
    let show' (r : Except Kernel.Exception Expr) := match r with
      | .ok r => toString (names r)
      | .error _ => "refused"
    IO.println s!"{l}: whnf {show' (Kernel.whnf env lctx e)}, check {show' (Kernel.check env lctx e)}"
  let (f1, f2, f3, next) := (c ``f1 #[p], c ``f2 #[p], c ``f3 #[p], c ``next #[p])
  ask "f1" f1
  ask "f2" f2
  ask "wrap f2" (c ``wrap #[f2])
  -- `next p` is reduced for `isZero`, `f1 p` with it
  let zero := c ``isZero #[next]
  ask "f2 after f1" (c ``pick #[zero, mkRawNatLit 1, f2])
  ask "wrap f2 after f1" (c ``pick #[zero, mkRawNatLit 1, c ``wrap #[f2]])
  ask "f1 or f2 after f1" (c ``pick #[zero, f1, f2])
  ask "f2 for a variable" (mkApp (mkLambda `x .default nat (c ``pick #[zero, mkRawNatLit 1, .bvar 0])) f2)
  -- `Eq.rec` on a proof of `l = r`, whose sides are compared before the minor premise `v` is reduced
  let cast (l r v : Expr) :=
    let motive := mkLambda `z .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat l (.bvar 0)) nat)
    mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, l, motive, v, r, c ``same #[l, r]]
  for (l, a, b, v) in [("f2 = f2, f1", f2, f2, f1), ("f2 = wrap f2, f1", f2, c ``wrap #[f2], f1),
      ("wrap f2 = f2, f1", c ``wrap #[f2], f2, f1), ("f2 = wrap' f2, f1", f2, c ``wrap' #[f2], f1),
      ("f3 = wrap f3, f1", f3, c ``wrap #[f3], f1), ("f3 = f2, f1", f3, f2, f1), ("f2 = f3, f1", f2, f3, f1),
      ("f1 = f2, f3", f1, f2, f3), ("f3 = succ f3, f1", f3, c ``Nat.succ #[f3], f1)] do
    ask s!"cast by {l}" (cast a b v)
  -- a structure's fields
  let two (a b : Expr) := mkApp2 (mkConst ``Two.mk) a b
  ask "a field" (.proj ``Two 1 (two f1 f2))
  ask "a field after the other" (c ``pick #[c ``isZero #[mkApp (mkConst ``Nat.succ) (.proj ``Two 0 (two f1 f2))], mkRawNatLit 1, .proj ``Two 1 (two f1 f2)])
