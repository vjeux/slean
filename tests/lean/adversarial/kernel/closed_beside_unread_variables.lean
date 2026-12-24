import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR10): Lean's kernel computes `Nat` operations, and compares with
`true` by reducing, only in terms without a free variable (`has_fvar`). A function that was given one and doesn't read
it is such a term, however many others it reads. Beside 254 of them or more the kernel took it for one with a free
variable, added a thousand million by successors, and refused after a minute what stock Lean accepts at once.
-/
open Lean Meta

namespace Adv.Unread

def one (_ : Nat → Nat) : Nat := 1
def alsoOne (_ : Nat) : Nat := 1

def nat : Expr := mkConst ``Nat
def big : Expr := mkRawNatLit 1000000000
def nat2 (f : Name) (a b : Expr) : Expr := mkApp2 (mkConst f) a b

/-- `fun x y₁ … yₙ => op (one fun z => z + y₁ + … + yₙ) 1000000000`, given `x` and `n` zeros. (With `reads`, the
function reads `x`, too.) -/
def given (op : Name) (n : Nat) (reads : Bool) (x m : Expr) : Expr :=
  let sum := n.fold (fun i _ s => nat2 ``Nat.add s (.bvar (i + 1))) (.bvar 0)
  let sum := if reads then nat2 ``Nat.add sum (.bvar (n + 1)) else sum
  let body := nat2 op (mkApp (mkConst ``one) (.lam `z nat sum .default)) m
  mkAppN (.app ((n + 1).repeat (fun e => .lam `y nat e .default) body) x) (Array.replicate n (mkRawNatLit 0))

def said (r : Except Kernel.Exception α) (ok : α → String) : String :=
  match r with
  | .ok a => ok a
  | .error (.other m) => m
  | .error _ => "an error"

run_meta do
  let env := (← getEnv)
  for n in [0, 10, 30, 61, 62, 63, 64, 252, 253, 254, 255, 256, 300, 1000] do
    let eq (ty l r : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) ty l r
    let refl (ty r : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty r
    let check (ty l r : Expr) : String :=
      let type := Expr.forallE `x nat (eq ty l r) .default
      let value := Expr.lam `x nat (refl ty r) .default
      said (env.toKernelEnv.addDeclCore 0 0 (.thmDecl { name := `t, levelParams := [], type, value }) none)
        fun _ => "accepted"
    let sum := check nat (given ``Nat.add n false (.bvar 0) big) (mkRawNatLit 1000000001)
    let le := check (mkConst ``Bool) (given ``Nat.ble n false (.bvar 0) big) (mkConst ``true)
    let read := check nat (given ``Nat.add n true (.bvar 0) (mkRawNatLit 3)) (mkRawNatLit 4)
    IO.println s!"{n} read: a sum {sum}; a comparison {le}; with the variable {read}"
    -- a loose variable and a metavariable are none of `has_fvar`'s
    let ask (x : Expr) :=
      said (Kernel.isDefEq env {} (given ``Nat.add n false x big) (mkRawNatLit 1000000001)) toString
    IO.println s!"  given a loose variable: {ask (.bvar 0)}; a metavariable: {ask (.mvar ⟨`m⟩)}"
  for x in [Expr.bvar 0, .bvar 70000, .mvar ⟨`m⟩, .lit (.natVal 3)] do
    let t := nat2 ``Nat.add (mkApp (mkConst ``alsoOne) x) big
    IO.println s!"{x} unread: {said (Kernel.isDefEq env {} t (mkRawNatLit 1000000001)) toString}"

end Adv.Unread
