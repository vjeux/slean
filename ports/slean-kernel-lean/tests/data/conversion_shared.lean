import Lean
open Lean

/-! spec 014 FR83: one term reached through two environments, whose parts are shared: `D(n+1) = f D(n)
D(n)` over a closure, `2 ^ n` paths deep. Lean's `t == s` compares the two sides at once. Each line is
one declaration given to the kernel alone. -/

axiom f : (Nat → Nat) → (Nat → Nat) → (Nat → Nat)
abbrev spin (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f 0) (fun _ ih => ih) n
axiom P : Nat → Prop
axiom mk : ∀ n, P (spin (fun x => Nat.add x n) 400000000)
axiom c : Nat
axiom d : Nat

def dag (leaf : Expr) : Nat → Expr
  | 0 => leaf
  | n + 1 =>
    let below := dag leaf n
    mkApp2 (mkConst ``f) below below

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let nat := mkConst ``Nat
  let fn := mkForall `y .default nat nat
  let konst (e : Expr) := mkLambda `y .default nat e
  -- `(fun x => D(fun y => x)) c = D(fun y => e)`, by reflexivity of the right side
  for n in [1, 4, 40, 400] do
    let l := mkApp (mkLambda `x .default nat (dag (konst (.bvar 1)) n)) (mkConst ``c)
    let same (label : String) (e : Expr) :=
      let r := dag (konst e) n
      probe env s!"{label}_{n}" (mkApp3 (mkConst ``Eq [1]) fn l r) (mkApp2 (mkConst ``Eq.refl [1]) fn r)
    same "shared" (mkConst ``c)
    same "shared_other_leaf" (mkConst ``d)
  -- `mk 5` at its type written out: the same term, whose computation never ends
  let some (.axiomInfo mk) := env.find? ``mk | throwError "no axiom"
  probe env "same_type_never_computed" (mk.type.bindingBody!.instantiate1 (mkRawNatLit 5))
    (mkApp (mkConst ``mk) (mkRawNatLit 5))
