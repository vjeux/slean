import Lean
/-! spec 014 FR78: an inductive declaration whose number of parameters is no small one, which only a metaprogram can write. Lean's kernel
says what's wrong with the declaration, in its own order: a metavariable or a free variable first, then a number that is no scalar
(2^63 or more), then everything that goes by the number. Lean 4.33 to 4.36 read that in 32 bits, so that 2^32 parameters are none;
Lean 4.37 reads it whole. -/
open Lean

def numbers : List Nat := [0, 1, 2, 2^32 - 1, 2^32, 2^32 + 1, 2^32 + 2, 2^33 + 1, 2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64, 2^64 + 1, 2^70]

/-- What the kernel says of `d n` for each of the numbers, and the numbers of what it added. -/
def said (what : String) (d : Nat → Declaration) : CoreM Unit := do
  for n in numbers do
    let env ← getEnv
    let r ← try addDecl (d n); pure "added" catch e => e.toMessageData.toString
    let mut counts := ""
    for c in [`Tee, `Tee.mk, `Tee.rec] do
      match (← getEnv).find? c with
      | some (.inductInfo i) => counts := counts ++ s!" type {i.numParams} {i.numIndices} {i.numNested}"
      | some (.ctorInfo i) => counts := counts ++ s!" constructor {i.numParams} {i.numFields}"
      | some (.recInfo i) => counts := counts ++ s!" recursor {i.numParams} {i.numIndices} {i.numMotives} {i.numMinors}"
      | _ => pure ()
    IO.println s!"{what}, {n}: {r.replace "\n" " "}{counts}"
    setEnv env

def ind (types : List InductiveType) (unsafe? := false) (n : Nat) : Declaration := .inductDecl [] n types unsafe?
def tee (type : Expr) (ctors : List (Name × Expr)) (name : Name := `Tee) : InductiveType :=
  { name, type, ctors := ctors.map fun (n, t) => ⟨n, t⟩ }
def c (n : Name) (args : List Expr := []) : Expr := mkAppN (.const n []) args.toArray
def nat : Expr := .const `Nat []
def type1 : Expr := .sort (.succ .zero)
def arrow (a b : Expr) : Expr := .forallE `a a b .default
def list (e : Expr) : Expr := .app (.const `List [.zero]) e

run_meta said "no type" (ind [])
run_meta said "no type, unsafe" (ind [] true)
run_meta said "no parameter" (ind [tee type1 [(`Tee.mk, c `Tee)]])
run_meta said "one parameter" (ind [tee (arrow type1 type1) [(`Tee.mk, arrow type1 (c `Tee [.bvar 0]))]])
def two := tee (arrow type1 (arrow nat type1)) [(`Tee.mk, arrow type1 (arrow nat (arrow (.bvar 1) (c `Tee [.bvar 2, .bvar 1]))))]
run_meta said "two, or one and an index" (ind [two])
run_meta said "an index" (ind [tee (arrow nat type1) [(`Tee.mk, c `Tee [.lit (.natVal 0)])]])
run_meta said "no constructor" (ind [tee type1 []])
run_meta said "two types" (ind [tee type1 [(`Tee.mk, arrow (c `U) (c `Tee))], tee type1 [(`U.mk, c `U)] `U])
run_meta said "nested" (ind [tee type1 [(`Tee.mk, arrow (list (c `Tee)) (c `Tee))]])
def nestedOne := tee (arrow type1 type1) [(`Tee.mk, arrow type1 (arrow (list (c `Tee [.bvar 0])) (c `Tee [.bvar 1])))]
run_meta said "nested, with a parameter" (ind [nestedOne])
run_meta said "a metavariable in the type" (ind [tee (.mvar ⟨`m⟩) []])
run_meta said "a metavariable in a constructor" (ind [tee type1 [(`Tee.mk, .mvar ⟨`m⟩)]])
run_meta said "a free variable in the second type" (ind [tee type1 [], tee (.fvar ⟨`x⟩) [] `U])
run_meta said "no sort" (ind [tee nat []])
run_meta said "an unknown constant" (ind [tee (c `nowhere) []])
run_meta said "a level parameter twice" fun n => .inductDecl [`u, `u] n [tee type1 []] false
run_meta said "a name that's there" (ind [tee type1 [] `Nat])
