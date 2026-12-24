import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR10): what the kernel says of each field of a value whose type has
one constructor and 0 to 140 parameters. A proposition's field that is no proof can't be read, nor any field after one
that is no proof and that a later type names. What else the later types name, a parameter 63 binders further out for
one, doesn't matter: `second` was refused.
-/
open Lean Meta

namespace Adv.Fields

inductive Wide (p : Prop) (a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
    a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48
    a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 : Nat) : Prop
  | intro (n : Nat) (h : p)

theorem second (x : Wide p a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
    a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48
    a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62) : p := x.2
#print axioms second

/-- The next of a row of numbers, below `n`. -/
def roll (n : Nat) : StateM Nat Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s >>> 33) % n, s)

/-- A field's type: a number's, a function's, or a proof's of something about the `props` and `nats` before it. -/
def fieldType (props nats : Array Expr) : StateM Nat Expr := do
  let nat := mkConst ``Nat
  let prop : StateM Nat Expr := do
    if props.isEmpty then return mkConst ``True else return props[← roll props.size]!
  let num : StateM Nat Expr := do
    if nats.isEmpty then return mkRawNatLit 0 else return nats[← roll nats.size]!
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) nat a b
  let arrow (a b : Expr) := Expr.forallE `y a b .default
  match ← roll 9 with
  | 0 | 1 => return nat
  | 2 | 3 => prop
  | 4 => return eq (← num) (← num)
  | 5 => return arrow (← prop) (← prop)
  | 6 => return arrow nat (eq (.bvar 0) (← num))
  | 7 => return arrow nat nat
  | _ => return mkApp2 (mkConst ``And) (← prop) (eq (← num) (mkRawNatLit 0))

partial def withFields (n : Nat) (props nats fields : Array Expr) (k : Array Expr → StateT Nat MetaM Unit) :
    StateT Nat MetaM Unit := do
  if n = 0 then
    k fields
  else
    let type ← modifyGet (fieldType props nats).run
    withLocalDeclD (.mkSimple s!"f{fields.size}") type fun f =>
      withFields (n - 1) props (if type.isConstOf ``Nat then nats.push f else nats) (fields.push f) k

/-- What the kernel says of each field of `x : name …`, of `params` parameters, and of the one after the last. -/
def verdicts (name : Name) (params fields : Nat) (sort : Level) : StateT Nat MetaM Unit := do
  let mut decls := #[]
  for i in [0:params] do
    let type := if (← modifyGet (roll 3).run) == 0 then .sort .zero else mkConst ``Nat
    decls := decls.push (Name.mkSimple s!"p{i}", fun (_ : Array Expr) => (pure type : StateT Nat MetaM Expr))
  withLocalDeclsD decls fun ps => do
    let props ← ps.filterM fun p => return (← inferType p).isProp
    let nats ← ps.filterM fun p => return (← inferType p).isConstOf ``Nat
    let self := mkAppN (mkConst name) ps
    withFields fields props nats #[] fun fs => do
      let ctor := { name := name ++ `mk, type := ← mkForallFVars (ps ++ fs) self }
      let type := { name, type := ← mkForallFVars ps (.sort sort), ctors := [ctor] }
      let env ← ofExceptKernelException <|
        (← getEnv).toKernelEnv.addDeclCore 0 0 (.inductDecl [] params [type] false) none
      let env := Environment.ofKernelEnv env
      withLocalDeclD `x self fun x => do
        let mut out := s!"{name} of {params} parameters, {if sort.isZero then "a proposition" else "a type"}:"
        for i in [0:fields + 1] do
          let r ← match Kernel.check env (← getLCtx) (.proj name i x) with
            | .ok t => withEnv env do return s!"{← ppExpr t}"
            | .error e =>
              let m ← (e.toMessageData {}).toString
              pure (if m.startsWith "(kernel) invalid projection" then "refused" else m)
          out := out ++ s!" .{i + 1} {r};"
        IO.println out

run_meta do
  let go : StateT Nat MetaM Unit := do
    for k in [0:200] do
      let near := (← modifyGet (roll 2).run) == 0
      let params ← modifyGet (roll (if near then 14 else 140)).run
      let fields ← modifyGet (roll 6).run
      let isType := (← modifyGet (roll 3).run) == 0
      verdicts (.mkSimple s!"T{k}") (if near then 56 + params else params) (fields + 1)
        (if isType then .succ .zero else .zero)
  discard <| go.run 1

end Adv.Fields
