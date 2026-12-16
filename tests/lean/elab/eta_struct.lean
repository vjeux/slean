import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR3 (same declarations), spec 004 FR9: structure eta (`etaStruct?`, `etaStructReduce`)
as structure instances use it: a parent built from its own projections becomes the parent
value, projections of a different value, a different field order or different parameters
stay a constructor application. The values are printed whole.
-/

structure A where
  x : Nat
  y : Nat

structure B extends A where
  z : Nat

structure P (α : Type) where
  fst : α
  snd : α

def b1 (a : A) : B := { a with z := 1 }
def b2 (a : A) : B := { x := a.x, y := a.y, z := 2 }
def b3 (a a' : A) : B := { x := a.x, y := a'.y, z := 3 }
def b4 (a : A) : B := { x := a.y, y := a.x, z := 4 }
def p1 (p : P Nat) : P Nat := { fst := p.fst, snd := p.snd }
def p2 (p : P Nat) (q : P Nat) : P Nat := { fst := p.fst, snd := q.snd }

#eval show MetaM Unit from do
  for n in [``b1, ``b2, ``b3, ``b4, ``p1, ``p2] do
    let ci ← getConstInfo n
    logInfo m!"{n} := {toString ci.value!}"
  let e ← withLocalDeclD `a (mkConst ``A) fun a => do
    let e := mkApp2 (mkConst ``A.mk) (mkApp (mkConst ``A.x) a) (mkApp (mkConst ``A.y) a)
    let r ← etaStructReduce e (· == ``A)
    let r' ← etaStructReduce e (· == ``B)
    mkLambdaFVars #[a] (mkApp2 (mkConst ``Prod.mk [1, 1]) r r')
  logInfo m!"{toString e}"
  logInfo m!"{← getStructureName (mkConst ``A)}"
  try discard <| getStructureName (mkConst ``Nat) catch ex => logInfo ex.toMessageData
