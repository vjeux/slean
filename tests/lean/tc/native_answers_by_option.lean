import Lean
/-! spec 023 FR97: an instance found, or not found, under one setting of the options is no answer
under another. Every query below is asked after every other one in the same Meta state, each under
its own setting, and MUST answer what it answers on its own. -/
open Lean Meta

/-- `n` is implicit and not a type: looking an instance up passes over it, unification checks it. -/
class K {n : Nat} (u : Unit) : Type where
  val : Nat
def d : Nat := 5
/-- For `K d`: `d` unfolds where implicit arguments are compared at the default transparency. -/
instance : @K 5 () := ⟨1⟩

class C (α : Type) where
  c : Nat
@[reducible] def f : Nat → Type
  | 0 => Nat
  | n + 1 => f n
axiom k : Nat
/-- For `C (f k)`: smart unfolding leaves `f k` as it is, which finds this instance; without it `f k`
unfolds to a stuck recursor, which finds none. -/
instance (n : Nat) : C (f n) := ⟨1⟩

/-- `synthInstance?`, or the same instance pending in a unification (`synthPending`). -/
def ask (cls : Expr) (val : Name) (pending : Bool) : MetaM Bool := do
  unless pending do return (← synthInstance? cls).isSome
  let i ← mkFreshExprMVar cls .synthetic
  isDefEq (mkApp (mkAppN (mkConst val) cls.getAppArgs) i) (mkRawNatLit 1)

def queries : Array (Expr × Name) :=
  let u := mkConst ``Unit.unit
  #[(mkApp2 (mkConst ``K) (mkConst ``d) u, ``K.val),
    (mkApp (mkConst ``C) (mkApp (mkConst ``f) (mkConst ``k)), ``C.c)]

def settings : Array (Options → Options) :=
  #[id, (·.setBool `backward.isDefEq.respectTransparency false), (·.setBool `smartUnfolding false)]

set_option pp.explicit true in
run_meta do
  let mut all : Array (MessageData × MetaM Bool) := #[]
  for (cls, val) in queries do
    for pending in [false, true] do
      for s in settings, i in [0:3] do
        all := all.push (m!"{cls}, pending {pending}, setting {i}", withOptions s (ask cls val pending))
  let fresh (x : MetaM (Array Bool)) : MetaM (Array Bool) := withoutModifyingState do
    modifyCache fun _ => {}
    x
  let alone ← fresh (all.mapM (·.2)) -- each under its own setting
  for (what, q) in all, a in alone do
    logInfo m!"{what}: {← fresh (return #[← q])}, {a} after the others"
  let mut wrong : Nat := 0
  for (w₁, a) in all, x in alone do
    for (w₂, b) in all, y in alone do
      for (w₃, c) in all, z in alone do
        let r ← fresh (return #[← a, ← b, ← c])
        if r != #[x, y, z] then
          wrong := wrong + 1
          if wrong ≤ 4 then logInfo m!"{w₁}; {w₂}; {w₃}: {r}"
  logInfo m!"{all.size ^ 3} sequences, {wrong} answered otherwise"

/-! The instances to try for a goal, too: Meta's own kept answers no longer hold here, since a
definition's reducibility changed in between. -/
def askAndChange (what : String) (g : Name) : MetaM Unit := do
  let r ← synthInstance? (mkApp (mkConst ``C) (mkApp (mkConst ``f) (mkConst ``k)))
  logInfo m!"{what}: {r}"
  setReducibilityStatus g .reducible
def g₁ := 1
def g₂ := 1
run_meta do
  withOptions (·.setBool `smartUnfolding false) do askAndChange "without smart unfolding" ``g₁
  askAndChange "with it" ``g₂
