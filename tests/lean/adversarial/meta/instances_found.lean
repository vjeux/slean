import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): type class resolution. Which instance is found is
the answer, so every query prints the instance term itself (and `none`, or the error's first line,
where there is none): priorities and ties by order of declaration, local instances and their
order, scoped, erased and shadowed ones, output parameters, default instances, diamonds, classes
over functions, propositions and universes, cycles, instances
whose arguments are found only by unification, and the same query again after the instances changed.
-/
open Lean Meta Elab Command Term

elab "#inst " ts:term,+ : command => runTermElabM fun _ => do
  let mut lines := #[]
  for t in ts.getElems do
    let line ← withNewMCtxDepth do
      try
        let ty ← elabType t
        synthesizeSyntheticMVarsNoPostponing
        let ty ← instantiateMVars ty
        let r ← try pure m!"{← synthInstance ty}" catch e => do
          let s ← (← addMessageContextFull e.toMessageData).toString
          pure m!"no: {(s.splitOn "\n").headD ""}"
        let again ← synthInstance? ty
        return m!"{ty}\n  {r}\n  again {again.isSome}, at instances {← withReducibleAndInstances (return (← synthInstance? ty).isSome)}"
      catch _ => return m!"{t}: not elaborated"
    lines := lines.push line
  logInfo (.joinSep lines.toList "\n")

class A (α : Type) where a : Nat
namespace Priority
instance first : A Nat := ⟨1⟩
instance second : A Nat := ⟨2⟩
instance (priority := low) lowOne : A String := ⟨3⟩
instance (priority := 200) p200 : A String := ⟨4⟩
instance (priority := high) highOne : A String := ⟨5⟩
instance afterHigh : A String := ⟨6⟩
instance (priority := 10) generic (α : Type) : A (List α) := ⟨7⟩
instance specific : A (List Nat) := ⟨8⟩
instance needsMore [A α] [A β] : A (α × β) := ⟨9⟩
instance pairOfNat : A (Nat × α) := ⟨10⟩
#inst A Nat, A String, A (List Nat), A (List Bool), A (Nat × Nat), A (Nat × Bool), A (String × Nat), A Bool, A (List (List Bool))
attribute [-instance] second highOne
#inst A Nat, A String
attribute [instance] second
#inst A Nat
end Priority

namespace Out
class Elem (c : Type) (e : outParam Type) where elem : c → Option e
instance listElem : Elem (List α) α := ⟨List.head?⟩
instance stringElem : Elem String Char := ⟨fun s => s.toList.head?⟩
class Semi (α : Type) (β : semiOutParam Type) where s : Nat
instance semiNat : Semi Nat String := ⟨1⟩
instance semiNat' : Semi Nat Bool := ⟨2⟩
#inst Elem (List Nat) Nat, Elem (List Nat) Bool, Elem String Char, Elem String Nat, Semi Nat Bool, Semi Nat String, Semi Nat Nat
example (xs : List Nat) := Elem.elem xs
#check fun (xs : List Nat) => Elem.elem xs
end Out

namespace Local
section
variable {α : Type} [i1 : A α] [i2 : A α] (n : Nat) [NeZero n]
#inst A α, A (α × α), NeZero n, A (List α)
example : A α := inferInstance
end
def withLocal (α : Type) (inst : A α) : Nat := A.a α
def shadow (α : Type) [one : A α] : Nat := let two : A α := ⟨A.a α + 1⟩; A.a α
def letInst (α : Type) : Nat := letI : A α := ⟨5⟩; haveI : A (α × α) := ⟨6⟩; A.a α + A.a (α × α)
#eval (shadow (one := ⟨3⟩) Nat, letInst Nat, withLocal Nat ⟨9⟩)
#print shadow
end Local

namespace Defaults
class D (α : Type) (β : Type) where d : α → β
@[default_instance] instance natString : D Nat String := ⟨toString⟩
@[default_instance 200] instance natNat : D Nat Nat := ⟨id⟩
instance natBool : D Nat Bool := ⟨(· == 0)⟩
#check fun n : Nat => D.d n
#eval D.d 3
#check (D.d 3 : Bool)
class Num' (α : Type) where ofNat : Nat → α
@[default_instance] instance : Num' Int := ⟨Int.ofNat⟩
#check Num'.ofNat 5
end Defaults

namespace Hard
class Cyc1 (α : Type) where
class Cyc2 (α : Type) where
instance [Cyc2 α] : Cyc1 α where
instance [Cyc1 α] : Cyc2 α where
instance cycNat : Cyc2 Nat where
class P (n : Nat) : Prop where
instance p0 : P 0 where
instance pS [P n] : P (n + 1) where
class B (α : Type) where
class T1 (α : Type) extends B α where
class T2 (α : Type) extends B α where
class Both (α : Type) extends T1 α, T2 α where
instance bothNat : Both Nat where
instance t1List [T1 α] : T1 (List α) where
instance bViaT2 [T2 α] : B (Option α) where
class F (f : Nat → Nat) where
instance fSucc : F (fun n => n + 1) where
instance fId : F id where
instance fComp [F f] [F g] : F (fun n => f (g n)) where
class U.{u} (α : Sort u) where
instance uProp : U Prop where
instance uType : U (Type u) where
instance uPi {β : α → Type} [∀ a, U (β a)] : U ((a : α) → β a) where
instance uNat : U Nat where
#inst Cyc1 Nat, Cyc2 Nat, Cyc1 Bool, Cyc2 (Nat × Nat), P 5, P 0, B Nat, T1 Nat, T2 Nat, T1 (List (List Nat)), B (List Nat), B (Option Nat), Both Nat, Both (List Nat)
#inst F (fun n => n + 1), F id, F Nat.succ, F (fun n => (n + 1) + 1), F (fun n => n)
#inst U Prop, U Type, U (Type 1), U (Nat → Nat), U ((n : Nat) → Nat → Nat), U (Nat → Bool), U True
end Hard

namespace Unify
class S (n : Nat) where
instance s5 : S 5 where
instance sAdd [S n] : S (n + 10) where
def five := 5
@[reducible] def fiveR := 5
#inst S 5, S (2 + 3), S 15, S (five), S fiveR, S (5 + 10), S 25, S (3 * 5), S [1, 2, 3, 4, 5].length
class V (α : Type) (n : Nat) where
instance vFin : V (Fin n) n where
#inst V (Fin 3) 3, V (Fin 3) (2 + 1), V (Fin (2 + 1)) 3, V (Fin 3) 4
end Unify

namespace Changes
class Q (α : Type) where q : Nat
def ask (α : Type) : MetaM MessageData := do return m!"{(← synthInstance? (mkApp (.const ``Q []) (.const ``Nat []))).isSome}"
run_meta logInfo (← ask Nat)
instance qNat : Q Nat := ⟨1⟩
run_meta logInfo (← ask Nat)
#eval Q.q Nat
instance qNat' : Q Nat := ⟨2⟩
#eval Q.q Nat
attribute [-instance] qNat'
#eval Q.q Nat
section
attribute [local instance] qNat'
#eval Q.q Nat
end
#eval Q.q Nat
namespace Inner
scoped instance qInner : Q Nat := ⟨3⟩
#eval Q.q Nat
end Inner
#eval Q.q Nat
open Inner in
#eval Q.q Nat
end Changes
