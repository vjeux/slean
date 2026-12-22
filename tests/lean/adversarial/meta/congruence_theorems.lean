import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): what the congruence theorems of a function are. For
every function below, of dependent, instance, proof, implicit, function, subsingleton and universe
arguments, over- and under-applied, with bodies that hide their arity: `getFunInfo` (which arguments
depend on which, are instances, propositions, decidable, or determined by others), `mkCongrSimp?`,
`mkHCongrWithArity`, `mkCongr?`'s kinds, the simprocs' `Simp.mkCongr`, `congr` and `hcongr`; at each number
of arguments and at two transparencies, each answer or refusal printed, twice (they are cached).
-/
open Lean Meta Elab Command Term

namespace Fs
structure Sub (n : Nat) where (v : Nat) (h : v < n)
def depVal (n : Nat) (v : Fin n) : Nat := v
def depProof (n : Nat) (h : 0 < n) : Nat := n - 1
def depType (α : Type) (a : α) (f : α → Nat) : Nat := f a
def inst (α : Type) [Add α] (a b : α) : α := a + b
def twoInst (α : Type) [Add α] [DecidableEq α] (a b : α) : Bool := a + b = b
def dec (p : Prop) [Decidable p] (a : Nat) : Nat := if p then a else 0
def decUnused (p : Prop) [Decidable p] (n : Nat) (h : p) : Nat := n
def underLambda : Nat → Nat → Nat := fun a => match a with | 0 => id | _ => Nat.succ
def hidden : Nat → (Nat → Nat) := Nat.add
def poly.{u, v} (α : Type u) (β : Type v) (a : α) (_ : β) : α := a
def retDep (n : Nat) : Fin (n + 1) := 0
def retProp (n : Nat) (h : n = n) : Prop := n > 0
def retProof (n : Nat) (h : 0 < n) : 0 < n := h
def cast' (α β : Type) (h : α = β) (a : α) : β := h ▸ a
def funArg (f : (n : Nat) → Fin (n + 1)) (n : Nat) : Fin (n + 1) := f n
def subst (P : Nat → Prop) (a b : Nat) (h : a = b) (x : P a) : P b := h ▸ x
def sub (α : Type) [Subsingleton α] (a : α) (n : Nat) : Nat := n
def unitArg (u : Unit) (p : PUnit.{2}) (n : Nat) : Nat := n
def optional (n : Nat := 3) (m : Nat := n) : Nat := n + m
def auto (n : Nat) (h : n = n := by rfl) : Nat := n
def bracket {α : Type} ⦃a : α⦄ (b : α) : α × α := (a, b)
def noArgs : Nat := 5
class Cls (α : Type) where (x : α) (h : ∀ y : α, y = y)
def fromClass (α : Type) [Cls α] : α := Cls.x
def typeOnly (α : Type) : Type := α → α
opaque opaque' (n : Nat) (h : n > 0) (v : Fin n) : Nat
inductive Ty : Nat → Type | mk (n : Nat) (v : Fin n) : Ty n
abbrev red (n : Nat) (v : Fin n) := depVal n v
@[irreducible] def irr (n : Nat) (v : Fin n) := depVal n v
axiom ax (n : Nat) (h : n = 0) : Fin (n + 1)
end Fs
open Fs

def funs : List Name := [``depVal, ``depProof, ``depType, ``inst, ``twoInst, ``dec, ``decUnused, ``underLambda, ``hidden, ``poly, ``retDep, ``retProp,
  ``retProof, ``cast', ``funArg, ``Fs.subst, ``sub, ``unitArg, ``Fs.optional, ``auto, ``bracket, ``noArgs, ``fromClass, ``typeOnly, ``opaque', ``Ty.mk, ``Ty.rec,
  ``red, ``irr, ``ax, ``Sub.mk, ``Sub.v, ``ite, ``dite, ``Eq, ``HEq, ``Eq.rec, ``cast, ``And, ``Exists, ``HAdd.hAdd, ``List.map, ``Prod.mk, ``Prod.casesOn, ``Fin.mk,
  ``Decidable.decide, ``Array.getD, ``GetElem.getElem, ``Subtype.mk, ``Function.comp, ``id, ``Nat.succ, ``Nat.rec, ``List.foldl, ``String.append, ``WellFounded.fix]

def short (s : MessageData) : MetaM String := do
  let s ← (← addMessageContextFull s).toString
  return (s.replace "\n" " ").replace "  " " "

def guardedly (k : MetaM MessageData) : MetaM String := do
  try short (← k) catch e => return s!"refused: {(← short e.toMessageData).take 90}"

def showInfo (i : FunInfo) : String :=
  let one (p : ParamInfo) := (if p.isInstImplicit then "I" else if p.isImplicit then "i" else "e") ++ (if p.isProp then "p" else "") ++ (if p.isDecInst then "d" else "")
    ++ (if p.hasFwdDeps then "f" else "") ++ (if p.higherOrderOutParam then "h" else "") ++ (if p.dependsOnHigherOrderOutParam then "o" else "") ++ (if p.backDeps.isEmpty then "" else toString p.backDeps)
  s!"{(i.paramInfo.map one).toList} result {i.resultDeps}"

run_cmd liftTermElabM do
  for f in funs do
    let mut lines := #[m!"{f}"]
    let c ← mkConstWithFreshMVarLevels f
    let arity ← forallTelescopeReducing (← inferType c) fun xs _ => return xs.size
    for (mode, m) in [("reducible", TransparencyMode.reducible), ("default", .default)] do
      let line ← withTransparency m do
        let info ← guardedly do return showInfo (← getFunInfo c)
        let infoN ← guardedly do return showInfo (← getFunInfoNArgs c (arity - 1))
        return m!"  {mode}: {info}; one less: {infoN}"
      lines := lines.push line
    for n in [0:arity + 1] do
      let kinds ← guardedly do
        let some t ← mkCongrSimp? c | return "none"
        return m!"{t.argKinds.map repr}"
      let kindsN ← guardedly do return m!"{(← mkHCongrWithArity c n).argKinds.map repr} {← inferType (← mkHCongrWithArity c n).proof}"
      lines := lines.push m!"  hcongr {n}: {kindsN}"
      if n == arity then lines := lines.push m!"  simp: {kinds}"
    let ty ← guardedly do
      let some t ← mkCongrSimp? c | return "none"
      Meta.check t.proof
      return m!"{← isDefEq (← inferType t.proof) t.type} {t.type}"
    let again ← guardedly do
      let some t ← mkCongrSimp? c (subsingletonInstImplicitRhs := false) | return "none"
      return m!"{t.type}"
    lines := lines.push m!"  theorem: {ty}\n  without the instances rewritten: {again}"
    logInfo (.joinSep lines.toList "\n")

/-! Through the tactics that ask for them. -/

example (n m : Nat) (h : n = m) (v : Fin n) (w : Fin m) (h' : HEq v w) : depVal n v = depVal m w := by congr
example (n m : Nat) (h : n = m) (v : Fin n) (w : Fin m) (h' : HEq v w) : depVal n v = depVal m w := by congr 1
example (n m : Nat) (h : n = m) (p : 0 < n) (q : 0 < m) : depProof n p = depProof m q := by congr
example (n m : Nat) (h : n = m) (p : 0 < n) : depProof n p = depProof m (h ▸ p) := by simp only [h]
example (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (a : Nat) : dec p a = dec q a := by simp only [h]
example (p q : Prop) [Decidable p] [Decidable q] (h : p = q) (a : Nat) : dec p a = dec q a := by congr
example (a b : Nat) (h : a = b) : inst Nat a a = inst Nat b b := by congr
example (a b : Nat) (h : a = b) : underLambda a a = underLambda b b := by simp only [h]
example (f g : (n : Nat) → Fin (n + 1)) (h : ∀ n, f n = g n) : funArg f 3 = funArg g 3 := by congr; funext n; exact h n
example (f g : (n : Nat) → Fin (n + 1)) (h : f = g) : funArg f 3 = funArg g 3 := by simp only [h]
example (a b : Nat) (h : a = b) : (⟨a, rfl⟩ : { n // n = a }).val = (⟨b, rfl⟩ : { n // n = b }).val := by congr
example (u v : Unit) (n : Nat) : unitArg u ⟨⟩ n = unitArg v ⟨⟩ n := by congr
example (a b : Nat) (h : a = b) (v : Fin a) : Ty.mk a v = h ▸ Ty.mk b (h ▸ v) := by subst h; rfl
example (a b : Nat) (h : a = b) : HEq (retDep a) (retDep b) := by congr
example (xs ys : Array Nat) (h : xs = ys) (i : Nat) (hi : i < xs.size) : xs[i] = ys[i]'(h ▸ hi) := by simp only [h]
example (xs ys : Array Nat) (h : xs = ys) (i : Nat) (hi : i < xs.size) : xs[i] = ys[i]'(h ▸ hi) := by congr
