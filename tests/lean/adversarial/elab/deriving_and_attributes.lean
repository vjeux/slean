import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): what deriving handlers and attributes make. Each
handler on enumerations, recursive, mutual, nested, indexed and polymorphic types, structures with
proofs, dependent and function fields, where it works and where it refuses, and what the instances
answer; then `instance` and `default_instance` priorities, `@[ext]`, `@[simps]`-less projections,
`@[reducible]`, `@[inline]` and `@[implemented_by]` in their wrong places, `@[deprecated]`, `@[simp]` on what
is no equation, attributes added later, locally and in the wrong scope, and docstrings.
-/
open Lean Elab Command

inductive Enum | a | b | c deriving Repr, BEq, DecidableEq, Hashable, Ord, Inhabited, Nonempty, ToExpr, TypeName
#eval (Enum.a, (default : Enum), compare Enum.a .b, compare Enum.c .b, Enum.a == .a, Enum.a == .b, hash Enum.a == hash Enum.b, decide (Enum.a = .c))
#check (inferInstance : Nonempty Enum)
#synth ToExpr Enum
#print instDecidableEqEnum
#print axioms instDecidableEqEnum
inductive Tree (α : Type u) | leaf | node (l : Tree α) (x : α) (r : Tree α) deriving Repr, BEq, DecidableEq, Hashable, Ord, Inhabited
def t : Tree Nat := .node (.node .leaf 1 .leaf) 2 .leaf
#eval t
#eval (t == t, t == .leaf, decide (t = t), compare t .leaf, compare .leaf t, hash t == hash t, (default : Tree Nat))
#eval reprPrec t 1024
#eval Tree.node (.node .leaf "a" .leaf) "b" .leaf
example : t = t := by decide
example : t ≠ .leaf := by decide
#check @instReprTree
#check @instDecidableEqTree
#print axioms instDecidableEqTree
mutual
inductive Ma | a (n : Nat) (b : Mb) | z deriving Repr, BEq, Hashable, Inhabited, DecidableEq, Ord
inductive Mb | b (x : Ma) deriving Repr, BEq, Hashable, Inhabited, DecidableEq, Ord
end
#eval (Ma.a 1 (.b .z), Ma.a 1 (.b .z) == .z, hash (Mb.b .z) == hash (Mb.b (.a 0 default)))
#eval decide (Ma.a 1 (.b .z) = .z)
inductive Rose | node (n : Nat) (cs : List Rose) deriving Repr, BEq, Hashable, Inhabited
#eval Rose.node 1 [.node 2 [], .node 3 []]
#eval Rose.node 1 [.node 2 []] == .node 1 [.node 2 [], .node 3 []]
deriving instance DecidableEq for Rose
deriving instance Ord for Rose
inductive Arr | node (cs : Array Arr) (o : Option Arr) deriving Repr, BEq, Inhabited
#eval Arr.node #[.node #[] none] (some (.node #[] none))
inductive Vec (α : Type u) : Nat → Type u | nil : Vec α 0 | cons (x : α) (v : Vec α n) : Vec α (n + 1) deriving Repr, DecidableEq, BEq, Hashable
#eval (Vec.cons 1 (.cons 2 .nil), Vec.cons 1 .nil == .cons 2 .nil, decide (Vec.cons 1 .nil = .cons 1 .nil))
deriving instance Inhabited for Vec
deriving instance Ord for Vec
structure St (α : Type) (n : Nat) where
  x : α
  y : Nat := 5
  h : y > n := by omega
  z : Fin n → α := fun _ => x
deriving Inhabited
structure Plain where
  a : Nat
  b : String := "d"
  c : List (Nat × Bool) := []
deriving Repr, BEq, DecidableEq, Hashable, Ord, Inhabited, ToJson, FromJson, ToExpr, Server.RpcEncodable
#eval ({ a := 1 } : Plain)
#eval ({ a := 1, c := [(1, true)] } : Plain) == { a := 1 }
#eval toJson ({ a := 1, c := [(1, true)] } : Plain)
#eval (fromJson? (toJson ({ a := 1 } : Plain)) : Except String Plain)
#eval (fromJson? (json% { "a": "x" }) : Except String Plain)
#eval (fromJson? (json% { "b": "x" }) : Except String Plain)
#eval compare ({ a := 1 } : Plain) { a := 1, b := "e" }
run_cmd logInfo m!"{toExpr ({ a := 1, c := [(1, true)] } : Plain)}"
structure WithProof where (n : Nat) (h : n > 3) deriving Repr, DecidableEq, BEq, Hashable
#eval (⟨5, by decide⟩ : WithProof)
example : (⟨5, by decide⟩ : WithProof) ≠ ⟨6, by decide⟩ := by decide
deriving instance Inhabited for WithProof
structure Dep where (n : Nat) (v : Fin n) deriving Repr, DecidableEq, Hashable
#eval ((⟨5, 3⟩ : Dep), decide ((⟨5, 3⟩ : Dep) = ⟨6, 3⟩))
structure Ext1 extends Plain where (e : Enum) deriving Repr, BEq, ToJson, FromJson, Inhabited
#eval ({ a := 1, e := .b } : Ext1)
#eval toJson ({ a := 1, e := .b } : Ext1)
inductive JsonSum | none | one (n : Nat) | two (a : Nat) (b : String) deriving ToJson, FromJson, Repr
#eval [toJson JsonSum.none, toJson (JsonSum.one 1), toJson (JsonSum.two 1 "b")]
#eval (fromJson? (json% { "two": { "a": 1, "b": "c" } }) : Except String JsonSum)
#eval (fromJson? (json% "nope") : Except String JsonSum)
structure HasFn where (f : Nat → Nat) deriving Inhabited
deriving instance Repr for HasFn
deriving instance DecidableEq for HasFn
deriving instance BEq, Hashable for HasFn
inductive Prp : Prop | mk deriving Repr
inductive Emp deriving Repr, DecidableEq, BEq, Hashable, Ord
deriving instance Inhabited for Emp
deriving instance Nope for Enum
deriving instance Repr for Nat, DoesNotExist
inductive Poly (f : Type → Type) | mk (x : f Nat) deriving Repr
instance : Repr (Poly Option) := ⟨fun | .mk x, _ => repr x⟩
#eval (Poly.mk (some 1) : Poly Option)
inductive Uni.{u, v} (α : Type u) (β : Type v) | l (a : α) | r (b : β) deriving DecidableEq, Repr, Hashable
#eval (Uni.l 1 : Uni Nat String)
class abbrev Both (α : Type) := Repr α, BEq α
#synth Both Nat
structure Newtype where private mk :: val : Nat deriving Repr, DecidableEq
#eval Newtype.mk 3
def Aliased := Nat deriving Repr, BEq, DecidableEq, Inhabited, Add
#eval (show Aliased from (3 : Nat)) + (show Aliased from (4 : Nat))
deriving instance Mul for Aliased
deriving instance Group for Aliased
#synth DecidableEq Aliased
structure Nested where (x : List (Option (Tree Enum))) deriving Repr, BEq, DecidableEq, Hashable
#eval (⟨[some (.node .leaf .a .leaf), none]⟩ : Nested)

/-! Instances: order, priority, defaults. -/
class Pick (α : Type) where v : String
instance p1 : Pick Nat := ⟨"first"⟩
instance p2 : Pick Nat := ⟨"second"⟩
#eval (Pick.v Nat)
instance (priority := high) p3 : Pick Nat := ⟨"high"⟩
instance p4 : Pick Nat := ⟨"after high"⟩
#eval (Pick.v Nat)
attribute [-instance] p3
#eval (Pick.v Nat)
attribute [local instance 2000] p1 in
#eval (Pick.v Nat)
attribute [instance low] p4
#eval (Pick.v Nat)
section
attribute [local instance high] p2
#eval (Pick.v Nat)
end
#eval (Pick.v Nat)
open Meta in
run_cmd liftTermElabM do
  let found ← SynthInstance.getInstances (mkApp (mkConst ``Pick) (mkConst ``Nat))
  logInfo m!"{found.map (·.val)}"
class Dflt (α : Type) where make : Nat → α
@[default_instance] instance : Dflt Int := ⟨fun n => -n⟩
@[default_instance high] instance : Dflt String := ⟨toString⟩
#eval Dflt.make 3
#eval (Dflt.make 3 : Int)
@[default_instance] def notInst := 3
@[instance] def notInst2 : Nat := 3
@[instance] theorem notInst3 : 1 = 1 := rfl
instance : Pick Bool where v := "bool"; w := 1
instance named : Pick Char where
#print instPickBool

/-! Attributes in their wrong places. -/
@[ext] structure E2 where (x : Nat) (y : Nat → Nat)
#check @E2.ext
#check @E2.ext_iff
example (a b : E2) (h : a.x = b.x) (h' : a.y = b.y) : a = b := by ext i; · exact h; · rw [h']
@[ext] theorem funny (a b : Nat) : a = b → True := fun _ => trivial
@[ext] structure NoEq where (α : Type) (x : α)
#check @NoEq.ext
@[simp] def twoSteps (n : Nat) : Nat := n + 2
@[simp] theorem notEq (h : 1 = 2) : False := by contradiction
@[simp] theorem simpProp : (∀ n : Nat, n + 0 = n) ∧ True := by simp
@[simp] theorem simpVar (n : Nat) : n = n := rfl
@[simp] theorem simpLhs (n m : Nat) (h : n = m) : m = n := h.symm
@[simp] axiom simpAx (n : Nat) : twoSteps n = 5
@[simp] inductive SimpInd | a
@[simp] structure SimpStr where (x : Nat)
@[simp, irreducible] def both (n : Nat) := n + 1
example : both 1 = 2 := by simp
@[inline] theorem inlined : 1 = 1 := rfl
@[inline, noinline] def neither := 1
@[reducible, irreducible] def neither2 := 1
@[macro_inline] def mi (b : Bool) := !b
@[implemented_by Nat.succ] def impl (n : Nat) : Nat := n + 1
@[implemented_by String.length] def implBad (n : Nat) : Nat := n + 1
@[implemented_by missing] def implMissing (n : Nat) : Nat := n + 1
@[extern "c_name"] def ext' (n : Nat) : Nat := n
@[export some_name] def exported (n : Nat) : Nat := n
@[export some_name] def exported2 (n : Nat) : Nat := n
@[init] def initBad := 1
@[specialize] def spec (f : Nat → Nat) := f 1
@[specialize g] def spec2 (f : Nat → Nat) := f 1
@[deprecated twoSteps (since := "2024-01-01")] def old (n : Nat) := n
#eval old 1
@[deprecated "use nothing" (since := "2024-01-01")] theorem oldThm : 1 = 1 := rfl
example : 1 = 1 := oldThm
@[deprecated] def oldBare := 1
#check oldBare
set_option linter.deprecated false in
#check oldBare
@[nope] def unknownAttr := 1
@[simp nope] theorem badArg : 1 = 1 := rfl
@[local simp] theorem localSimp (n : Nat) : n * 1 = n := by omega
@[scoped simp] theorem scopedAtRoot (n : Nat) : n * 1 = n := by omega
namespace Sc
@[scoped simp] theorem scoped' (n : Nat) : twoSteps (n * 0) = n := by simp; sorry
end Sc
attribute [simp] doesNotExist
attribute [-simp] Nat.add_comm
attribute [-simp] twoSteps simpAx
example : twoSteps 1 = 3 := by simp
example : twoSteps 1 = 3 := by simp [twoSteps]
attribute [local simp] Nat.add_comm in
example (a b : Nat) : a + b = b + a := by simp
attribute [reducible] twoSteps
example : twoSteps 1 = 3 := by with_reducible rfl
attribute [irreducible] Nat.add
@[elab_as_elim] theorem elim {p : Nat → Prop} (n : Nat) (h : ∀ m, p m) : p n := h n
@[elab_as_elim] theorem elimBad (n : Nat) : n = n := rfl
@[congr] theorem congrBad : 1 = 1 := rfl
@[symm] theorem symmBad : 1 = 1 := rfl
@[refl] theorem reflBad (a b : Nat) (h : a = b) : a = b := h
@[grind] theorem grindBad : True := trivial
@[csimp] theorem csimpBad (n : Nat) : n = n := rfl
@[csimp] theorem csimpOk : @twoSteps = @both := sorry
@[coe] def notCoe : Nat → Int := Int.ofNat
@[norm_cast] theorem castBad : 1 = 1 := rfl
@[noncomputable] def nc := 1
@[class] structure ByAttr (α : Type) where (x : α)
instance : ByAttr Nat := ⟨1⟩
@[class] def classDef := 1
/-- Documented. -/ def documented := 1
/-- Twice. -/
@[inherit_doc documented] def inherits := 1
@[inherit_doc] def inheritsNothing := 1
@[inherit_doc documented] def inherits2 := 1
run_cmd do for n in [``documented, ``inherits, ``inherits2, ``Enum.a] do logInfo m!"{n}: {← findDocString? (← getEnv) n}"
/-! A module docstring
/-- A comment without a declaration. -/
#eval 1
/-- For an example. -/ example := 1
/-- On a namespace -/ namespace Z
