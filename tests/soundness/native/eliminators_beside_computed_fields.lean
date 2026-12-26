-- by-definition: where a computed field stands in an object, and what an eliminator takes out of it
import Lean
import Lake.Util.Version
/-! The eliminators of a type with computed fields (`T.ctorElim`, `T.c.elim`) take a value apart whose object has the computed fields,
too. Each value here is one that the kernel computes as well. -/

/-- The computed field is an object, before the others. -/
inductive Tree (α : Type) where
  | leaf (n : Nat)
  | node (a : α) (l r : Tree α)
with
  @[computed_field] size : (α : Type) → Tree α → Nat
    | _, .leaf _ => 1
    | _, .node _ l r => l.size + r.size

@[noinline] def ofTree {β : Type} (i : Nat) (t : Tree Nat) (h : i = t.ctorIdx) (k : @Tree.ctorElimType Nat (fun _ => β) i) : β :=
  Tree.ctorElim (motive := fun _ => β) i t h k

/-- An eliminator that's handed on. -/
@[noinline] def pass (f : (t : Tree Nat) → t.ctorIdx = 0 → (Nat → Nat) → Nat) (t : Tree Nat) (h : t.ctorIdx = 0) : Nat := f t h (· + 1)

def tree : Tree Nat := .node 7 (.leaf 1) (.leaf 2)

def ofTrees : List Nat :=
  [ofTree 0 (.leaf 7) rfl (PULift.up fun n => n),
   ofTree 1 tree rfl (PULift.up fun a l r => 100 * a + 10 * l.size + r.size),
   Tree.leaf.elim (α := Nat) (motive := fun _ => Nat) (.leaf 7) rfl id,
   Tree.node.elim (motive := fun _ => Nat) tree rfl (fun a l r => a + l.size + r.size),
   pass (fun t h k => @Tree.leaf.elim Nat (fun _ => Nat) t h k) (.leaf 7) rfl]

theorem ofTrees_eq : ofTrees = [7, 711, 7, 9, 8] := by decide +kernel
theorem ofTrees_eq' : ofTrees = [7, 711, 7, 9, 8] := by native_decide

/-- Two computed fields, one of them a small number beside others, and a constructor that has none. -/
inductive Mixed where
  | many (x : UInt8) (y : UInt64) (z : Nat)
  | one (x : Bool)
  | none
with
  @[computed_field] wide : Mixed → UInt32
    | .many x _ _ => x.toUInt32 + 1
    | .one x => if x then 3 else 4
    | .none => 5
  @[computed_field] text : Mixed → String
    | .many _ y z => s!"{y} {z}"
    | .one x => s!"{x}"
    | .none => "none"

@[noinline] def ofMixed {β : Type} (i : Nat) (t : Mixed) (h : i = t.ctorIdx) (k : @Mixed.ctorElimType (fun _ => β) i) : β :=
  Mixed.ctorElim (motive := fun _ => β) i t h k

def ofMixeds : List (Nat × Nat × Nat) :=
  [ofMixed 0 (.many 1 2 3) rfl (PULift.up fun x y z => (x.toNat, y.toNat, z)),
   ofMixed 1 (.one true) rfl (PULift.up fun x => (x.toNat, 0, 0)),
   ofMixed 2 .none rfl (PULift.up (9, 9, 9)),
   Mixed.many.elim (motive := fun _ => Nat × Nat × Nat) (.many 4 5 6) rfl (fun x y z => (x.toNat, y.toNat, z))]

theorem ofMixeds_eq : ofMixeds = [(1, 2, 3), (1, 0, 0), (9, 9, 9), (4, 5, 6)] := by rfl
theorem ofMixeds_eq' : ofMixeds = [(1, 2, 3), (1, 0, 0), (9, 9, 9), (4, 5, 6)] := by native_decide

/-- The computed field comes behind the others in the object: it's a number, and they are objects. -/
inductive Behind where
  | two (x : Nat) (y : List Nat)
  | word (x : UInt64)
with
  @[computed_field] hash : Behind → UInt64
    | .two x _ => x.toUInt64
    | .word x => x + 1

@[noinline] def ofBehind {β : Type} (i : Nat) (t : Behind) (h : i = t.ctorIdx) (k : @Behind.ctorElimType (fun _ => β) i) : β :=
  Behind.ctorElim (motive := fun _ => β) i t h k

def ofBehinds : List Nat :=
  [ofBehind 0 (.two 1 [2, 3]) rfl (PULift.up fun x y => y.foldl (· * 10 + ·) x), ofBehind 1 (.word 41) rfl (PULift.up fun x => x.toNat)]

theorem ofBehinds_eq : ofBehinds = [123, 41] := by rfl
theorem ofBehinds_eq' : ofBehinds = [123, 41] := by native_decide

/-- Small numbers alone. Their places count from behind the objects and the words, so that a computed field which is one of these moves
them all, and each keeps its number. -/
inductive Byte where
  | one (x : UInt8)
  | many (x : UInt64) (y : UInt8)
  | none
with
  @[computed_field] text : Byte → String
    | .one x => s!"{x} abcdefg"
    | .many x _ => s!"{x}"
    | .none => "none"
/-- The same with a word that is a computed field. -/
inductive Word where
  | float (x : Float)
  | number (x : UInt64)
with
  @[computed_field] twice : Word → USize
    | .float _ => 5
    | .number x => x.toUSize + 5
/-- A word behind an object. -/
inductive Behind2 where
  | word (x : USize) (y : UInt8)
  | none
with
  @[computed_field] text : Behind2 → String
    | .word x _ => s!"{x} abcdefg"
    | .none => "none"

/-- An eliminator that nothing knows when the code around it is made. -/
@[noinline, nospecialize] def callByte (f : (i : Nat) → (t : Byte) → i = t.ctorIdx → Byte.ctorElimType (motive := fun _ => Nat) i → Nat)
    (i : Nat) (t : Byte) (h : i = t.ctorIdx) (k : Byte.ctorElimType (motive := fun _ => Nat) i) : Nat := f i t h k
@[noinline, nospecialize] def callWord (f : (i : Nat) → (t : Word) → i = t.ctorIdx → Word.ctorElimType (motive := fun _ => Nat) i → Nat)
    (i : Nat) (t : Word) (h : i = t.ctorIdx) (k : Word.ctorElimType (motive := fun _ => Nat) i) : Nat := f i t h k
@[noinline, nospecialize] def callBehind2
    (f : (i : Nat) → (t : Behind2) → i = t.ctorIdx → Behind2.ctorElimType (motive := fun _ => Nat) i → Nat)
    (i : Nat) (t : Behind2) (h : i = t.ctorIdx) (k : Behind2.ctorElimType (motive := fun _ => Nat) i) : Nat := f i t h k

def ofBytes : List Nat :=
  [callByte (@Byte.ctorElim (fun _ => Nat)) 0 (.one 200) rfl (PULift.up fun x => x.toNat),
   callByte (@Byte.ctorElim (fun _ => Nat)) 1 (.many (2 ^ 40) 7) rfl (PULift.up fun x y => 10 * x.toNat + y.toNat)]
def ofWords : List Nat :=
  [callWord (@Word.ctorElim (fun _ => Nat)) 0 (.float 77) rfl (PULift.up fun x => x.toUInt64.toNat),
   callWord (@Word.ctorElim (fun _ => Nat)) 1 (.number 782) rfl (PULift.up fun x => x.toNat),
   callBehind2 (@Behind2.ctorElim (fun _ => Nat)) 0 (.word 31 8) rfl (PULift.up fun x y => 10 * x.toNat + y.toNat)]

theorem ofBytes_eq : ofBytes = [200, 10995116277767] := by decide
theorem ofBytes_eq' : ofBytes = [200, 10995116277767] := by native_decide
theorem ofWords_eq' : ofWords = [77, 782, 318] := by native_decide

/-- All that the constructors hold is proofs. -/
inductive Order (a b : Nat) where
  | lt (h : a < b)
  | eq (h : a = b)
  | gt (h : b < a)
with
  @[computed_field] sign : (a b : Nat) → Order a b → Nat
    | _, _, .lt _ => 1
    | _, _, .eq _ => 0
    | _, _, .gt _ => 2

@[noinline] def ofOrder (i : Nat) (o : Order 2 1) (h : i = o.ctorIdx) (k : @Order.ctorElimType 2 1 (fun _ => Nat) i) : Nat :=
  Order.ctorElim (motive := fun _ => Nat) i o h k

def ofOrders : List Nat :=
  let o : Order 2 1 := .gt (by decide)
  [ofOrder 2 o rfl (PULift.up fun _ => 7), Order.gt.elim (motive := fun _ => Nat) o rfl (fun _ => 8), o.ctorIdx, o.sign]

theorem ofOrders_eq : ofOrders = [7, 8, 2, 2] := by rfl
theorem ofOrders_eq' : ofOrders = [7, 8, 2, 2] := by native_decide

-- two types in one block, one of them without a computed field
mutual
inductive Even where
  | zero
  | succ (n : Nat) (o : Odd)
with
  @[computed_field] twice : Even → Nat
    | .zero => 0
    | .succ n _ => 2 * n
inductive Odd where
  | one (n : Nat)
  | succ (n : Nat) (e : Even)
end

@[noinline] def ofEven (i : Nat) (t : Even) (h : i = t.ctorIdx) (k : @Even.ctorElimType (fun _ => Nat) i) : Nat :=
  Even.ctorElim (motive_1 := fun _ => Nat) i t h k
@[noinline] def ofOdd (i : Nat) (t : Odd) (h : i = t.ctorIdx) (k : @Odd.ctorElimType (fun _ => Nat) i) : Nat :=
  Odd.ctorElim (motive_2 := fun _ => Nat) i t h k

def ofBoth : List Nat :=
  [ofEven 1 (.succ 5 (.one 6)) rfl (PULift.up fun n o => 10 * n + ofOdd o.ctorIdx o rfl
     (match o with | .one _ => PULift.up (· + 1) | .succ _ _ => PULift.up fun n _ => n)),
   ofOdd 1 (.succ 8 .zero) rfl (PULift.up fun n e => n + e.twice)]

theorem ofBoth_eq : ofBoth = [57, 8] := by rfl
theorem ofBoth_eq' : ofBoth = [57, 8] := by native_decide

open Lean Elab Term in
/-- What `t` comes to while the term is elaborated. -/
elab "now% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let n ← unsafe Meta.evalExpr Nat (mkConst ``Nat) (← instantiateMVars e)
  return mkNatLit n

/-- Code runs while the computed field is worked out, when the type's values have none. -/
inductive Early where
  | a (n : Nat)
  | b (l r : Early)
with
  @[computed_field] size : Early → Nat
    | .a n => n + now% (Early.ctorElim (motive := fun _ => Nat) 0 (.a 3) rfl (PULift.up fun n => n))
    | .b l r =>
      have : Early.a.elim (motive := fun _ => Nat) (.a 3) rfl (fun n => n) = 3 := by native_decide
      l.size + r.size + now% (Early.a.elim (motive := fun _ => Nat) (.a 4) rfl id)

@[noinline] def ofEarly (i : Nat) (t : Early) (h : i = t.ctorIdx) (k : @Early.ctorElimType (fun _ => Nat) i) : Nat :=
  Early.ctorElim (motive := fun _ => Nat) i t h k

def ofEarlys : List Nat :=
  [ofEarly 0 (.a 5) rfl (PULift.up id), ofEarly 1 (.b (.a 5) (.a 2)) rfl (PULift.up fun l r => 100 * l.size + r.size),
   (Early.b (.a 5) (.a 2)).size]

theorem ofEarlys_eq : ofEarlys = [5, 805, 17] := by rfl
theorem ofEarlys_eq' : ofEarlys = [5, 805, 17] := by native_decide

/-- Types of Lean's own library. -/
@[noinline] def ofExpr {β : Type} (i : Nat) (e : Lean.Expr) (h : i = e.ctorIdx) (k : @Lean.Expr.ctorElimType (fun _ => β) i) : β :=
  Lean.Expr.ctorElim (motive := fun _ => β) i e h k
@[noinline] def ofVersion (i : Nat) (v : Lake.ToolchainVer) (h : i = v.ctorIdx) (k : @Lake.ToolchainVer.ctorElimType (fun _ => String) i) :
    String :=
  Lake.ToolchainVer.ctorElim (motive := fun _ => String) i v h k

def ofExprs : List Nat :=
  let e (x : Bool) : Lean.Expr := .letE `x (.sort .zero) (.sort .zero) (.bvar 49) x
  let l (b : Lean.BinderInfo) : Lean.Expr := .lam `x (.sort .zero) (.bvar 0) b
  [ofExpr 8 (e false) rfl (PULift.up fun _ _ _ _ x => x.toNat), ofExpr 8 (e true) rfl (PULift.up fun _ _ _ _ x => x.toNat),
   Lean.Expr.letE.elim (motive := fun _ => Nat) (e false) rfl (fun _ _ _ _ x => x.toNat),
   ofExpr 6 (l .instImplicit) rfl (PULift.up fun _ _ _ b => b.ctorIdx), ofExpr 0 (.bvar 5) rfl (PULift.up id)]

theorem ofExprs_eq : ofExprs = [0, 1, 0, 3, 5] := by rfl
theorem ofExprs_eq' : ofExprs = [0, 1, 0, 3, 5] := by native_decide

def ofVersions : List String :=
  [ofVersion 3 (.other "mine") rfl (PULift.up id), ofVersion 2 (.pr 5) rfl (PULift.up fun n => toString n)]

theorem ofVersions_eq : ofVersions = ["mine", "5"] := by native_decide

#print axioms ofTrees_eq
#print axioms ofMixeds_eq
#print axioms ofBehinds_eq
#print axioms ofBytes_eq
#print axioms ofOrders_eq
#print axioms ofBoth_eq
#print axioms ofEarlys_eq
#print axioms ofExprs_eq

def main : IO Unit := do
  IO.println ofTrees
  IO.println ofMixeds
  IO.println ofBehinds
  IO.println ofBytes
  IO.println ofWords
  IO.println ofOrders
  IO.println ofBoth
  IO.println ofEarlys
  IO.println ofExprs
  IO.println ofVersions

#eval main
