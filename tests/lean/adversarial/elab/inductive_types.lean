import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): inductive types. What each declaration makes (its
universe, which arguments are parameters, `rec`'s motive and rules, the auxiliary `casesOn`, `recOn`,
`below`, `noConfusion`, `ctorIdx`, `sizeOf` and injectivity theorems) and what is refused: positivity, universe
checks, nested and mutual groups, indices found automatically, promotion of indices to parameters,
large elimination, `structure`-likes, computed fields, `unsafe` ones, names that clash.
-/
open Lean Meta Elab Command
set_option pp.funBinderTypes true

/-- What the environment holds of an inductive type and all made with it. -/
elab "#made " n:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload n
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | throwError "no inductive type"
  logInfo m!"{n} : {i.type}, {i.numParams} parameters, {i.numIndices} indices, all {i.all}, nested {i.numNested}, recursive {i.isRec}, reflexive {i.isReflexive}, unsafe {i.isUnsafe}"
  for c in i.ctors do
    let some (.ctorInfo c) := env.find? c | continue
    logInfo m!"{c.name} : {c.type}, {c.numFields} fields"
  let some (.recInfo r) := env.find? (mkRecName n) | throwError "no recursor"
  logInfo m!"{r.name}.{r.levelParams} : {r.type}, motives {r.numMotives}, minors {r.numMinors}, k {r.k}"
  let mut names := #[]
  for s in ["recOn", "casesOn", "below", "brecOn", "noConfusionType", "noConfusion", "ctorIdx", "ctorElim", "sizeOf_spec", "ndrec", "ndrecOn", "toCtorIdx", "binductionOn", "ibelow"] do
    if env.contains (.str n s) then names := names.push s
  for c in i.ctors do
    for s in ["sizeOf_spec", "injEq", "inj", "noConfusion", "elim", "hinj"] do
      if env.contains (.str c s) then names := names.push s!"{c.getString!}.{s}"
  logInfo m!"{names}"

inductive Empty' : Type
#made Empty'
inductive One : Prop | mk
#made One
inductive Two : Prop | l | r
#made Two
inductive And' (p q : Prop) : Prop | mk (hp : p) (hq : q)
#made And'
inductive Ex (p : α → Prop) : Prop | mk (x : α) (h : p x)
#made Ex
inductive Eq' : α → α → Prop | refl (a : α) : Eq' a a
#made Eq'
inductive Acc' (r : α → α → Prop) : α → Prop | intro (x : α) (h : ∀ y, r y x → Acc' r y) : Acc' r x
#made Acc'
inductive Vec (α : Type u) : Nat → Type u | nil : Vec α 0 | cons {n} (x : α) (v : Vec α n) : Vec α (n + 1)
#made Vec
inductive Promoted : Type → Nat → Type 1 | a (α : Type) (n : Nat) (x : α) : Promoted α n
#made Promoted
inductive NotPromoted : Type → Nat → Type 1 | a (α : Type) (n : Nat) : NotPromoted α (n + 1) | b (α : Type) : NotPromoted (List α) 0
#made NotPromoted
set_option inductive.autoPromoteIndices false in
inductive NoPromotion : Type → Nat → Type 1 | a (α : Type) (n : Nat) (x : α) : NoPromotion α n
#made NoPromotion
inductive Rose (α : Type u) | node (x : α) (cs : List (Rose α))
#made Rose
#check @Rose.rec_1
inductive Deep | mk (x : Option (List (Deep × Nat))) (f : Nat → Array Deep)
#made Deep
#check @Deep.rec_3
mutual
inductive A (α : Type) : Type | a (n : α) (b : B α) | stop
inductive B (α : Type) : Type | b (a : A α) (c : List (B α))
end
#made A
#made B
inductive Fn | mk (f : Nat → Fn) (g : Bool → Nat → Fn)
#made Fn
inductive W (α : Type u) (β : α → Type v) | sup (a : α) (f : β a → W α β)
#made W
inductive Auto | a (h : Vec α n) | b (x : β)
#made Auto
inductive Defaults (n : Nat := 3) | mk (m : Nat := n)
#made Defaults
#check (Defaults.mk : Defaults)
inductive Big : Type 3 | mk (α : Type 2)
#made Big
inductive Poly.{u, v} (α : Type u) (β : Type v) : Type (max u v) | l (a : α) | r (b : β)
#made Poly
inductive Resulting (α : Sort u) | mk (a : α)
#made Resulting
inductive PropArg (h : 1 = 1) : Prop | mk (n : Nat) : PropArg h
#made PropArg
inductive Sub : Nat → Prop | mk (n : Nat) (h : n > 0) : Sub n
#made Sub
example (h : Sub n) : n > 0 := by cases h; assumption
example (h : Sub 0) : False := by cases h; contradiction
inductive Many | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 deriving DecidableEq, Repr, Inhabited, Hashable, Ord
#made Many
#eval (Many.c3, Many.c10.ctorIdx, compare Many.c2 Many.c9, (default : Many), decide (Many.c1 = Many.c2))

/-! Refused. -/
inductive Neg | mk (f : Neg → Nat)
inductive Neg2 | mk (f : (Neg2 → Nat) → Nat)
inductive NestedNeg | mk (x : Nat → List NestedNeg) (f : List NestedNeg → Nat)
inductive NestedVar (f : Type → Type) | mk (x : f (NestedVar f))
inductive NestedIndex : Nat → Type | mk (n : Nat) (x : Vec (NestedIndex n) n) : NestedIndex n
inductive NestedBound | mk (n : Nat) (x : Vec NestedBound n)
#made NestedBound
inductive NestedLocal | mk (α : Type) (x : α → NestedLocal) : NestedLocal
inductive TooSmall : Type | mk (α : Type)
inductive TooSmall2 (α : Type 2) : Type 1 | mk (a : α)
inductive MaybeProp (α : Type) : Sort u | mk (a : α)
inductive WrongResult : Type | mk : Nat
inductive WrongResult2 (α : Type) : Type | mk : WrongResult2 Nat
inductive NotAType : Nat | mk
inductive NotAType2 : Nat → Nat | mk
inductive Twice : Type | a | a
inductive Clash : Type | rec
inductive Clash2 : Type | casesOn (n : Nat)
inductive UsesSelf : (n : UsesSelf) → Type | mk
mutual
inductive M1 : Type | mk (x : M2)
inductive M2 : Type 1 | mk (x : M1)
end
mutual
inductive N1 (α : Type) : Type | mk (x : N2 α)
inductive N2 (β : Type) : Type | mk (x : N1 β)
end
mutual
inductive P1 (α : Type) : Type | mk (x : P2 α 3)
inductive P2 (β : Type) (n : Nat) : Type | mk (x : P1 β)
end
unsafe inductive Unsafe | mk (f : Unsafe → Nat)
#made Unsafe
def usesUnsafe : Unsafe → Nat := fun _ => 0
inductive Hole | mk (x : _)
inductive Sorried | mk (x : sorry)
inductive Missing | mk (x : DoesNotExist)
inductive WithVar (n : Nat) | mk (h : n = m)
#made WithVar

/-! Computed fields, and what is proved of them. -/
inductive Exp | var (i : Nat) | app (f a : Exp)
with
  @[computed_field] hash : Exp → UInt64 | .var i => i.toUInt64 + 1000 | .app f a => mixHash f.hash a.hash
  @[computed_field] size : Exp → Nat | .var _ => 1 | .app f a => f.size + a.size + 1
#made Exp
#eval ((Exp.var 3).app (.var 4)).hash
#eval ((Exp.var 3).app (.var 4)).size
example : ((Exp.var 3).app (.var 4)).size = 3 := rfl
#print axioms Exp.hash
example (a b c d : Exp) (h : a.app b = c.app d) : a = c := by cases h; rfl

/-! What eliminates where. -/
def toType (h : Two) : Nat := match h with | .l => 0 | .r => 1
def toType1 (h : One) : Nat := match h with | .mk => 0
def fromAnd (h : And' p q) : Nat := match h with | .mk _ _ => 0
def fromEx (h : Ex p) : α := match h with | .mk x _ => x
def fromEq (h : Eq' a b) (x : Fin a) : Fin b := match h, x with | .refl _, x => x
def fromAcc (h : Acc' r x) : Nat := match h with | .intro _ _ => 0
def fromSub (h : Sub n) : Nat := match h with | .mk _ _ => n
theorem Vec.cases' (v : Vec α 0) : v = .nil := by cases v; rfl
theorem Vec.inj' (h : Vec.cons a v = Vec.cons b w) : a = b ∧ v = w := by injection h with _ h₁ h₂; exact ⟨h₁, h₂⟩
theorem Vec.inj'' (h : HEq (Vec.cons a v) (Vec.cons b w)) : HEq v w := by cases h; rfl
theorem Rose.ne (x : α) (t : Rose α) (h : t = .node x [t]) : False := by have := congrArg sizeOf h; simp at this; omega
#check @Rose.node.injEq
#check @Rose.node.sizeOf_spec
#check @Deep.mk.sizeOf_spec
#check @A.a.sizeOf_spec
#check @Vec.noConfusion
#check @Vec.cons.noConfusion
example (h : Vec.cons 1 v = Vec.cons 2 w) : False := by cases h
example (h : Vec.cons 1 v = Vec.cons 2 w) : False := nomatch h
example : Rose.node 1 [] ≠ Rose.node 2 [] := by decide
example : Rose.node 1 [] ≠ Rose.node 2 [] := by simp
example : (Rose.node 1 []) = (Rose.node 1 []) := by rfl
