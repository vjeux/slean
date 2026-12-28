import Lean
import Std.Tactic.BVDecide
/-! What `oracle goal-fuzz` makes its goals about, and how it asks (spec 027 FR72). -/
open Lean Elab Command Lean.Grind
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000
set_option exponentiation.threshold 64
set_option pp.universes true
set_option pp.proofs true

/-- What Lean says of the theorem `t`, how many names it took, and each constant that it leaves, in one line. Nothing of it stays: every goal begins with
the same names. -/
elab "goal " n:num t:command : command => do
  let before ← get
  set { before with messages := {} }
  elabCommand t
  let after ← get
  let said ← after.messages.toList.mapM (·.data.toString)
  let took := (after.ngen.idx - before.ngen.idx, after.nextMacroScope - before.nextMacroScope)
  let made : Array (Name × ConstantInfo) := after.env.constants.map₂.foldl (init := #[]) fun all name c =>
    if before.env.contains name then all else all.push (name, c)
  let made ← liftTermElabM <| (made.qsort (·.1.lt ·.1)).toList.mapM fun (name, c) => do
    -- (`omega`'s proof is another one on purpose where it looks up an atom past the tenth, DIFFERENCES.md: what it proves is compared.)
    let value := (c.value? (allowOpaque := true)).filter (!·.getUsedConstants.contains ``Omega.LinearCombo.coordinate_eval)
    -- (The proof that `bv_decide`'s solver writes, a text, is another one where the solver sorts what counts as equal: whose sort it is, is the C++
    -- library's to say, spec 028 DEC-9. That the text is there is compared, and all that's proved with it. Its name: digits and underscores behind.)
    let isCertificate := match name.toString.splitOn "_cert_def_" with
      | [_, behind] => !behind.isEmpty && behind.all fun c => c.isDigit || c == '_'
      | _ => false
    let value := value.map fun v => if isCertificate && v.isStringLit then mkStrLit "a certificate" else v
    let says ← value.mapM fun v => (Meta.ppExpr v : MetaM Format)
    return s!"{name} : {← Meta.ppExpr c.type} := {says} {(c.type.hash, value.map (·.hash))}"
  set before
  let question := s!"{n.getNat}: {" ".intercalate ((t.raw.reprint.getD "").trimAscii.toString.splitOn "\n")}"
  if said.any fun m => (m.splitOn "maximum number of heartbeats").length > 1 then
    IO.println s!"{question} comes to the limit of heartbeats"
  else
    let answer := " ⏎ ".intercalate ((said ++ made).flatMap (·.splitOn "\n"))
    IO.println s!"{question} says {answer.take 2000} ({answer.length} characters, {hash answer}, {took} names)"

-- numbers, lists and the rest, with functions, predicates and facts about them
def f (n : Nat) : Nat := if n < 5 then n + 1 else 2 * n
theorem f_def (n : Nat) : f n = if n < 5 then n + 1 else 2 * n := rfl
theorem f_mono (n : Nat) : n ≤ f n := by unfold f; split <;> omega
theorem f_f (n : Nat) (h : 5 ≤ n) : f (f n) = 4 * n := by unfold f; split <;> split <;> omega
def shift : Nat → Nat → Nat | 0, k => k | n + 1, k => shift n (k + 1)
inductive Ev : Nat → Prop | zero : Ev 0 | two : Ev n → Ev (n + 2)
theorem ev_two : Ev n → Ev (n + 2) := .two
inductive R : Nat → Nat → Prop | refl a : R a a | step : R a b → R a (b + 1)
theorem R_le : R a b → a ≤ b := by intro h; induction h <;> omega
theorem q_all (q : Nat → Prop) (h : ∀ k, q k → q (k + 1)) (h0 : q 0) (n : Nat) : q n := by induction n <;> simp_all
structure S where
  k : Nat
  b : Bool

-- Classes with a universe that nothing else fixes: what `grind` finds of them has a level that's known by comparison alone.
class LO.{u} (α : Type) where
  dummy : PUnit.{u+1}
class SL (α : Type) where
  sup : α → α → α
instance LO.toSL.{u} {α : Type} [LO.{u} α] : SL α where
  sup a _ := a
instance iLO.{u} : LO.{u} Int where dummy := .unit
instance nLO.{u} : LO.{u} Nat where dummy := .unit
@[irreducible] def abs {α : Type} [SL α] (a : α) : α := a
@[irreducible] def two {α : Type} [SL α] (a b : α) : α := SL.sup a b
def size {α : Type} [SL α] (_ : α) : Nat := 3
macro "A0 " x:term:max : term => `(@abs _ (@LO.toSL.{0} _ inferInstance) $x)
macro "A1 " x:term:max : term => `(@abs _ (@LO.toSL.{1} _ inferInstance) $x)
macro "A2 " x:term:max y:term:max : term => `(@two _ (@LO.toSL.{2} _ inferInstance) $x $y)
macro "SZ " x:term:max : term => `(@size _ (@LO.toSL.{0} _ inferInstance) $x)
/-- A type whose ring and order come by such a class themselves. -/
class LR.{u} (α : Type) extends CommRing α, LE α, LT α, Std.LawfulOrderLT α, Std.IsLinearOrder α, OrderedRing α where
  dummy2 : PUnit.{u+1}
instance LR.toLO.{u} {α : Type} [LR.{u} α] : LO.{u} α where dummy := .unit
class Op.{u} (α : Type) where
  op : α → α → α
  e : α
  inv : α → α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left : ∀ a, op e a = a
  right : ∀ a, op a e = a
  inv_op : ∀ a, op (inv a) a = e
  dummy3 : PUnit.{u+1}
macro:70 a:term:70 " ⋆ " b:term:71 : term => `(Op.op.{0} $a $b)
instance Op.i1.{u} [Op.{u} α] : Std.Associative (α := α) Op.op.{u} := ⟨Op.assoc⟩
instance Op.i2.{u} [Op.{u} α] : Std.LawfulIdentity (α := α) Op.op.{u} Op.e.{u} := { left_id := Op.left, right_id := Op.right }
attribute [simp] Op.left Op.right Op.inv_op

variable (P Q : Prop) (a b c n m : Nat) (i j k : Int) (x y z : List Nat) (u v w : Bool) (o : Option Nat) (s : S) (p : Nat × Nat)
variable (s1 s2 : BitVec 8) (q r : Nat → Prop) (PP : (Nat → Prop) → Prop) (QQ : (Nat → Prop) → Nat → Prop) (g : Nat → Nat)
variable (n1 n2 : Fin 5) (b1 b2 : UInt8) (V : (n : Nat) → Fin (n + 1)) (W : (n : Nat) → Fin (n + 1) → Nat)
variable (G : (Nat → Nat) → Nat) (gi : Int → Int) (pr : Int → Prop)
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] [LO.{0} α] (d1 d2 d3 : α)
variable {β : Type} [CommRing β] [LO.{0} β] (r1 r2 r3 : β)
variable {γ : Type} [LE γ] [LT γ] [Std.LawfulOrderLT γ] [Std.IsPreorder γ] [LO.{0} γ] (o1 o2 o3 : γ)
variable {δ : Type} [Op.{0} δ] [LO.{0} δ] (e1 e2 e3 : δ)
variable {ε : Type} [LR.{0} ε] (w1 w2 w3 : ε)
