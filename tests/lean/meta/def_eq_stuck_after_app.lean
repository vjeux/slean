/-! Two applications that fail to unify and are stuck on a metavariable, in an instance search: up to
Lean v4.34.1 the search is stuck at once; from v4.35.0 on, unfolding a class projection
(`isDefEqProjInst`) is tried first, and `h b` elaborates. From Lean's own
`tests/elab/isDefEqProjInstWithMVar.lean`. -/

class K (α : Type) extends Mul α where
class Op (α : Type) where
  f : α → α → α

@[reducible] def opStar (α : Type) [K α] : Op α := ⟨fun x y => x * y⟩
@[reducible] def opMul (α : Type) [K α] : Op α := ⟨fun x y => Mul.mul x y⟩

structure T (α : Type) (k : K α) [Op α] where
  val : α

class Sem (X : Type)
instance instSem (α : Type) (k : K α) : Sem (@T α k (@opMul α k)) := ⟨⟩

structure Box (α : Type) (k : K α)
structure Hom (α : Type) (k : K α) where run : Box α k → Nat

instance instCoeFunHom (α : Type) (k : K α) [Sem (@T α k (@opStar α k))] :
    CoeFun (Hom α k) (fun _ => Box α k → Nat) := ⟨Hom.run⟩

def h {α : Type} {k : K α} : Hom α k := ⟨fun _ => 0⟩

@[reducible] def kNat : K Nat where
  mul a _ := a

example (b : Box Nat kNat) : Nat := h b
