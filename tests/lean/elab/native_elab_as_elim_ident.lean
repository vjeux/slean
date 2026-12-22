-- spec 027 FR28: an `@[elab_as_elim]` constant used as a term of its own, with no arguments
-- (`⟨isEmptyElim', isEmptyElim'⟩`, from Mathlib's `Logic/Equiv/Defs.lean` `equivOfIsEmpty`), is
-- elaborated by Lean's `elabAppArgs` through `ElabElim`: the motive comes from the expected type
-- and the missing major premise becomes a binder, `fun a => isEmptyElim' a`, which the compiler
-- lifts to `eqvOfIsEmpty._redArg._lam_0`. The native elaborator declines on it, so the module's
-- declarations and IR are stock Lean's.
module

universe u v

public class IsEmpty' (α : Sort u) : Prop where
  protected false : α → False

@[elab_as_elim]
public def isEmptyElim' {α : Sort u} [IsEmpty' α] {p : α → Sort v} (a : α) : p a :=
  (IsEmpty'.false a).elim

public structure Eqv (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α

public def eqvOfIsEmpty (α : Sort u) (β : Sort v) [IsEmpty' α] [IsEmpty' β] : Eqv α β :=
  ⟨isEmptyElim', isEmptyElim'⟩

public def eqvOfIsEmpty' (α : Sort u) (β : Sort v) [IsEmpty' α] [IsEmpty' β] : Eqv α β :=
  ⟨isEmptyElim'.{u, v}, isEmptyElim'⟩
