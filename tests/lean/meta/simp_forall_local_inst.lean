import Lean

/-!
Regression test for:
- spec 027 FR27: native `simp` telescopes (`open_binder`, `dsimp_visit`, `simp_congr_hyp`,
  `contextual`) register class-typed binders in `ArenaCtx::local_instances` so foreign
  simprocs / dischargers / `post` methods under `∀ [C α], ...` see them.
- spec 023 FR114: class-typed `let`/`have` bindings are local instances in the body, and a trailing
  `autoParam`/`optParam` can be omitted.
-/

class Tag (α : Type) where
  val : Nat

def useTag (α : Type) [Tag α] : Nat := Tag.val (α := α)

opaque marker (α : Type) : Nat

axiom marker_eq (α : Type) [Tag α] : marker α = Tag.val (α := α)

-- 1. Foreign simproc running under `∀ (α : Type) [Tag α], ...` must see `[Tag α]` in local
-- instances even though `marker α` carries no `Tag α` argument of its own.
open Lean Meta Simp in
simproc_decl rewriteMarker (marker _) := fun e => do
  let #[α] := e.getAppArgs | return .continue
  let inst ← synthInstance (mkApp (mkConst ``Tag) α)
  let rhs := mkApp2 (mkConst ``Tag.val) α inst
  let pf := mkApp2 (mkConst ``marker_eq) α inst
  return .done { expr := rhs, proof? := some pf }

example : ∀ (α : Type) [Tag α], marker α = Tag.val (α := α) := by
  simp [rewriteMarker]

-- 2. Class-typed `let` and `have` register local instances visible to the body.
def letLocalInst (α : Type) (n : Nat) : Nat :=
  let _ : Tag α := ⟨n⟩
  useTag α

def haveLocalInst (α : Type) (n : Nat) : Nat :=
  have : Tag α := ⟨n⟩
  useTag α

#guard letLocalInst Bool 7 == 7
#guard haveLocalInst Bool 9 == 9

-- 3. Omitted `autoParam` with an earlier `fun` argument needing expected-type propagation.
def withAuto {α : Type} {f : α → Nat}
    (_h : ∀ {x : α}, f x = f x)
    (_hp : True := by trivial) : Nat → Nat := fun n => n

def testAuto : Nat → Nat :=
  withAuto (f := fun b : Bool => if b then 1 else 0) fun {x} => rfl

#guard testAuto 42 == 42
