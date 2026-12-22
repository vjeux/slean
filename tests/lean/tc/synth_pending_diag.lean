import Lean
/-!
spec 023 FR105: the native type class search keeps Lean's diagnostics.

1. A `synthPending` past `maxSynthPendingDepth` records `recordSynthPendingFailure` with
   diagnostics on: the summary names the class types as the search's metavariable context
   instantiated them (tests/elab/3313.lean's classes, under `maxSynthPendingDepth 0`; one type
   only: the summary lists several by their hashes, which the metavariables' names decide).
2. A search that meets `synthInstance.maxHeartbeats` (tests/elab_fail/tcloop.lean's loop) keeps
   the instances it tried: Meta's diagnostics counters hold both, as stock. The counts depend on
   the heartbeats (approximate in slean), so the summary is held below its threshold and only
   their presence is printed.
-/

class AddCommGroup (α : Type) extends Zero α where

class Ring (α : Type) extends Zero α, AddCommGroup α

class Module (R : Type) (M : Type) [Zero R] [Zero M] where

instance (R : Type) [Zero R] : Module R R := ⟨⟩

structure Submodule (R : Type) (M : Type) [Zero R] [Zero M] [Module R M] : Type where

class HasQuotient (A : outParam <| Type) (B : Type) where
  quotient' : B → Type

instance Submodule.hasQuotient {R : Type} {M : Type} [Ring R] [AddCommGroup M]
  [Module R M]: HasQuotient M (Submodule R M) := ⟨fun _ => M⟩

def Synonym (M : Type) [Zero M] := M

instance Synonym.zero {G : Type} [Zero G] : Zero (Synonym G) := ⟨(Zero.zero : G)⟩

instance Synonym.addCommGroup {G : Type} [AddCommGroup G] : AddCommGroup (Synonym G) :=
  { Synonym.zero with }

instance Synonym.module (M : Type) {R : Type} [Zero R] [Zero M] [Module R M] :
    Module R (Synonym M) := { }

variable (R : Type) [Ring R]

set_option maxSynthPendingDepth 0 in
set_option diagnostics true in
#synth HasQuotient (Synonym R) (Submodule R (Synonym R))

class LA (α : Type u) where
  a : Unit

class LB (α : Type u) where
  a : Unit

instance instLAOfLBArray [LB (Array α)] : LA α where
  a := ()

instance instLBOfLAArray [LA (Array α)] : LB α where
  a := ()

open Lean Meta in
set_option diagnostics true in
set_option diagnostics.threshold 100000000 in
#eval show MetaM Unit from do
  try
    discard <| synthInstance (mkApp (mkConst ``LB [Level.zero]) (mkConst ``Nat))
  catch _ => pure ()
  let c := (← get).diag.instanceCounter
  IO.println s!"LA tried: {(c.find? ``instLAOfLBArray).isSome}, LB tried: {(c.find? ``instLBOfLAArray).isSome}"
