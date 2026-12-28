-- spec 031 FR88, spec 027 FR43: what goes by a unification hint has the hints' state in its recording, so that it's elaborated
-- again once an edit changes them: also where only a reduction of a term without variables goes by one, by `decide` or by `whnf`.
-- (Until Dec 28, 2026 those two never tried a hint.)
import Lean
open Lean Meta

def fd (_ _ : Nat) : Int := 0
def gd (_ _ : Nat) : Int := 0
def hint : Prop := fd 1 3 = gd 1 3
attribute [irreducible] fd gd
axiom same : (fd 1 3 ≤ (0 : Int)) = (gd 1 3 ≤ (0 : Int))
noncomputable abbrev T : Nat := (Eq.rec (motive := fun _ _ => Nat × Nat) (7, 7) same : Nat × Nat).1

-- reads: no state of Lean.Meta.unificationHintExtension
#check T

-- reads: state of Lean.Meta.unificationHintExtension
run_meta do
  withTransparency .all (addUnificationHint ``hint .global)
  discard <| whnf (mkConst ``T)

-- reads: state of Lean.Meta.unificationHintExtension
#check (by decide : T = 7)

-- reads: state of Lean.Meta.unificationHintExtension
#check (by decide : T ≤ 8)

-- reads: state of Lean.Meta.unificationHintExtension
run_meta logInfo m!"{← whnf (mkConst ``T)}"
