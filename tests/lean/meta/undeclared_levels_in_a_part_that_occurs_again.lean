import Lean
/-! A universe metavariable that nobody declares, in a part that a level has several times (spec 001 FR5, spec 027 FR55). `hasAssignableLevelMVar`
panics each time that it comes there. The walk works out once what it asks of a part, but not of such a one. How often it's said is stock Lean's. -/
open Lean Meta

def nowhere : Level := .mvar ⟨`nowhere⟩

/-- `mkAppM` with a term at `u` asks whether something in its answer can still be assigned. -/
def ask (u : Level) : MetaM Unit :=
  withNewMCtxDepth do discard <| mkAppM ``id #[.const ``PUnit.unit [u]]

/-- Three times in the next. -/
def thrice (u : Level) : Level := .max u (.imax (.param `q) (.succ u))

run_meta do
  let p := Level.max nowhere (.param `p)
  let q := Level.max p (.succ p)
  ask (.max q (.succ q))
run_meta ask (thrice (thrice nowhere))
run_meta ask (thrice (thrice (thrice (.max (.param `p) nowhere))))
-- Beside one that's declared, at a depth before, and one that ends the walk.
run_meta do
  let old ← mkFreshLevelMVar
  ask (thrice (thrice (.max old nowhere)))
  ask (thrice (.max (thrice old) (thrice (.max nowhere old))))
  withNewMCtxDepth do
    let new ← mkFreshLevelMVar
    let u := thrice (.max nowhere new)
    discard <| mkAppM ``id #[.const ``PUnit.unit [.max u u]]
-- One without: said by nobody.
run_meta do
  let old ← mkFreshLevelMVar
  ask (thrice (thrice old))
