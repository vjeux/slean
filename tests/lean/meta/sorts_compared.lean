import Lean
/-!
spec 027 FR59: two sorts compared by `isDefEq`, `isExprDefEqAux`, `isLevelDefEq` and `isLevelDefEqAux`: the answer, and what
each leaves of the universe metavariables and postpones. 26 levels with each other in nine ways, 6,084 answers.
-/
open Lean Meta

/-- Whether every answer is printed. -/
def whole := false

/-- `s` with the metavariables of the program called by their names, and others without their numbers. -/
def named (us : List (Level × String)) (s : String) : String :=
  let s := us.foldl (init := s) fun s (l, n) => s.replace (toString l) n
  let ps := s.splitOn "_mvar."
  "_mvar.".intercalate (ps.head! :: ps.tail!.map fun p => (p.dropWhile Char.isDigit).toString)

run_meta do
  let u ← mkFreshLevelMVar; let v ← mkFreshLevelMVar; let w ← mkFreshLevelMVar
  let s0 ← get
  let z := Level.zero; let one := Level.succ z; let p := Level.param `p; let q := Level.param `q
  let ls := [z, one, .succ one, u, v, .succ u, .succ (.succ v), .max u v, .max u one, .max one u, .imax u v, .imax u z, .imax u one, .max p u, .max u p, .max p q, .succ (.max u v), .max (.succ u) (.succ v), .max u (.max v w), .max (.max u one) (.max v p), .imax u (.imax v w), .max u (.succ u), p, .succ p, .imax p u, .max (.succ p) v]
  let ops : List (String × (Level → Level → MetaM Bool)) := [("isDefEq", fun a b => isDefEq (.sort a) (.sort b)), ("aux", fun a b => Meta.isExprDefEqAux (.sort a) (.sort b)), ("isLevelDefEq", isLevelDefEq), ("level aux", fun a b => Meta.isLevelDefEqAux a b),
    ("in a term", fun a b => isDefEq (mkConst ``List [a]) (mkConst ``List [b])), ("full", fun a b => fullApproxDefEq <| isDefEq (.sort a) (.sort b)), ("deeper", fun a b => withNewMCtxDepth <| isDefEq (.sort a) (.sort b)), ("deeper, levels may", fun a b => withNewMCtxDepth (allowLevelAssignments := true) <| isDefEq (.sort a) (.sort b)), ("no postponing", fun a b => checkpointDefEq (mayPostpone := false) (Meta.isLevelDefEqAux a b))]
  let named := named [(u, "?u"), (v, "?v"), (w, "?w")]
  for a in ls do for b in ls do
    let mut answers := #[]
    for (o, op) in ops do
      set s0
      let r ← try pure (toString (← op a b)) catch e => pure s!"throws({(← e.toMessageData.toString).replace "\n" " "})"
      let us ← [u, v, w].mapM fun l => return toString (← instantiateLevelMVars l)
      answers := answers.push (named s!"{a} =?= {b} | {o} | {r} {us} postponed {(← getPostponed).size}")
    IO.println s!"{named s!"{a} =?= {b}"} | {answers.size} answers, {hash answers}"
    if whole then answers.forM (IO.println ·)
