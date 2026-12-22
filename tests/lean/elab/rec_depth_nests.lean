import Lean
/-! `maxRecDepth` bounds how deep terms nest: Lean's elaborator takes a frame of its recursion for
each term inside a term and each macro it expands, and more for what it asks about them (spec 027
FR49). How many levels of each kind of nest elaborate under a limit of 100 frames, or 50 where many
take long. -/

open Lean Meta Elab Term

def g (x : Nat) : Nat := x

def nests : List (Nat × String × Term × (Term → TermElabM Term)) := Id.run do
  let q (s : String) (t : Term) (f : Term → TermElabM Term) := (100, s, t, f)
  let slow (s : String) (t : Term) (f : Term → TermElabM Term) := (50, s, t, f)
  return [
  q "g ·" (Unhygienic.run `(3)) fun t => `(g $t),
  q "Nat.succ ·" (Unhygienic.run `(3)) fun t => `(Nat.succ $t),
  q "(·)" (Unhygienic.run `(3)) fun t => `(($t)),
  q "(· : Nat)" (Unhygienic.run `(3)) fun t => `(($t : Nat)),
  slow "1 + ·" (Unhygienic.run `(3)) fun t => `(1 + $t),
  slow "· + 1" (Unhygienic.run `(3)) fun t => `($t + 1),
  slow "(· + 1)" (Unhygienic.run `(3)) fun t => `(($t + 1)),
  q "g (· + 1)" (Unhygienic.run `(3)) fun t => `(g ($t + 1)),
  q "fun x : Nat => ·" (Unhygienic.run `(3)) fun t => `(fun x : Nat => $t),
  q "fun x : Nat => x + ·" (Unhygienic.run `(3)) fun t => `((fun x : Nat => x + $t) 1),
  slow "let x := 1; ·" (Unhygienic.run `(3)) fun t => `(let x := 1; $t),
  q "let x := · ; x" (Unhygienic.run `(3)) fun t => `(let x := $t; x),
  slow "have x := 1; ·" (Unhygienic.run `(3)) fun t => `(have x := 1; $t),
  q "True ∧ ·" (Unhygienic.run `(True)) fun t => `(True ∧ $t),
  q "True → ·" (Unhygienic.run `(True)) fun t => `(True → $t),
  q "¬ ·" (Unhygienic.run `(True)) fun t => `(¬ $t),
  q "∀ x : Nat, x = 0 ∨ ·" (Unhygienic.run `(True)) fun t => `(∀ x : Nat, x = 0 ∨ $t),
  q "∃ x : Nat, ·" (Unhygienic.run `(True)) fun t => `(∃ x : Nat, $t),
  q "if true then 1 else ·" (Unhygienic.run `(3)) fun t => `(if true then 1 else $t),
  q "(1, ·)" (Unhygienic.run `(3)) fun t => `((1, $t)),
  q "(·, 1)" (Unhygienic.run `(3)) fun t => `(($t, 1)),
  q "1 :: ·" (Unhygienic.run `([])) fun t => `(1 :: $t),
  q "[·]" (Unhygienic.run `(3)) fun t => `([$t]),
  q "some ·" (Unhygienic.run `(3)) fun t => `(some $t),
  q "(·).succ" (Unhygienic.run `((3 : Nat))) fun t => `(($t).succ),
  q "⟨trivial, ·⟩" (Unhygienic.run `(trivial)) fun t => `(And.intro trivial $t),
  q "match 1 with | _ => ·" (Unhygienic.run `(3)) fun t => `(match 1 with | _ => $t),
  q "show Nat from ·" (Unhygienic.run `(3)) fun t => `(show Nat from $t),
  q "(rfl.trans ·)" (Unhygienic.run `((rfl : 1 = 1))) fun t => `((rfl : 1 = 1).trans $t)]

/-- Whether `n` levels of the nest elaborate under the limit, neither stopped by it nor with an error
logged, from empty caches. -/
def fits (limit : Nat) (base : Term) (wrap : Term → TermElabM Term) (n : Nat) : TermElabM Bool := do
  let mut t := base
  for _ in [0:n] do t ← wrap t
  let s ← saveState
  modifyThe Meta.State fun s => { s with cache := {} }
  let ok ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxRecDepth := limit, currRecDepth := 0 }) do
      let e ← elabTerm t none
      synthesizeSyntheticMVarsNoPostponing
      discard <| instantiateMVars e
      return !(← MonadLog.hasErrors))
    fun ex => if ex.isMaxRecDepth then pure false else throw ex
  s.restore
  return ok

set_option maxHeartbeats 0 in
run_elab
  for (limit, name, base, wrap) in nests do
    let mut lo := 0
    let mut hi := 128
    while hi - lo > 1 do
      let n := (lo + hi) / 2
      if ← fits limit base wrap n then lo := n else hi := n
    logInfo m!"{name}: {lo} levels under {limit}"
