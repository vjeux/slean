import Lean
/-! `maxRecDepth` bounds how deep terms nest (spec 027 FR49): rec_depth_nests.lean's question for
dot notation (`x.f`, `x.1`, `e |>.f`), `.id`, and operators in a section with a variable. Lean's
elaborator takes a term's fields apart without a frame of its recursion, and one for the term they
start from. How many levels of each kind of nest elaborate under a limit of 100 frames, or 50 where
many take long; 127 is the most tried. -/

open Lean Meta Elab Term

def g (x : Nat) : Nat := x

def nests : List (Nat × String × Term × (Term → TermElabM Term)) := Id.run do
  let q (s : String) (t : Term) (f : Term → TermElabM Term) := (100, s, t, f)
  let slow (s : String) (t : Term) (f : Term → TermElabM Term) := (50, s, t, f)
  return [
  q "(·).succ" (Unhygienic.run `((3 : Nat))) fun t => `(($t).succ),
  q "·.succ" (Unhygienic.run `((3 : Nat))) fun t => `($(t).succ),
  q "(·).succ.succ" (Unhygienic.run `((3 : Nat))) fun t => `(($t).succ.succ),
  q "· |>.succ" (Unhygienic.run `((3 : Nat))) fun t => `($t |>.succ),
  q "(· |>.succ)" (Unhygienic.run `((3 : Nat))) fun t => `(($t |>.succ)),
  q "(3).add ·" (Unhygienic.run `(3)) fun t => `((3 : Nat).add $t),
  q "(3 |>.add ·)" (Unhygienic.run `(3)) fun t => `(((3 : Nat) |>.add $t)),
  q "3 |>.add <| ·" (Unhygienic.run `(3)) fun t => `((3 : Nat) |>.add <| $t),
  q "(·, 1).1" (Unhygienic.run `(3)) fun t => `(($t, 1).1),
  q "(·, 1).fst" (Unhygienic.run `(3)) fun t => `(($t, 1).fst),
  q "(.succ · : Nat)" (Unhygienic.run `(3)) fun t => `((.succ $t : Nat)),
  q ".succ ·" (Unhygienic.run `((3 : Nat))) fun t => `(g (.succ $t)),
  q ".some <| ·" (Unhygienic.run `(3)) fun t => `((.some <| $t : Option _)),
  q "[·].length" (Unhygienic.run `(3)) fun t => `([$t].length),
  q "(fun x : Nat => x.add ·) 1" (Unhygienic.run `(3)) fun t => `((fun x : Nat => x.add $t) 1),
  q "(rfl.trans ·).symm" (Unhygienic.run `((rfl : 1 = 1))) fun t => `(((rfl : 1 = 1).trans $t).symm),
  slow "v + ·" (Unhygienic.run `(3)) fun t => `($(mkIdent `v) + $t),
  slow "(· + v)" (Unhygienic.run `(3)) fun t => `(($t + $(mkIdent `v))),
  q "v :: ·" (Unhygienic.run `([])) fun t => `($(mkIdent `v) :: $t),
  q "v = 0 ∨ ·" (Unhygienic.run `(True)) fun t => `($(mkIdent `v) = 0 ∨ $t),
  slow "(v + ·).succ" (Unhygienic.run `((3 : Nat))) fun t => `(($(mkIdent `v) + $t).succ)]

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

/-- For each nest, how many levels of it fit. -/
elab "levels" : command => Command.runTermElabM fun _ => do
  for (limit, name, base, wrap) in nests do
    let mut lo := 0
    let mut hi := 128
    while hi - lo > 1 do
      let n := (lo + hi) / 2
      if ← fits limit base wrap n then lo := n else hi := n
    logInfo m!"{name}: {lo} levels under {limit}"

-- The nests' operators and accesses are resolved in a section with variables.
section
variable (v : Nat)
set_option maxHeartbeats 0 in
levels
end
