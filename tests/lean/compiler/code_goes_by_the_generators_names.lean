import Lean
/-!
spec 001 DEC-9: the compiler orders some variables by their names' hashes (a join point's extended context, whose order a lifted
function's parameters take; the parameters of a specialization), and takes the names from the generator where the elaborator left
it. So the code of a definition says how many names were taken before it: here it's compiled as it stands after the elaboration
that is written above it, and twelve times more from other places, each time in the environment from before.
-/
open Lean

/-- Join points whose context the compiler extends with free variables that it collects in a set (the shape of
Mathlib.Tactic.Linter.DirectoryDependency's check: a sort specialized at its closure, a loop with mutable state, messages built in
branches). -/
noncomputable def source (rules : Array Name) (mods : Array Name) (main : Name) : IO (Array String) := do
  let allowed := rules.filter (·.isPrefixOf main)
  let mut messages := #[]
  for m in mods do
    if !allowed.any (·.isPrefixOf m) then
      let path := mods.filter (fun n => n.getRoot == m.getRoot)
      let mut msg := s!"{main} depends on {m}, allowed: {(rules.qsort (·.toString < ·.toString))}"
      let mut superseded := false
      match path.toList with
      | [] => msg := s!"{msg} directly"
      | a :: rest =>
        if !allowed.any (·.isPrefixOf a) then
          superseded := true
        else
          msg := s!"{msg} via {a}"
          for dep in rest do
            if !allowed.any (·.isPrefixOf dep) then
              superseded := true
              break
            msg := s!"{msg} then {dep}"
          msg := s!"{msg} here"
      if !superseded then
        messages := messages.push msg
  return messages

/-- The code of the functions that `p` picks. -/
def codeOf (p : Name → Bool) : CoreM String := do
  let decls := (IR.getDecls (← getEnv)).filter fun d => p d.name
  return "\n".intercalate (decls.map (toString <| format ·)).reverse

/-- The code of `source`'s value, compiled as a new definition with the name generator `ngen`. -/
def compiledCopy (ngen : NameGenerator) : CoreM String := do
  let some (.defnInfo info) := (← getEnv).find? ``source | throwError "no source"
  let env0 ← getEnv
  let saved := (← get).ngen
  modify fun s => { s with ngen }
  addDecl (.defnDecl { info with name := `copy })
  compileDecl (.defnDecl { info with name := `copy })
  modify fun s => { s with ngen := saved }
  let code ← codeOf fun n => (`copy).isPrefixOf n || (n.toString.splitOn "_at_.copy").length > 1
  setEnv env0
  return code

#eval show CoreM Unit from do
  for i in [0:13] do
    let code ← compiledCopy { namePrefix := .num `_uniq (i * 7919), idx := i * 1000 + 1 }
    IO.println s!"{i}: {code.length} {hash code}"
  IO.println (← compiledCopy { namePrefix := `_uniq, idx := 1 })

/-! And where the elaborator left it: after steps that take many names, or not the same number each time that Lean's caches know
more. -/
set_option Elab.async false
theorem before1 (f : Nat → Nat) (h : ∀ x, f x = x) (xs : List Nat) : (xs.map fun x => f (f x)) = xs := by simp [h]
theorem before2 (a b c : Nat) (h : a = b) (k : b = c) : a + a = c + c := by grind

def after (rules : Array Nat) (names : List (Nat × String)) : IO (Array String) := do
  let mut out := #[]
  let mut last := 0
  for (n, s) in names do
    if rules.contains n then
      let near := rules.filter fun r => r < n + last
      match near.toList with
      | [] => out := out.push s!"{s} alone"
      | r :: _ => if r == last then continue else out := out.push s!"{s} by {r}"
      last := n
    else if last > 3 then
      out := out.push s
  return out
#eval show CoreM Unit from do IO.println (← codeOf fun n => (`after).isPrefixOf n || (n.toString.splitOn "_at_.after").length > 1)
