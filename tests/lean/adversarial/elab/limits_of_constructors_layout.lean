import Lean
open Lean Elab Command Compiler LCNF

/-!
Test (spec 006 FR16, spec 046 FR17): where a constructor is cut in two. An object has at most 255 fields that are objects, since
its header keeps their number in a byte; Lean 4.36 puts the others of a larger constructor into objects of their own, the last
field of one holding the next. The values come out right wherever the cut is, so only the layout shows it: how many fields the
constructor's object has, how many lie in others, and how far. (With an object of 256, the header would say 0, and freeing it
would free none of them.)
-/

/-- `structure G<n>` with `n` fields of type `Nat`. -/
elab "wide " n:num : command => do
  let fields := " ".intercalate ((List.range n.getNat).map (s!"f{·}"))
  match Parser.runParserCategory (← getEnv) `command s!"structure G{n.getNat} where ({fields} : Nat)" with
  | .ok stx => elabCommand stx
  | .error e => throwError e

set_option maxRecDepth 100000
wide 254
wide 255
wide 256
wide 257
wide 508
wide 509
wide 510

run_meta for n in ([254, 255, 256, 257, 508, 509, 510] : List Nat) do
  let l ← getCtorLayout (.str (.mkSimple s!"G{n}") "mk")
  let others := l.fieldInfo.filter (·.spillDepth > 0)
  logInfo m!"{n}: {l.ctorInfo.size} in the object, {others.size} in others, {(others.map (·.spillDepth)).foldl max 0} deep"
