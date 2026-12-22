import Lean
open Lean Meta

/-!
spec 036 FR5: on Lean v4.35 `addDeclarationRanges` replaces a declaration's ranges (v4.36 ignores
a second write, as its declaration-keyed writes are write-once), and `realizeConst` leaves the
realization check to `realizeValue`, whose error names the key type and quotes the constant with
`'` (v4.36 checks first, naming the constant). (v4.36's other write-once checks panic, whose
backtraces no two implementations print alike: not tested here.)
-/

def r₁ : Nat := 1

run_meta do
  let pos : DeclarationRange :=
    { pos := ⟨1, 0⟩, charUtf16 := 0, endPos := ⟨1, 3⟩, endCharUtf16 := 3 }
  addDeclarationRanges ``r₁ { range := pos, selectionRange := pos }
  let some r ← findDeclarationRanges? ``r₁ | throwError "no ranges"
  logInfo m!"line {r.range.pos.line}"

run_meta do
  try
    realizeConst `notRealizable `notRealizable.aux (pure ())
  catch e =>
    logInfo e.toMessageData
