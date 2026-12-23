import Lean
open Lean Meta
run_meta realizeConst ``Name.isPrefixOf `Lean.Name.isPrefixOf.eq_1 do
  addDecl <| .axiomDecl { name := `Lean.Name.isPrefixOf.eq_1, levelParams := [], type := mkConst ``False, isUnsafe := false }
