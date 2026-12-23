import Lean

/-! Two constants whose names differ only in a number past 2^64 (`foo.18446744073709551616` and
`foo.18446744073709551617`) are two constants. Read as one name, `True.intro` proved the second, which
unfolds to `False` (the kernel soundness audit, Dec 14). -/

open Lean

run_meta do
  let a := Name.num `foo (2 ^ 64)
  let b := Name.num `foo (2 ^ 64 + 1)
  addDecl <| .defnDecl { name := a, levelParams := [], type := .sort 0, value := .const ``True [], hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := b, levelParams := [], type := .sort 0, value := .const ``False [], hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl { name := `good, levelParams := [], type := .const a [], value := .const ``True.intro [] }
  addDecl <| .thmDecl { name := `bad, levelParams := [], type := .const b [], value := .const ``True.intro [] }

#print axioms good
