-- spec 014 FR20: a declaration the parser recovers without its name (Lean declares it under the
-- anonymous name, whose constant is the fast kernel's placeholder), one after it, one that names
-- it, and a constant named as the fast kernel names the anonymous constant (the reference's).
import Lean
open Lean

theorem : True := by constructor

theorem after_the_anonymous_one : True := trivial

#print axioms after_the_anonymous_one

run_meta do
  let ty := mkConst ``True
  addDecl (.thmDecl { name := `names_the_anonymous_one, levelParams := [], type := ty, value := mkConst .anonymous })

#print axioms names_the_anonymous_one

run_meta do
  let ty := mkConst ``True
  let standIn : Name := .str .anonymous "\x00anonymous"
  addDecl (.axiomDecl { name := standIn, levelParams := [], type := ty, isUnsafe := false })
  addDecl (.thmDecl { name := `names_the_stand_in, levelParams := [], type := ty, value := mkConst standIn })

#print axioms names_the_stand_in
