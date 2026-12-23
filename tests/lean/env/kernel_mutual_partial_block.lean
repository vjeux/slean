-- spec 014 FR15: `add_mutual` adds every member of a block of partial (or unsafe) definitions
-- before it checks any value, whatever the members' `all` say. Mathlib's `compile_inductive%`
-- (`Mathlib/Util/CompileInductive.lean`'s `compileInductiveOnly`) gives the members of its
-- blocks (`RoseTree.rec✝`, `RoseTree.rec_1✝`, calling each other) their inductive types' `all`:
-- slean's kernel looked for a member's block in its `all` and rejected the block with
-- "(kernel) unknown constant 'RoseTree.rec_1✝'" (linglib's Linglib/Core/Data/RoseTree/Basic.lean).
import Lean
open Lean Meta

def mkDecls (a b : Name) : List DefinitionVal :=
  let nat := mkConst ``Nat
  let ty := mkForall `n .default nat nat
  [{ name := a, levelParams := [], type := ty,
     value := mkLambda `n .default nat (mkApp (mkConst b) (mkBVar 0)),
     hints := .opaque, safety := .partial, all := [``Nat] },
   { name := b, levelParams := [], type := ty,
     value := mkLambda `n .default nat (mkApp (mkConst a) (mkBVar 0)),
     hints := .opaque, safety := .partial, all := [``Nat] }]

run_meta do
  let a ← mkFreshUserName `Foo.rec
  let b ← mkFreshUserName `Foo.rec_1
  addAndCompile (.mutualDefnDecl (mkDecls a b))
  logInfo m!"added {a} and {b}"

run_meta do
  addDecl (.mutualDefnDecl (mkDecls `Bar.rec `Bar.rec_1))
  logInfo m!"{(← getConstInfo `Bar.rec_1).all}"

-- The same with unsafe definitions.
run_meta do
  let ds := (mkDecls `Baz.a `Baz.b).map fun d => { d with safety := .unsafe }
  addDecl (.mutualDefnDecl ds)
  logInfo m!"{(← getConstInfo `Baz.b).all}"
