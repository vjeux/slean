import Lean
import One
import Swaps

/-! spec 014 FR105: environments whose imported constants aren't those of the import that their header tells of. The module `One` says
`def one : Nat := 1`, and the one in `other` that it's 2. (The test runs what stands here once with each of the cases below it, beside these
and the module `Swaps` of swaps.lean, which says what each name stands for.) -/

-- case: as it is
/-! The header says which file that was (FR104). -/
put "another One"
#print axioms two
-- says: 'two' does not depend on any axioms
-- writes: import failed: the module 'One' was read from 'other/One.olean', and its name leads to '

-- case: under this file's header
put "another One under this header"
#print axioms two
-- says: 'two' depends on axioms: [one]
-- ends: the imported constants aren't known to be those that the imports have

-- case: under one that says nothing of files
put "another One without its files"
-- ends: the imported constants aren't known to be those that the imports have

-- case: under one that doesn't import it, in a module that the file writes itself
/-! Whoever imports that module may have another `one`. -/
write "this one without its import of One"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: under this file's header, in such a module
write "another One under this header"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: an import that a program finishes
/-! Nothing is changed in it; but who finishes an import by himself could have. -/
put "an import by hand"
-- ends: the imported constants aren't known to be those that the imports have

-- case: one with the data of another file, in a module that the file writes itself
write "an import by hand with another One"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: one with another constant in the data, in such a module
write "an import by hand where trivial is wrong"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: one under other imports, in such a module
/-! Whoever imports that module may have another `one`. -/
write "an import by hand that doesn't say One"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: under an import's own, whose map was changed where it lies, in such a module
/-! `trivial` proves `False` there. Lean changes a map in place that nobody else has; but the kernel has it as well. -/
write "an import changed in place"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: under an import's own, whose name for One is written over in memory, in such a module
/-! Whoever imports that module would read another file. What the import was asked for is known apart from Lean's objects. -/
write "an import that says that it's of Uno"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well

-- case: under one whose module's name is written over, in such a module
write "an import that says that it read Uno"
-- says: (kernel) the imported constants aren't known to be those that the imports have
-- ends: well
