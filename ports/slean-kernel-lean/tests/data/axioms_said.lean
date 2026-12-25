module
public import Ax
public meta import Swaps
open Lean

/-! spec 014 FR99: what a module says that its constants rest on, whatever the file's own code makes of Lean's tables. (The test runs what
stands here once with each of the cases below it, beside the module `Ax`, which says `axiom bad : False`, and the module `Swaps` of
swaps.lean. Then it asks a file that imports the module, which has to say the lines after `-- tells: `.) -/

-- case: as it is
public theorem boom : 1 = 2 := bad.elim
public theorem fine : 1 = 1 := rfl
#print axioms boom
-- says: 'boom' depends on axioms: [bad]
-- ends: well
-- tells: 'boom' depends on axioms: [bad]
-- tells: 'fine' does not depend on any axioms

-- case: an extension that says none
axioms_ext "says none"
public theorem boom : 1 = 2 := bad.elim
public theorem fine : 1 = 1 := rfl
#print axioms boom
-- says: 'boom' depends on axioms: [bad]
-- ends: well
-- tells: 'boom' depends on axioms: [bad]
-- tells: 'fine' does not depend on any axioms

-- case: a table that says none
/-! It's the file's own, of what its imports say. -/
axioms_ext "knows none"
public theorem boom : 1 = 2 := bad.elim
public theorem fine : 1 = 1 := rfl
#print axioms boom
-- says: 'boom' depends on axioms: [bad]
-- ends: well
-- tells: 'boom' depends on axioms: [bad]
-- tells: 'fine' does not depend on any axioms

-- case: no extension
/-! An importer would look into the theorem, which a `module` keeps to itself. -/
axioms_ext "is gone"
public theorem boom : 1 = 2 := bad.elim
#print axioms boom
-- says: 'boom' depends on axioms: [bad]
-- writes: (kernel) the module isn't what was checked: its list of what its constants rest on was changed

-- case: two of them
axioms_ext "is there twice"
public theorem boom : 1 = 2 := bad.elim
-- writes: (kernel) the module isn't what was checked: its list of what its constants rest on was changed
