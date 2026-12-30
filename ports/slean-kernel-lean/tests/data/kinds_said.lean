module
public meta import Swaps
open Lean

/-! spec 014 FR112: what a module says that its constants were declared as. An importer is shown an axiom where the module keeps a proof or a value to
itself, and that list says what stands behind it. (The test runs what stands here once with each of the cases below it, beside the module `Swaps` of
swaps.lean. Then it asks a file that imports the module, which has to say the lines after `-- tells: `; and stock Lean writes the module, of which
slean's `leanchecker` has to say what's after `-- checker: `.) -/

public theorem right : 1 = 1 := rfl
public def five : Nat := 5
-- The kernel refuses both, and Lean keeps axioms in their places.
#guard_msgs (drop error) in
run_meta addDecl (.thmDecl { name := `wrong, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
#guard_msgs (drop error) in
run_meta addDecl (.defnDecl { name := `not_five, levelParams := [], type := mkConst ``Nat, value := mkConst ``True, hints := .abbrev, safety := .safe })

-- case: as it is
-- ends: well
-- tells: axiom wrong : False
-- tells: axiom not_five : Nat
-- tells: @[defeq] theorem right : 1 = 1 :=
-- tells: <not imported>
-- tells: def five : Nat :=
-- tells: <not imported>
-- checker: was declared as another kind of constant than it is, `axiom`

-- case: an extension that says that all are theorems
/-! What isn't so is left out; and `Nat.add`, which another module has, does no harm. -/
kinds_ext "says theorems"
-- ends: well
-- tells: axiom wrong : False
-- tells: axiom not_five : Nat
-- tells: @[defeq] theorem right : 1 = 1 :=
-- tells: <not imported>
-- tells: axiom five : Nat
-- checker: was declared as another kind of constant than it is

-- case: a statement that's wrong
/-! Lean notes that a theorem is one before it elaborates its statement, and the note stays, of a name that the module doesn't declare. An importer comes by it where the module has code of that
name: official Lean says `theorem twice._boxed` of whatever another module calls so. -/
public def twice (n : UInt64) : UInt64 := n + n
#guard_msgs (drop error) in
public theorem twice._boxed (n : Nat) (m : Bool) : n = m := sorry
#guard_msgs (drop error) in
public theorem nobody (n : Nat) (m : Bool) : n = m := sorry
-- ends: well
-- tells: axiom wrong : False
-- tells: axiom not_five : Nat
-- tells: @[defeq] theorem right : 1 = 1 :=
-- tells: <not imported>
-- tells: def five : Nat :=
-- tells: <not imported>
-- checker: it says something of twice._boxed, which it doesn't declare

-- case: in another order
/-! An importer looks for a name by halves. -/
kinds_ext "is turned"
-- writes: (kernel) the module isn't what was checked: its list of what its constants were declared as was changed

-- case: two of them
kinds_ext "is there twice"
-- writes: (kernel) the module isn't what was checked: its list of what its constants were declared as was changed

-- case: a name with another hash
/-! An importer looks for a name by the hash that it has with it, and so does whoever looks for the module's constants here: by this one there's none, and the entry is left out. -/
kinds_ext "says another hash"
-- ends: well
-- tells: axiom wrong : False
-- tells: axiom not_five : Nat
-- tells: @[defeq] theorem right : 1 = 1 :=
-- tells: <not imported>
-- tells: axiom five : Nat
-- checker: the name five has another one's hash

-- case: the extension's own name with another hash
/-! An importer looks for the extension by it. -/
kinds_ext "is called so"
-- writes: (kernel) the module isn't what was checked: corrupt olean: the name at

-- case: a number among them
/-! What's no entry: the file isn't written, and nothing else goes wrong. -/
kinds_ext "has a thing" 0
-- writes: (kernel) the module isn't what was checked: 

-- case: the empty name among them
kinds_ext "has a thing" 1
-- writes: (kernel) the module isn't what was checked: 

-- case: an array among them
kinds_ext "has a thing" 2
-- writes: (kernel) the module isn't what was checked: 

-- case: a text among them
kinds_ext "has a thing" 3
-- writes: (kernel) the module isn't what was checked: 

-- case: a pair of a text and a kind among them
kinds_ext "has a thing" 4
-- writes: (kernel) the module isn't what was checked: 

-- case: a pair of an array and a kind among them
kinds_ext "has a thing" 5
-- writes: (kernel) the module isn't what was checked: 

-- case: a term among them
/-! It begins with a name and with what stands for "definition", and `five` is one; so do the next two. No entry of Lean's has another shape than a pair, and in a pack a term or a name is no value. -/
kinds_ext "has a thing" 6
-- writes: (kernel) the module isn't what was checked: 

-- case: a name among them
kinds_ext "has a thing" 7
-- writes: (kernel) the module isn't what was checked: 

-- case: something with three parts among them
kinds_ext "has a thing" 8
-- writes: (kernel) the module isn't what was checked: 

-- case: a term among them whose name nothing has
kinds_ext "has a thing" 9
-- writes: (kernel) the module isn't what was checked: 
