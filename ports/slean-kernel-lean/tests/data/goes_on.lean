module
public meta import Swaps
open Lean

/-! spec 014 FR98: what a run finds in the snapshot of another one. (The test runs what stands here with the first part of each case below
it, which saves a snapshot, and then with the part after `-- then:`, by itself and from that snapshot, beside the module `Swaps` of
swaps.lean, which says what each name stands for, and the file `Other`, which imports one module more, with a snapshot of it.) -/

run_cmd IO.FS.writeFile "ran" "the first command"

-- case: an edit of the last theorem
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := rfl
-- then:
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := by rfl
#print axioms two
-- goes on from: a later command
-- ends: well

-- case: a wrong constant that nobody checked, for a while
keep
put "a wrong constant without a check"
put "what was kept"
-- then:
keep
put "a wrong constant without a check"
public theorem on : False := on.bad
#print axioms on
-- goes on from: the header
-- ends: 'on.bad' was added without a check, and the kernel refuses it

-- case: a right one that nobody checked, for a while
keep
put "a right constant without a check"
put "what was kept"
-- then:
keep
put "a right constant without a check"
public theorem on : True := on.bad
#print axioms on
-- goes on from: a later command
-- ends: well

-- case: a constant put in by hand, for a while
keep
put "a wrong constant by hand"
put "what was kept"
-- then:
keep
put "a wrong constant by hand"
public theorem on : False := on.bad
#print axioms on
-- goes on from: a later command
-- ends: 'on.bad' is in the environment, but the kernel never took it in

-- case: other imports, for a while
keep
put "wrong imports"
put "what was kept"
-- then:
keep
put "wrong imports"
public theorem on : False := by exact trivial
#print axioms on
-- goes on from: a later command
-- ends: the imported constants aren't known to be those that the imports have

-- case: where another file ends, by a snapshot of that one, for a while
keep
put "another file's snapshot"
put "what was kept"
-- then:
keep
put "another file's snapshot"
public theorem on : 1 = 1 := rfl
#print axioms on
-- goes on from: the header
-- ends: well

-- case: an import that a program makes and lets go of
run_cmd do discard <| importModules #[{ module := `Init }] {}
theorem one : 1 = 1 := rfl
-- then:
run_cmd do discard <| importModules #[{ module := `Init }] {}
theorem one : 1 = 1 := by rfl
-- goes on from: a later command
-- ends: well

-- case: an import of the file's own at the end
theorem one : 1 = 1 := rfl
put "one more import"
-- then:
theorem one : 1 = 1 := by rfl
put "one more import"
-- goes on from: the header
-- ends: well

-- case: another import at the end, and a reference that the header's modules make
keep
put "Init"
-- then:
keep
keep
put "Init"
-- goes on from: the header
-- ends: the module's header isn't what its source says

-- case: a wrong constant that nobody checked, for a while in a proof
public theorem on : False := by
  keep
  put "a wrong constant without a check"
  put "what was kept"
  sorry
-- then:
public theorem on : False := by
  keep
  put "a wrong constant without a check"
  exact on.bad
#print axioms on
-- goes on from: the header
-- ends: 'on.bad' was added without a check, and the kernel refuses it

-- case: other imports in the edited proof
/-! The theorem goes into the environments that the snapshot has after the later commands. -/
public theorem on : False := by
  put "this one"
  exact sorry
theorem after : 1 = 1 := rfl
-- then:
/-! The theorem goes into the environments that the snapshot has after the later commands. -/
public theorem on : False := by
  put "wrong imports"
  exact trivial
theorem after : 1 = 1 := rfl
-- goes on from: a later command
-- ends: the imported constants aren't known to be those that the imports have
