-- spec 043 FR38: programs that have a generator of names in their hands, of fresh ones or of the file's own auxiliary declarations. Who reads its number, and does anything with it but to count on, is
-- noted; and so is who puts another generator into the command's state, or makes one with a number that it has from elsewhere. Who makes names as Lean does isn't, in whatever monad.
import Lean
open Lean Elab Command Meta

/-! The number of fresh names. -/

elab "number" : command => do logInfo m!"{(← get).ngen.idx}"
-- reads: a number
number

elab "number_in_core" : command => liftCoreM do logInfo m!"{(← getNGen).idx}"
-- reads: a number
number_in_core

elab "is_it_even" : command => do if (← get).ngen.idx % 2 == 0 then logInfo "even"
-- reads: a number
is_it_even

elab "the_next_ones" : command => do logInfo m!"{(← get).ngen.next.next.idx}"
-- reads: a number
the_next_ones

elab "its_prefix" : command => do logInfo m!"{(← get).ngen.namePrefix}"
-- reads: no number
its_prefix

elab "a_child_s_prefix" : command => do logInfo m!"{(← get).ngen.mkChild.1.namePrefix}"
-- reads: a number
a_child_s_prefix

elab "a_child_s_number" : command => do logInfo m!"{(← get).ngen.mkChild.1.idx}"
-- reads: no number
a_child_s_number

elab "a_name_of_another_prefix" : command => do logInfo m!"{Name.num `foo (← get).ngen.idx}"
-- reads: a number
a_name_of_another_prefix

/-! Names made as Lean makes them, and generators that only count on. -/

elab "takes_one" : command => do if (← liftCoreM mkFreshId) == `foo then throwError "no"
-- reads: no number
takes_one

abbrev Counting := StateRefT Nat MetaM
def inAnother : Counting Name := do modify (· + 1); mkFreshId
elab "takes_one_in_another_monad" : command => do
  let (n, k) ← liftTermElabM (inAnother.run 0)
  logInfo m!"{k} {n == `foo}"
-- reads: no number
takes_one_in_another_monad

elab "takes_one_by_hand" : command => do
  let g := (← get).ngen
  modify fun s => { s with ngen := { g with idx := g.idx + 1 } }
  if Name.num g.namePrefix g.idx == `foo then throwError "no"
-- reads: no number
takes_one_by_hand

elab "counts_on_by " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := s.ngen.idx + n.getNat } }
-- reads: no number
counts_on_by 7

elab "puts_its_own_back" : command => do
  let g := (← get).ngen
  if (← liftCoreM mkFreshId) == `foo then throwError "no"
  modify fun s => { s with ngen := g }
-- reads: no number
puts_its_own_back

@[always_inline] instance (priority := high) : MonadNameGenerator (StateRefT Nat CoreM) where
  getNGen := do let g ← (getNGen : CoreM NameGenerator); set g.idx; return g
  setNGen g := (setNGen g : CoreM Unit)
def theOneThatItTook : StateRefT Nat CoreM Name := mkFreshId
elab "a_monad_that_keeps_the_number" : command => do logInfo m!"{(← liftCoreM (theOneThatItTook.run 0)).2}"
-- reads: a number
a_monad_that_keeps_the_number

/-! Another generator. -/

elab "from_here_on " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := n.getNat } }
-- reads: a number
from_here_on 20000

elab "from_here_on_in_core " n:num : command => liftCoreM do setNGen { (← getNGen) with idx := n.getNat }
-- reads: a number
from_here_on_in_core 21000

@[noinline, nospecialize] def setsTo {m : Type → Type} [Monad m] [MonadNameGenerator m] (n : Nat) : m Unit := do setNGen { (← getNGen) with idx := n }
elab "from_here_on_in_any_monad " n:num : command => liftCoreM (setsTo n.getNat)
-- reads: a number
from_here_on_in_any_monad 22000

@[noinline] def withTheNumber (g : NameGenerator) (n : Nat) : NameGenerator := { g with idx := n }
elab "from_here_on_by_a_function " n:num : command => modify fun s => { s with ngen := withTheNumber s.ngen n.getNat }
-- reads: a number
from_here_on_by_a_function 23000

def far : NameGenerator := ⟨`_uniq, 30000⟩
@[noinline] def ofTwo (s t : Core.State) : Core.State := { s with ngen := t.ngen }
elab "puts_a_constant_s" : command => liftCoreM do let s ← get; set (ofTwo s { s with ngen := far })
-- reads: a number
puts_a_constant_s

/-! The same of auxiliary declarations' names. -/

elab "auxiliary_number" : command => do logInfo m!"{(← get).auxDeclNGen.idx}"
-- reads: an auxiliary number
auxiliary_number

elab "a_child_s_parents" : command => do logInfo m!"{(← get).auxDeclNGen.mkChild.1.parentIdxs}"
-- reads: an auxiliary number
a_child_s_parents

elab "a_declaration_s_own" : command => do logInfo m!"{← liftCoreM (withDeclNameForAuxNaming `foo (mkAuxDeclName `aux))}"
-- reads: no auxiliary number
a_declaration_s_own

elab "one_that_fails_there" : command => do
  try liftCoreM (withDeclNameForAuxNaming `foo do discard (mkAuxDeclName `aux); throwError "no") catch _ => pure ()
-- reads: no auxiliary number
one_that_fails_there

elab "one_of_the_file_s" : command => do if (← liftCoreM (mkAuxDeclName `aux)) == `foo then throwError "no"
-- reads: an auxiliary number
one_of_the_file_s

elab "auxiliary_from_here_on " n:num : command => modify fun s => { s with auxDeclNGen := { s.auxDeclNGen with idx := n.getNat } }
-- reads: an auxiliary number
auxiliary_from_here_on 50

@[noinline, nospecialize] def setsAuxTo {m : Type → Type} [Monad m] [MonadDeclNameGenerator m] (n : Nat) : m Unit := do setDeclNGen { (← getDeclNGen) with idx := n }
elab "auxiliary_from_here_on_in_any_monad " n:num : command => liftCoreM (setsAuxTo n.getNat)
-- reads: an auxiliary number
auxiliary_from_here_on_in_any_monad 60

@[always_inline] instance (priority := high) : MonadDeclNameGenerator (StateRefT Nat CoreM) where
  getDeclNGen := do let g ← (getDeclNGen : CoreM DeclNameGenerator); set g.idx; return g
  setDeclNGen g := (setDeclNGen g : CoreM Unit)
def belowFoo : StateRefT Nat CoreM Unit := withDeclNameForAuxNaming `foo (pure ())
elab "a_monad_that_keeps_the_auxiliary_number" : command => do logInfo m!"{(← liftCoreM (belowFoo.run 0)).2}"
-- reads: an auxiliary number
a_monad_that_keeps_the_auxiliary_number

/-! What else of a command's state says what the commands above did: the quotation contexts that are taken. Nobody knows by what these are others. -/

elab "contexts" : command => do logInfo m!"{(← get).usedQuotCtxts.toList.length}"
-- reads: outside
contexts

elab "sets_an_option_for_itself" : command => withScope (fun s => { s with opts := s.opts.setBool `pp.all true }) do logInfo "here"
-- reads: nothing outside
sets_an_option_for_itself

elab "forgets_contexts" : command => modify fun s => { s with usedQuotCtxts := {} }
-- reads: outside
forgets_contexts

/-! Behind a generator of another prefix nobody knows a name by its form, so there each number counts as one that shows. -/

elab "another_prefix" : command => modify fun s => { s with ngen := { s.ngen with namePrefix := `foo }, auxDeclNGen := { s.auxDeclNGen with namePrefix := `bar } }
-- reads: a number
another_prefix

-- reads: a number
takes_one

-- reads: an auxiliary number
its_prefix
