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

/-! The same by way of something else: a structure of the program's own, a pair, a name made by hand. -/

structure Mine where
  p : Name
  n : Nat
@[noinline, nospecialize] def Mine.gen (m : Mine) : NameGenerator := { namePrefix := m.p, idx := m.n }
elab "by_a_structure " n:num : command => modify fun s => { s with ngen := (Mine.mk s.ngen.namePrefix n.getNat).gen }
-- reads: a number
by_a_structure 31000

elab "by_a_structure_in_its_cell " n:num : command => do
  let m ← IO.mkRef (Mine.mk `foo n.getNat)
  let p := (← get).ngen.namePrefix
  m.modify fun m => { m with p }
  let m ← m.get
  modify fun s => { s with ngen := m.gen }
-- reads: a number
by_a_structure_in_its_cell 32000

@[noinline, nospecialize] def withTheNumberOf (m : Name × String) (n : Nat) : Name × Nat := (m.1, n)
elab "by_a_pair_that_gets_its_number_later " n:num : command => do
  let (p, i) := withTheNumberOf ((← get).ngen.namePrefix, "later") n.getNat
  modify fun s => { s with ngen := { namePrefix := p, idx := i } }
-- reads: a number
by_a_pair_that_gets_its_number_later 32500

structure MineAuxiliary where
  p : Name
  n : Nat
  ps : List Nat
@[noinline, nospecialize] def MineAuxiliary.gen (m : MineAuxiliary) : DeclNameGenerator := { namePrefix := m.p, idx := m.n, parentIdxs := m.ps }
elab "auxiliary_by_a_structure " n:num : command => modify fun s => { s with auxDeclNGen := (MineAuxiliary.mk s.auxDeclNGen.namePrefix n.getNat []).gen }
-- reads: an auxiliary number
auxiliary_by_a_structure 70

unsafe def castPair (m : Name × Nat) : NameGenerator := unsafeCast m
@[implemented_by castPair] opaque taken (m : Name × Nat) : NameGenerator
elab "by_a_pair " n:num : command => modify fun s => { s with ngen := taken (s.ngen.namePrefix, n.getNat) }
-- reads: a number
by_a_pair 33000

structure Larger where
  p : Name
  n : Nat
  a : Nat
  b : Nat
unsafe def castLarger (m : Larger) : NameGenerator := unsafeCast m
@[implemented_by castLarger] opaque takenLarger (m : Larger) : NameGenerator
elab "by_a_larger_structure " n:num : command => do
  let g := (← get).ngen
  modify fun s => { s with ngen := takenLarger ⟨g.namePrefix, n.getNat, 1, 2⟩ }
  modify fun s => { s with ngen := { namePrefix := g.namePrefix, idx := g.idx } }
-- reads: a number
by_a_larger_structure 33500

elab "leaves_a_larger_structure " n:num : command => modify fun s => { s with ngen := takenLarger ⟨s.ngen.namePrefix, n.getNat, 1, 2⟩ }
-- reads: a number
leaves_a_larger_structure 33700

elab "by_a_name_s_prefix " n:num : command => do
  let a ← liftCoreM mkFreshId
  modify fun s => { s with ngen := (Mine.mk a.getPrefix n.getNat).gen }
-- reads: a number
by_a_name_s_prefix 34000

elab "a_pair_of_others" : command => do logInfo m!"{(← pure (`foo, 3) : Name × Nat)}"
-- reads: no number
a_pair_of_others

inductive T | a | b | c (p : Name) (n : Nat) (h : UInt64)
@[noinline] def toT (g : DeclNameGenerator) : T := .c g.namePrefix g.idx 0
@[noinline] def T.n : T → Nat | .c _ n _ => n | _ => 0
elab "like_a_name" : command => do logInfo m!"{(toT (← get).auxDeclNGen).n}"
-- reads: an auxiliary number
like_a_name

@[noinline] def asOther (g : DeclNameGenerator) : NameGenerator := ⟨g.namePrefix, g.idx⟩
@[noinline] def idxOf (g : NameGenerator) : Nat := g.idx
elab "as_the_other_kind" : command => do logInfo m!"{idxOf (asOther (← get).auxDeclNGen)}"
-- reads: an auxiliary number
as_the_other_kind

elab "a_name_by_hand" : command => do let g := (← get).auxDeclNGen; logInfo m!"{(Name.num g.namePrefix g.idx).toString}"
-- reads: an auxiliary number
a_name_by_hand

elab "compares_a_name_by_hand" : command => do let g := (← get).auxDeclNGen; logInfo m!"{(Name.num g.namePrefix g.idx) == (Name.num g.namePrefix 3)}"
-- reads: an auxiliary number
compares_a_name_by_hand

elab "declares_one_by_hand" : command => do
  let g := (← get).auxDeclNGen
  modify fun s => { s with auxDeclNGen := { g with idx := g.idx + 1 } }
  liftCoreM <| addDecl <| .defnDecl { name := Name.num g.namePrefix g.idx, levelParams := [], type := .const ``Nat [], value := .lit (.natVal 1), hints := .abbrev, safety := .safe }
-- reads: an auxiliary number
declares_one_by_hand

inductive U | a | b | c (p : Nat) (t : Array (Std.DHashMap.Internal.AssocList Name (fun _ => Nat))) (h : UInt64)
@[noinline] def toU (m : Std.HashMap Name Nat) : U := .c 0 m.inner.inner.buckets 0
@[noinline] def U.keys : U → List Name | .c _ t _ => t.toList.flatMap fun b => b.toList.map (·.1) | _ => []
elab "a_table_moved" : command => liftCoreM do
  let mut m : Std.HashMap Name Nat := {}
  for i in [0:6] do m := m.insert (← mkFreshId) i
  logInfo m!"{((toU m).keys.map fun k => m[k]!).head!}"
-- reads: a number
a_table_moved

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
