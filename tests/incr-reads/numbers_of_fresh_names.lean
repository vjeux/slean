-- spec 043 FR38: a fresh name has another number below an edit that takes more or fewer names than what was there. A command whose code sees one of its own is
-- noted: by the name's text, its hash, a map's order, or by leaving the name behind. One that only looks a name up, or asks whether two are the same, isn't,
-- whatever the map; nor one that sees the numbers of names that aren't its own.
import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet
open Lean Elab Command Meta

unsafe def askThe (f : Name) : CommandElabM Unit := do
  discard <| liftCoreM do (← evalConst (CoreM String) f)
@[implemented_by askThe] opaque ask (f : Name) : CommandElabM Unit
elab "ask " f:ident : command => ask f.getId

def fresh (n : Nat) : CoreM (Array Name) := (Array.range n).mapM fun _ => mkFreshId

/-! Names that nobody looks into. -/

def howMany : CoreM String := return toString (← fresh 9).size
-- reads: no number
ask howMany

def theSame : CoreM String := do
  let names ← fresh 9
  return toString (names[0]! == names[1]!) ++ toString (names.contains (← mkFreshId))
-- reads: no number
ask theSame

def ofATask : CoreM String := do
  let some n := (← fresh 3)[1]? | return ""
  return toString (Name.str n "a").isAtomic
-- reads: no number
ask ofATask

/-! A name's text, and its number by itself. -/

def text : CoreM String := return s!"{← mkFreshId}"
-- reads: a number
ask text

def textWithoutQuotes : CoreM String := return (← mkFreshId).toString (escape := false)
-- reads: a number
ask textWithoutQuotes

def textOfALongerOne : CoreM String := return toString ((← mkFreshId).str "a")
-- reads: a number
ask textOfALongerOne

def textBehindAnother : CoreM String := return toString (`a ++ (← mkFreshId))
-- reads: a number
ask textBehindAnother

def written : CoreM String := return toString (repr (← mkFreshId))
-- reads: a number
ask written

def number : CoreM String := do
  match ← mkFreshId with
  | .num _ i => return toString i
  | _ => return ""
-- reads: a number
ask number

def isLater : CoreM String := do
  match (← mkFreshId), (← mkFreshId) with
  | .num _ i, .num _ j => return toString (decide (i < j))
  | _, _ => return ""
-- reads: a number
ask isLater

def itsParts : CoreM String := return s!"{(← mkFreshId).components}"
-- reads: a number
ask itsParts

def withAnotherPrefix : CoreM String := return s!"{(← mkFreshId).replacePrefix `_uniq `a}"
-- reads: a number
ask withAnotherPrefix

def asATerm : CoreM String := return s!"{toExpr (← mkFreshId)}"
-- reads: a number
ask asATerm

/-! Another's number: `_uniq` stands there, but this name was made by nobody. -/

def another : CoreM String := return toString (Name.num `_uniq 1) ++ toString (`x.y : Name)
-- reads: no number
ask another

/-! A name's hash. -/

def itsHash : CoreM String := return toString (← mkFreshId).hash
-- reads: a number
ask itsHash

def hashOfATerm : CoreM String := return toString (mkApp (mkConst `f) (mkFVar ⟨← mkFreshId⟩)).hash
-- reads: a number
ask hashOfATerm

def hashOfAClosedTerm : CoreM String := do
  discard mkFreshId
  return toString (mkApp (mkConst `f) (mkNatLit 3)).hash
-- reads: no number
ask hashOfAClosedTerm

def lowBit : CoreM String := do
  let n ← mkFreshId
  return if n.hash % 2 == 0 then "even" else "odd"
-- reads: a number
ask lowBit

def byHash : CoreM String := do
  let names := (← fresh 9).qsort (·.hash < ·.hash)
  return toString names.size
-- reads: a number
ask byHash

/-- A hash that a function gives, for whoever asks. -/
@[noinline] def mixed (n : Name) (k : UInt64) : UInt64 := mixHash (hash n) k
def aHashOfItsOwn : CoreM String := return toString (mixed (← mkFreshId) 7)
-- reads: a number
ask aHashOfItsOwn

@[noinline] def apply (f : α → β) (a : α) : β := f a
def hashByAFunction : CoreM String := return toString (apply Name.hash (← mkFreshId))
-- reads: a number
ask hashByAFunction

def hashOfAnother : CoreM String := return toString (apply Name.hash `a)
-- reads: no number
ask hashOfAnother

/-! Which of two names is the lower one. -/

def lower : CoreM String := do
  let names ← fresh 2
  return toString (names[0]!.quickLt names[1]!)
-- reads: a number
ask lower

def inOrder : CoreM String := return toString ((← fresh 9).qsort Name.quickLt).size
-- reads: a number
ask inOrder

def compared : CoreM String := do
  let names ← fresh 2
  return if (names[0]!.quickCmp names[1]!).isLT then "a" else "b"
-- reads: a number
ask compared

/-! Maps: a key is looked up, put in and taken out. -/

def looked : CoreM String := do
  let names ← fresh 99
  let mut m : Std.HashMap Name Nat := {}
  for n in names do m := m.insert n 1
  for n in names do m := m.insertIfNew n 2
  m := m.erase names[3]!
  return s!"{m[names[4]!]?} {m.contains names[3]!} {m.getD names[8]! 0} {m.size}"
-- reads: no number
ask looked

/-! A lookup that calls a function of the program's may see anything in it. -/

def changedByAFunction : CoreM String := do
  let names ← fresh 99
  let mut m : Std.HashMap Name UInt64 := {}
  for n in names do m := m.insert n 1
  m := m.alter names[5]! fun _ => some names[6]!.hash
  return s!"{m[names[5]!]?}"
-- reads: a number
ask changedByAFunction

def lookedInASet : CoreM String := do
  let names ← fresh 99
  let s : Std.HashSet Name := Std.HashSet.insertMany {} names
  return s!"{s.contains names[4]!} {(s.erase names[4]!).contains names[4]!} {s.size}"
-- reads: no number
ask lookedInASet

def lookedInATree : CoreM String := do
  let names ← fresh 99
  let mut m : NameMap Nat := {}
  for n in names do m := m.insert n 1
  m := m.erase names[3]!
  return s!"{m.find? names[4]!} {m.contains names[3]!}"
-- reads: no number
ask lookedInATree

def lookedInAPersistentMap : CoreM String := do
  let names ← fresh 99
  let mut m : PersistentHashMap Name Nat := {}
  for n in names do m := m.insert n 1
  m := m.erase names[3]!
  return s!"{m.find? names[4]!} {m.contains names[3]!} {m.isEmpty}"
-- reads: no number
ask lookedInAPersistentMap

def lookedForVariables : CoreM String := do
  let ids := (← fresh 99).map FVarId.mk
  let mut s : FVarIdSet := {}
  for id in ids do s := s.insert id
  return s!"{s.contains ids[4]!}"
-- reads: no number
ask lookedForVariables

structure Key where
  name : Name
  at_ : Nat
  deriving BEq, Hashable

def lookedByAKeyOfItsOwn : CoreM String := do
  let names ← fresh 99
  let mut m : Std.HashMap Key Nat := {}
  for n in names do m := m.insert ⟨n, 1⟩ 1
  return s!"{m[(⟨names[4]!, 1⟩ : Key)]?} {m.contains ⟨names[3]!, 2⟩}"
-- reads: no number
ask lookedByAKeyOfItsOwn

/-! Maps: somebody goes through one. -/

def goneThrough : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  for n in ← fresh 9 do m := m.insert n m.size
  return s!"{m.values}"
-- reads: a number
ask goneThrough

def goneThroughByAFold : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  for n in ← fresh 9 do m := m.insert n m.size
  return s!"{m.fold (init := 0) fun s _ v => 10 * s + v}"
-- reads: a number
ask goneThroughByAFold

def goneThroughASet : CoreM String := do
  let s : Std.HashSet Name := Std.HashSet.insertMany {} (← fresh 9)
  let mut found := false
  for n in s do found := found || n.isAnonymous
  return s!"{found}"
-- reads: a number
ask goneThroughASet

def goneThroughATree : CoreM String := do
  let mut m : NameMap Nat := {}
  for n in ← fresh 9 do m := m.insert n 1
  return s!"{m.toList.map (·.2)}"
-- reads: a number
ask goneThroughATree

def theLeast : CoreM String := do
  let names ← fresh 9
  let mut m : NameMap Nat := {}
  for n in names do m := m.insert n m.size
  return s!"{m.minKey? == some names[0]!}"
-- reads: a number
ask theLeast

def goneThroughAPersistentMap : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  for n in ← fresh 9 do m := m.insert n 1
  return s!"{m.toList.map (·.2)}"
-- reads: a number
ask goneThroughAPersistentMap

def goneThroughVariables : CoreM String := do
  let mut s : FVarIdSet := {}
  for n in ← fresh 9 do s := s.insert ⟨n⟩
  let mut found := 0
  for id in s do if id.name.isInternal then found := found + 1
  return s!"{found}"
-- reads: a number
ask goneThroughVariables

def goneThroughOthers : CoreM String := do
  discard <| fresh 9
  let m : Std.HashMap Name Nat := Std.HashMap.ofList [(`a, 1), (`b, 2), (`c, 3)]
  let t : NameSet := [`a, `b, `c].foldl .insert {}
  return s!"{m.toList} {t.toList}"
-- reads: no number
ask goneThroughOthers

-- A constant can have one where no term shows it: a level parameter that nothing uses, and what a program has noted beside a term. (Each is added at once:
-- a check beside the command says so as well, but only behind what the log has of it.)
set_option Elab.async false

-- reads: a number
run_cmd liftCoreM do
  addDecl (.defnDecl {
    name := `withALevelParameter, levelParams := [← mkFreshId], type := mkConst ``Nat, value := mkNatLit 3, hints := .abbrev, safety := .safe })

-- reads: a number
run_cmd liftCoreM do
  let data := KVMap.empty.insert `key (.ofName (← mkFreshId))
  addDecl (.defnDecl {
    name := `withANote, levelParams := [], type := mkConst ``Nat, value := .mdata data (mkNatLit 3), hints := .abbrev, safety := .safe })

-- (What comes of these two is the same whatever the number is. But the compiler, which makes code of the command itself, goes through maps from its own variables in their order before Lean 4.36,
-- and asks: so an edit above has it run once more.)
-- reads: a number
run_cmd liftCoreM do
  let _ ← mkFreshId
  addDecl (.defnDecl { name := `without, levelParams := [`u], type := mkConst ``Nat, value := mkNatLit 3, hints := .abbrev, safety := .safe })

-- A program can put one into any part of the scope that it leaves for the commands below.
section
-- reads: a number
run_cmd do
  let n ← liftCoreM mkFreshId
  modifyScope fun s => { s with opts := s.opts.insert `kept.name (.ofName n) }
-- reads: a number
run_cmd do
  let n ← liftCoreM mkFreshId
  modifyScope fun s => { s with openDecls := .explicit `short n :: s.openDecls }
-- reads: a number
run_cmd do
  let n ← liftCoreM mkFreshId
  modifyScope fun s => { s with levelNames := n :: s.levelNames }
-- reads: a number
run_cmd do
  let n ← liftCoreM mkFreshId
  modifyEnv (·.registerNamespace (`Known ++ n))
-- reads: a number
run_cmd do
  let _ ← liftCoreM mkFreshId
  modifyScope fun s => { s with levelNames := `w :: s.levelNames }
end
