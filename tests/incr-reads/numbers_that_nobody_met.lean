-- spec 043 FR38: programs that see where one of their fresh names is without meeting it, or make a name themselves and see its number: each is noted, whatever
-- numbers it gets. (By perf-jit and perf-elab-kernel, who read the first version: it noted only the keys that a walk met.)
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

def hashMapFirst : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  m := m.insert `a 0
  for n in ← fresh 2 do m := m.insert n m.size
  for (_, v) in m do return toString v
  return ""
-- reads: a number
ask hashMapFirst
-- reads: a number
ask hashMapFirst
-- reads: a number
ask hashMapFirst

def hashSetFirst : CoreM String := do
  let mut m : Std.HashSet Name := {}
  m := m.insert `a
  for n in ← fresh 2 do m := m.insert n
  for n in m do return toString (n == `a)
  return ""
-- reads: a number
ask hashSetFirst
-- reads: a number
ask hashSetFirst
-- reads: a number
ask hashSetFirst

def hashMapAny : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  m := m.insert `a 0
  let mut seen := #[]
  for n in ← fresh 2 do m := m.insert n m.size
  for (_, v) in m do
    seen := seen.push v
    if v == 0 then break
  return toString seen.size
-- reads: a number
ask hashMapAny
-- reads: a number
ask hashMapAny
-- reads: a number
ask hashMapAny

def persistentFirst : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  m := m.insert `a 0
  for n in ← fresh 2, i in [1:100] do m := m.insert n i
  for (_, v) in m do return toString v
  return ""
-- reads: a number
ask persistentFirst
-- reads: a number
ask persistentFirst
-- reads: a number
ask persistentFirst

def treeMinOld : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  m := m.insert `a 0
  for n in ← fresh 1 do m := m.insert n m.size
  return toString (m.minEntry?.map (·.2))
-- reads: a number
ask treeMinOld
-- reads: a number
ask treeMinOld
-- reads: a number
ask treeMinOld

def treeAtIndex : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  m := m.insert `a 0
  for n in ← fresh 1 do m := m.insert n m.size
  return toString (m.entryAtIdx? 0 |>.map (·.2))
-- reads: a number
ask treeAtIndex
-- reads: a number
ask treeAtIndex
-- reads: a number
ask treeAtIndex

def treeSetMin : CoreM String := do
  let mut m : Std.TreeSet Name Name.quickCmp := {}
  m := m.insert `a
  for n in ← fresh 1 do m := m.insert n
  return toString (m.min? == some `a)
-- reads: a number
ask treeSetMin
-- reads: a number
ask treeSetMin
-- reads: a number
ask treeSetMin

def nameSetAny : CoreM String := do
  let mut m : NameSet := {}
  m := m.insert `a
  for n in ← fresh 1 do m := m.insert n
  let mut k := 0
  for n in m do
    if n == `a then break
    k := k + 1
  return toString k
-- reads: a number
ask nameSetAny
-- reads: a number
ask nameSetAny
-- reads: a number
ask nameSetAny

@[noinline] def nextsHash (r : IO.Ref NameGenerator) : BaseIO UInt64 := do
  let g ← r.get
  r.set g.next
  return g.curr.hash
def hashOfOneThatItMakes : CoreM String := do
  return toString (← nextsHash (← IO.mkRef (← getNGen)))
-- reads: a number
ask hashOfOneThatItMakes
-- reads: a number
ask hashOfOneThatItMakes
-- reads: a number
ask hashOfOneThatItMakes

@[noinline] def currsHash (g : NameGenerator) : UInt64 := g.curr.hash
def hashOfTheCurrent : CoreM String := do
  return toString (currsHash (← getNGen))
-- reads: a number
ask hashOfTheCurrent
-- reads: a number
ask hashOfTheCurrent
-- reads: a number
ask hashOfTheCurrent

def discrKeys : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  return toString (decide (DiscrTree.Key.fvar ⟨a⟩ 0 < DiscrTree.Key.fvar ⟨b⟩ 0))
-- reads: a number
ask discrKeys
-- reads: a number
ask discrKeys
-- reads: a number
ask discrKeys

def nameMapFirst : CoreM String := do
  let mut m : NameMap Nat := {}
  m := m.insert `a 0
  for n in ← fresh 2 do m := m.insert n m.size
  for (_, v) in m do return toString v
  return ""
-- reads: a number
ask nameMapFirst

def treeMin : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  for n in ← fresh 2 do m := m.insert n m.size
  if h : m.isEmpty = false then return toString (m.minEntry h).2
  return ""
-- reads: a number
ask treeMin

def treeMax : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  for n in ← fresh 2 do m := m.insert n m.size
  if h : m.isEmpty = false then return toString (m.maxEntry h).2
  return ""
-- reads: a number
ask treeMax

def treeMinAsked : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  for n in ← fresh 2 do m := m.insert n m.size
  return toString (m.minEntry?.map (·.2))
-- reads: a number
ask treeMinAsked

def treeAbove : CoreM String := do
  let mut m : Std.TreeMap Name Nat Name.quickCmp := {}
  m := m.insert `a 0
  for n in ← fresh 2 do m := m.insert n m.size
  return toString (m.getEntryGE? `b |>.map (·.2))
-- reads: a number
ask treeAbove

def theIndex : CoreM String := do
  return toString (← getNGen).idx
-- reads: no number
ask theIndex

def theIndexIsEven : CoreM String := do
  return toString ((← getNGen).idx % 2 == 0)
-- reads: no number
ask theIndexIsEven

@[noinline] def apply2 (f : α → α → β) (a b : α) : β := f a b
def lowerTermApplied : CoreM String := do
  let a := mkApp (mkConst `f) (mkFVar ⟨← mkFreshId⟩)
  let b := mkApp (mkConst `f) (mkFVar ⟨← mkFreshId⟩)
  return toString (apply2 Expr.lt a b)
-- reads: no number
ask lowerTermApplied

def lowerTermQuicklyApplied : CoreM String := do
  let a := mkApp (mkConst `f) (mkFVar ⟨← mkFreshId⟩)
  let b := mkApp (mkConst `f) (mkFVar ⟨← mkFreshId⟩)
  return toString (apply2 Expr.quickLt a b)
-- reads: a number
ask lowerTermQuicklyApplied

def termsSorted : CoreM String := do
  let mut es := #[]
  for n in ← fresh 3 do es := es.push (mkApp (mkConst `f) (mkFVar ⟨n⟩))
  let s := es.qsort Expr.lt
  return toString (s[0]?.map (es.idxOf? ·))
-- reads: a number
ask termsSorted

@[noinline, nospecialize] def foldWith {m : Type → Type} [Monad m] (p : PersistentHashMap Name Nat) (f : Unit → Name → Nat → m Unit) : m Unit := p.foldlM f ()
def persistentFoldEndsAtTheFirst : CoreM String := do
  let mut p : PersistentHashMap Name Nat := {}
  for n in ← fresh 3, i in [1:100] do p := p.insert n i
  match foldWith (m := Except Nat) p (fun _ _ v => throw v) with
  | .error v => return toString v
  | .ok _ => return ""
-- reads: a number
ask persistentFoldEndsAtTheFirst

@[noinline, nospecialize] def foldAll {m : Type → Type} [Monad m] (p : PersistentHashMap Name Nat) (f : Nat → Name → Nat → m Nat) : m Nat := p.foldlM f 0
def persistentFoldOfAll : CoreM String := do
  let mut p : PersistentHashMap Name Nat := {}
  for n in ← fresh 3, i in [1:100] do p := p.insert n i
  match foldAll (m := Except Nat) p (fun s _ v => return 10 * s + v) with
  | .error v => return toString v
  | .ok v => return toString v
-- reads: a number
ask persistentFoldOfAll

@[noinline, nospecialize] def forAll {m : Type → Type} [Monad m] (p : PersistentHashMap Name Nat) (f : Name → Nat → m Unit) : m Unit := p.forM f
def persistentForAll : CoreM String := do
  let mut p : PersistentHashMap Name Nat := {}
  for n in ← fresh 3, i in [1:100] do p := p.insert n i
  let ((), s) := (forAll (m := StateM Nat) p (fun _ v => modify (10 * · + v))).run 0
  return toString s
-- reads: a number
ask persistentForAll

@[noinline, nospecialize] def foldWithH {m : Type → Type} [Monad m] (p : Std.HashMap Name Nat) (f : Unit → Name → Nat → m Unit) : m Unit := p.foldM f ()
def hashMapFoldEndsAtTheFirst : CoreM String := do
  let mut p : Std.HashMap Name Nat := {}
  for n in ← fresh 3, i in [1:100] do p := p.insert n i
  match foldWithH (m := Except Nat) p (fun _ _ v => throw v) with
  | .error v => return toString v
  | .ok _ => return ""
-- reads: a number
ask hashMapFoldEndsAtTheFirst

@[noinline, nospecialize] def foldWithT {m : Type → Type} [Monad m] (p : Std.TreeMap Name Nat Name.quickCmp) (f : Unit → Name → Nat → m Unit) : m Unit := p.foldlM f ()
def treeFoldEndsAtTheFirst : CoreM String := do
  let mut p : Std.TreeMap Name Nat Name.quickCmp := {}
  for n in ← fresh 3, i in [1:100] do p := p.insert n i
  match foldWithT (m := Except Nat) p (fun _ _ v => throw v) with
  | .error v => return toString v
  | .ok _ => return ""
-- reads: a number
ask treeFoldEndsAtTheFirst

def levelsNormal : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  return toString (Level.normLt (.mvar ⟨a⟩) (.mvar ⟨b⟩))
-- reads: a number
ask levelsNormal

def levelMax : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  let l := (mkLevelMax (.mvar ⟨a⟩) (.mvar ⟨b⟩)).normalize
  match l with
  | .max x _ => return toString (x == .mvar ⟨a⟩)
  | _ => return ""
-- reads: no number
ask levelMax

abbrev T := Std.TreeMap Name Nat Name.quickCmp

/-! A map that a call has just made, looked at in the same function. -/

def leastOfTwo : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  let t : T := (({} : T).insert a 1).insert b 2
  return match t.minKey? with | some k => toString (k == a) | none => ""
-- reads: a number
ask leastOfTwo

def rootOfTwo : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  match ((({} : T).insert a 1).insert b 2).inner.inner with
  | .inner _ _ _ .leaf _ => return "left empty"
  | .inner .. => return "left full"
  | .leaf => return ""
-- reads: a number
ask rootOfTwo

def rootOfThree : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  let c ← mkFreshId
  match (((({} : T).insert a 1).insert b 2).insert c 3).inner.inner with
  | .inner _ _ v _ _ => return toString v
  | .leaf => return ""
-- reads: a number
ask rootOfThree

@[noinline] def mapOf (a b : Name) (x y : Nat) : T := (({} : T).insert a x).insert b y
def leastOfACall : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  return match (mapOf a b 1 2).inner.inner with
    | .inner _ _ _ .leaf _ => "left empty"
    | .inner .. => "left full"
    | .leaf => ""
-- reads: a number
ask leastOfACall

def leastProvedPart (t : T) (h : t.isEmpty = false) : Name := t.minKey h
axiom full : ∀ t : T, t.isEmpty = false
def leastByAnAxiom : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  return toString (leastProvedPart (mapOf a b 1 2) (full _) == a)
-- reads: a number
ask leastByAnAxiom

def leastOfTheRight : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  return toString ((mapOf a b 1 2).maxKey (full _) == a)
-- reads: a number
ask leastOfTheRight

def minViewOfIt : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  match (mapOf a b 1 2).inner.inner with
  | .inner _ _ _ l _ => return if l.isEmpty then "empty" else "full"
  | .leaf => return ""
-- reads: a number
ask minViewOfIt

def bucketOf (m : Std.HashMap Name Nat) : Option Nat := m.inner.1.buckets.findIdx? fun l => match l with | .nil => false | _ => true
def whichBucket : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  m := m.insert (← mkFreshId) 1
  return toString (bucketOf m)
-- reads: a number
ask whichBucket

def isTheFirstBucketEmpty : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  for n in ← fresh 12 do m := m.insert n 1
  return match m.inner.1.buckets[0]? with
    | some Std.DHashMap.Internal.AssocList.nil => "empty"
    | _ => "full"
-- reads: a number
ask isTheFirstBucketEmpty

def howManyEmpty : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  for n in ← fresh 6 do m := m.insert n 1
  return toString (m.inner.1.buckets.foldl (fun s l => match l with | .nil => s + 1 | _ => s) 0)
-- reads: a number
ask howManyEmpty

def firstOfItsOwn : CoreM String := do
  let a ← mkFreshId
  let b ← mkFreshId
  let m : Std.HashMap Name Nat := ((({} : Std.HashMap Name Nat).insert a 1).insert b 2)
  for (_, v) in m do return toString v
  return ""
-- reads: a number
ask firstOfItsOwn

def iterated : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  m := m.insert `a 0
  for n in ← fresh 3 do m := m.insert n m.size
  for (_, v) in m.iter do return toString v
  return ""
-- reads: a number
ask iterated

def anyOfThem : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  m := m.insert `a 0
  for n in ← fresh 3 do m := m.insert n m.size
  let r ← IO.mkRef 0
  for (n, _) in m do
    r.modify (· + 1)
    if n == `a then break
  return toString (← r.get)
-- reads: a number
ask anyOfThem

def persistentNode : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  for n in ← fresh 1 do m := m.insert n 1
  match m.root with
  | .entries es => return toString (es.findIdx? fun e => match e with | .null => false | _ => true)
  | .collision .. => return ""
-- reads: a number
ask persistentNode

def persistentFirstEmpty : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  for n in ← fresh 20 do m := m.insert n 1
  match m.root with
  | .entries es => return match es[0]? with | some PersistentHashMap.Entry.null => "empty" | _ => "full"
  | .collision .. => return ""
-- reads: a number
ask persistentFirstEmpty

def sizeOfTheLeft : CoreM String := do
  let mut m : T := {}
  m := m.insert `a 0
  for n in ← fresh 2 do m := m.insert n m.size
  match m.inner.inner with
  | .inner _ _ _ l _ => return toString l.size
  | .leaf => return ""
-- reads: a number
ask sizeOfTheLeft

def rankOfAnOldOne : CoreM String := do
  let mut m : T := {}
  for n in [`a, `b, `c] do m := m.insert n 0
  for n in ← fresh 1 do m := m.insert n 1
  return toString (m.foldl (fun (s, found) k _ => if found then (s, found) else if k == `b then (s, true) else (s + 1, found)) (0, false)).1
-- reads: a number
ask rankOfAnOldOne

def lookedOnly : CoreM String := do
  let mut m : T := {}
  for n in [`a, `b, `c] do m := m.insert n 0
  for n in ← fresh 1 do m := m.insert n 1
  return toString (m.get? `b)
-- reads: no number
ask lookedOnly


/-! On another thread, and later. -/

def onATask : CoreM String := do
  let n ← mkFreshId
  let t := Task.spawn fun _ => n.hash
  return toString t.get
-- reads: a number
ask onATask

def onATaskOfIO : CoreM String := do
  let n ← mkFreshId
  let t ← IO.asTask (return toString n.hash)
  match t.get with
  | .ok s => return s
  | .error _ => return ""
-- reads: a number
ask onATaskOfIO

def onAMappedTask : CoreM String := do
  let n ← mkFreshId
  let t := (Task.spawn fun _ => n).map fun n => if n.hash % 2 == 0 then "even" else "odd"
  return t.get
-- reads: a number
ask onAMappedTask

def inAThunk : CoreM String := do
  let n ← mkFreshId
  let t := Thunk.mk fun _ => n.hash
  return toString t.get
-- reads: a number
ask inAThunk

def inAThunkOfAName : CoreM String := do
  let g ← getNGen
  let t := Thunk.mk fun _ => g.curr
  return toString (hash t.get)
-- reads: a number
ask inAThunkOfAName

def orderOnATask : CoreM String := do
  let ns ← fresh 3
  let t := Task.spawn fun _ => (ns.qsort Name.quickLt)[0]!
  return toString (ns.idxOf? t.get)
-- reads: a number
ask orderOnATask


/-! Text. -/

def textOfATerm : CoreM String := return toString (mkFVar ⟨← mkFreshId⟩)
-- reads: a number
ask textOfATerm

def debugTextOfATerm : CoreM String := return (mkFVar ⟨← mkFreshId⟩).dbgToString
-- reads: a number
ask debugTextOfATerm

def reprOfATerm : CoreM String := return toString (repr (mkFVar ⟨← mkFreshId⟩))
-- reads: a number
ask reprOfATerm

def textOfALevel : CoreM String := return toString (Level.mvar ⟨← mkFreshId⟩)
-- reads: a number
ask textOfALevel

def textOfAMetavariable : CoreM String := return toString (← (ppExpr (mkMVar ⟨← mkFreshId⟩)).run' {})
-- reads: a number
ask textOfAMetavariable

def textAsJson : CoreM String := return (toJson (← mkFreshId)).compress
-- reads: a number
ask textAsJson

def textOfSyntax : CoreM String := return toString (mkIdent (← mkFreshId)).raw
-- reads: a number
ask textOfSyntax

def textOfSyntaxFormatted : CoreM String := return toString (repr (mkIdent (← mkFreshId)).raw)
-- reads: a number
ask textOfSyntaxFormatted

def lengthOfItsText : CoreM String := return toString (← mkFreshId).toString.length
-- reads: a number
ask lengthOfItsText

def asAJsonKey : CoreM String := do
  let s := toExpr (← mkFreshId)
  return toString (s.hash % 2)
-- reads: a number
ask asAJsonKey

def messageOfIt : CoreM String := do
  let m := m!"{Expr.fvar ⟨← mkFreshId⟩}"
  m.toString
-- reads: a number
ask messageOfIt

def messageOfAName : CoreM String := do (m!"{← mkFreshId}").toString
-- reads: a number
ask messageOfAName

def messageOfAGoal : CoreM String := do
  let m ← (mkFreshExprMVar (mkConst ``True)).run' {}
  (m!"{m}").toString
-- reads: a number
ask messageOfAGoal

def userFacingName : CoreM String := return toString ((← mkFreshId).eraseMacroScopes)
-- reads: a number
ask userFacingName

def mangled : CoreM String := return (← mkFreshId).mangle
-- reads: a number
ask mangled


/-! Lean's own structures that go by hashes. -/

def tree (own : Nat) : MetaM (DiscrTree Nat) := do
  let mut t : DiscrTree Nat := {}
  let mut k := 0
  for n in ← fresh own do
    t := t.insertKeyValue #[.const ``Nat.succ 1, .fvar ⟨n⟩ 0] k
    k := k + 1
  return t
def discrWalk : CoreM String := do return toString (← (do return (← tree 3).fold (init := #[]) fun a _ v => a.push v : MetaM _).run' {})
-- reads: a number
ask discrWalk

def discrValues : CoreM String := do return toString (← (do return (← tree 3).values : MetaM _).run' {})
-- reads: a number
ask discrValues

def discrFormat : CoreM String := do return toString (← (do return (toString (format (← tree 3))).length : MetaM _).run' {})
-- reads: a number
ask discrFormat

def localContextWalk : CoreM String := do
  let mut l : LocalContext := {}
  for n in ← fresh 3 do l := l.mkLocalDecl ⟨n⟩ `x (mkConst ``Nat)
  return toString (l.fvarIdToDecl.toList.map (·.2.index))
-- reads: a number
ask localContextWalk

def localContextFirst : CoreM String := do
  let mut l : LocalContext := {}
  for n in ← fresh 3 do l := l.mkLocalDecl ⟨n⟩ `x (mkConst ``Nat)
  for (_, d) in l.fvarIdToDecl do return toString d.index
  return ""
-- reads: a number
ask localContextFirst

def metavariablesWalk : CoreM String := do
  let (_, s) ← (do for _ in [0:3] do discard <| mkFreshExprMVar (mkConst ``Nat) : MetaM Unit).run {} {}
  return toString (s.mctx.decls.toList.map (·.2.index))
-- reads: a number
ask metavariablesWalk

def collectedVariables : CoreM String := do
  let ns ← fresh 3
  let e := ns.foldl (fun e n => mkApp e (mkFVar ⟨n⟩)) (mkConst `f)
  let s := collectFVars {} e
  return toString (s.fvarSet.toList.map fun x => ns.idxOf? x.name)
-- reads: a number
ask collectedVariables

def collectedFirst : CoreM String := do
  let ns ← fresh 3
  let e := ns.foldl (fun e n => mkApp e (mkFVar ⟨n⟩)) (mkConst `f)
  let s := collectFVars {} e
  for x in s.fvarSet do return toString (ns.idxOf? x.name)
  return ""
-- reads: a number
ask collectedFirst

def levelsOrder : CoreM String := do
  let ns ← fresh 2
  return toString (Level.normLt (.param ns[0]!) (.param ns[1]!))
-- reads: a number
ask levelsOrder

def acOrder : CoreM String := do
  let ns ← fresh 2
  let l := ns.foldl (fun (l : LocalContext) n => l.mkLocalDecl ⟨n⟩ `x (mkConst ``Nat)) {}
  return toString (← ((acLt (mkFVar ⟨ns[0]!⟩) (mkFVar ⟨ns[1]!⟩)).run' { lctx := l } : CoreM Bool))
-- reads: no number
ask acOrder

def sortedNames : CoreM String := do
  let ns ← fresh 3
  return toString (ns.idxOf? (ns.insertionSort Name.quickLt)[0]!)
-- reads: a number
ask sortedNames

def sortedList : CoreM String := do
  let ns ← fresh 3
  return toString (ns.idxOf? (ns.toList.mergeSort fun a b => !(Name.quickLt b a))[0]!)
-- reads: a number
ask sortedList

def quickCmpOfTerms : CoreM String := do
  let ns ← fresh 2
  return toString ((mkFVar ⟨ns[0]!⟩).quickComp (mkFVar ⟨ns[1]!⟩)).isLT
-- reads: a number
ask quickCmpOfTerms

def compareNames : CoreM String := do
  let ns ← fresh 2
  return toString (compareOn (β := Name) (ord := ⟨Name.quickCmp⟩) id ns[0]! ns[1]!).isLT
-- reads: a number
ask compareNames


/-! Global references, a map that's kept from an earlier command, and a hash made by a function that's given. -/

initialize theName : IO.Ref Name ← IO.mkRef .anonymous
@[noinline] def hashOfTheGlobal (r : IO.Ref Name) : BaseIO UInt64 := return (← r.get).hash
def ofAReference : CoreM String := do
  let r ← IO.mkRef (← mkFreshId)
  return toString (← hashOfTheGlobal r)
-- reads: a number
ask ofAReference

@[noinline] def hashThroughAnAction (r : BaseIO Name) : BaseIO UInt64 := return (← r).hash
def ofAnAction : CoreM String := do
  let r ← IO.mkRef (← getNGen)
  return toString (← hashThroughAnAction do let g ← r.get; r.set g.next; return g.curr)
-- reads: a number
ask ofAnAction

@[noinline] def hashOfAFunctionsResult (f : Unit → Name) : UInt64 := (f ()).hash
def ofAFunction : CoreM String := do
  let g ← getNGen
  return toString (hashOfAFunctionsResult fun _ => g.curr)
-- reads: a number
ask ofAFunction

def ofAFunctionOfAnother : CoreM String := do
  let i := (← getNGen).idx
  return toString (hashOfAFunctionsResult fun _ => .num `_uniq i)
-- reads: a number
ask ofAFunctionOfAnother

@[noinline] def hashOfAll (g : NameGenerator) : Nat → UInt64 → UInt64
  | 0, h => h
  | k+1, h => hashOfAll g.next k (mixHash h g.curr.hash)
def ofALoop : CoreM String := do return toString (hashOfAll (← getNGen) 3 7)
-- reads: a number
ask ofALoop

@[noinline] def boxedHash (g : NameGenerator) : UInt64 × Nat := (g.curr.hash, 1)
def ofAPair : CoreM String := do return toString (boxedHash (← getNGen)).1
-- reads: a number
ask ofAPair

structure WithHash where
  n : Name
  h : UInt64 := n.hash
def ofAField : CoreM String := do
  let w : WithHash := { n := ← mkFreshId }
  return toString w.h
-- reads: a number
ask ofAField

@[noinline] def usizeOf (g : NameGenerator) : USize := g.curr.hash.toUSize
def ofAUSize : CoreM String := do return toString (usizeOf (← getNGen))
-- reads: a number
ask ofAUSize

@[noinline] def u32Of (g : NameGenerator) : UInt32 := g.curr.hash.toUInt32
def ofAUInt32 : CoreM String := do return toString (u32Of (← getNGen))
-- reads: a number
ask ofAUInt32

def lastDigitOfATerm : CoreM String := return toString (toString (mkFVar ⟨← mkFreshId⟩)).back
-- reads: a number
ask lastDigitOfATerm

def lengthOfAMessage : CoreM String := do return toString (((← (m!"{Expr.fvar ⟨← mkFreshId⟩}").toString).toList.map (·.toNat)).foldl (· + ·) 0)
-- reads: a number
ask lengthOfAMessage

def mangledsHash : CoreM String := return toString ((← mkFreshId).mangle.hash % 7)
-- reads: a number
ask mangledsHash


/-! Lean's own functions that go through a map in Rust here. -/

def persistentStats : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  for n in ← fresh 40 do m := m.insert n 1
  return toString m.stats.numNodes
-- reads: a number
ask persistentStats

def persistentMapped : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  for n in ← fresh 40, i in [0:40] do m := m.insert n i
  let (_, last) := (m.mapM fun v => (do modify (· * 3 + v); return v : StateM Nat Nat)).run 0
  return toString last
-- reads: a number
ask persistentMapped

def persistentIterated : CoreM String := do
  let mut m : PersistentHashMap Name Nat := {}
  m := m.insert `a 0
  for n in ← fresh 4 do m := m.insert n 1
  for (_, v) in m.iter do return toString v
  return ""
-- reads: a number
ask persistentIterated

set_option linter.deprecated false in
def redBlackLeast : CoreM String := do
  let mut m : RBMap Name Nat Name.quickCmp := {}
  m := m.insert `a 0
  for n in ← fresh 1 do m := m.insert n 1
  return toString (m.min.map (·.2))
-- reads: a number
ask redBlackLeast

set_option linter.deprecated false in
def redBlackDepth : CoreM String := do
  let mut m : RBMap Name Nat Name.quickCmp := {}
  for n in ← fresh 40 do m := m.insert n 1
  return toString (m.depth Nat.max)
-- reads: a number
ask redBlackDepth

set_option linter.deprecated false in
def redBlackFound : CoreM String := do
  let mut m : RBMap Name Nat Name.quickCmp := {}
  for n in ← fresh 9 do m := m.insert n 1
  m := m.insert `a 0
  return toString (m.find? `a)
-- reads: no number
ask redBlackFound

def lengthOfABucket : CoreM String := do
  let mut m : Std.HashMap Name Nat := {}
  for n in ← fresh 6 do m := m.insert n 1
  return toString (m.inner.1.buckets.map (·.length))
-- reads: a number
ask lengthOfABucket
