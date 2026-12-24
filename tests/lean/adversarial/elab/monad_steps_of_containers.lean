/-
spec 002 FR36: what the loops of Lean's containers ask of a `Monad`, in order, written down by one that keeps no law. Lean goes
through a tree with a loop at each level, and each has a `pure` at its end and `bind`s of its own. A class's field holds each
function: called by name, the compiler makes a copy of it and slean's own code isn't reached.
-/
import Lean
open Lean Elab

structure Log (α : Type) where
  log : String
  val : α
instance : Monad Log where
  pure x := ⟨"p", x⟩
  bind x f := let y := f x.val; ⟨s!"b({x.log},{y.log})", y.val⟩
  map f x := ⟨s!"m({x.log})", f x.val⟩
  mapConst a x := ⟨s!"c({x.log})", a⟩
  seq f x := let y := x (); ⟨s!"s({f.log},{y.log})", f.val y.val⟩
  seqLeft x y := let y := y (); ⟨s!"l({x.log},{y.log})", x.val⟩
  seqRight x y := let y := y (); ⟨s!"r({x.log},{y.log})", y.val⟩
def step {α : Type} (s : String) (a : α) : Log α := ⟨s, a⟩
/-- A short log as it is, a long one by its length and hash. -/
def say [ToString α] (what : String) (x : Log α) : IO Unit :=
  let log := if x.log.length ≤ 160 then x.log else s!"{x.log.length} characters, {hash x.log}"
  IO.println s!"{what}: {x.val} {log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩

abbrev Loop (m : Type → Type) (α : Type) := α → (Nat → Nat → m Nat) → m Nat
abbrev Each (m : Type → Type) (α : Type) := α → (Nat → m PUnit) → m PUnit
class Arrays (m : Type → Type) where
  foldlM : PersistentArray Nat → (Nat → Nat → m Nat) → Nat → Nat → m Nat
  foldrM : Loop m (PersistentArray Nat)
  forM : PersistentArray Nat → (Nat → m PUnit) → Nat → m PUnit
  forMFrom0 : Each m (PersistentArray Nat)
  anyM : PersistentArray Nat → (Nat → m Bool) → m Bool
  findSomeM? : PersistentArray Nat → (Nat → m (Option Nat)) → m (Option Nat)
  findSomeRevM? : PersistentArray Nat → (Nat → m (Option Nat)) → m (Option Nat)
  forIn : PersistentArray Nat → Nat → (Nat → Nat → m (ForInStep Nat)) → m Nat
  mapM : PersistentArray Nat → (Nat → m Nat) → m (PersistentArray Nat)
instance arrays {m : Type → Type} [Monad m] : Arrays m where
  foldlM t f init start := t.foldlM f init start
  foldrM t f := t.foldrM f 0
  forM t f start := t.forM f start
  forMFrom0 := PersistentArray.forMFrom0
  anyM := PersistentArray.anyM
  findSomeM? := PersistentArray.findSomeM?
  findSomeRevM? := PersistentArray.findSomeRevM?
  forIn t init f := PersistentArray.forIn t init f
  mapM t f := t.mapM f

@[noinline, nospecialize] def onArrays (l : Arrays Log) (n : Nat) (t : PersistentArray Nat) : IO Unit := do
  IO.println s!"an array of {n}"
  for start in [0, 1, 32, 33, n - 1, n, n + 40] do
    say s!"foldlM {start}" (l.foldlM t (fun s x => step s!"{x}" (s * 3 + x)) 1 start)
    say s!"forM {start}" (l.forM t (fun x => step s!"{x}" ⟨⟩) start)
  say "foldrM" (l.foldrM t fun x s => step s!"{x}" (s * 3 + x))
  say "forMFrom0" (l.forMFrom0 t fun x => step s!"{x}" ⟨⟩)
  for at_ in [0, 5, 31, 32, 40, 2000] do
    say s!"anyM {at_}" (l.anyM t fun x => step s!"{x}" (x == at_))
    say s!"findSomeM? {at_}" (l.findSomeM? t fun x => step s!"{x}" (if x == at_ then some (x + 1) else none))
    say s!"findSomeRevM? {at_}" (l.findSomeRevM? t fun x => step s!"{x}" (if x == at_ then some (x + 1) else none))
    say s!"forIn {at_}" (l.forIn t 1 fun x s => step s!"{x}" (if x == at_ then .done (s + x) else .yield (s * 3 + x)))
  let u := l.mapM t fun x => step s!"{x}" (x * 2)
  say "mapM" ⟨u.log, u.val.toList⟩

class Maps (m : Type → Type) where
  foldlM : PersistentHashMap Nat Nat → (Nat → Nat → Nat → m Nat) → Nat → m Nat
  forM : PersistentHashMap Nat Nat → (Nat → Nat → m PUnit) → m PUnit
  forIn : PersistentHashMap Nat Nat → Nat → (Nat × Nat → Nat → m (ForInStep Nat)) → m Nat
  mapM : PersistentHashMap Nat Nat → (Nat → m Nat) → m (PersistentHashMap Nat Nat)
  setFoldM : PersistentHashSet Nat → (Nat → Nat → m Nat) → Nat → m Nat
  stagedFoldM : SMap Nat Nat → (Nat → Nat → Nat → m Nat) → Nat → m Nat
  stagedForM : SMap Nat Nat → (Nat → Nat → m PUnit) → m PUnit
  redBlackFoldM : RBMap Nat Nat compare → (Nat → Nat → Nat → m Nat) → Nat → m Nat
  redBlackForM : RBMap Nat Nat compare → (Nat → Nat → m PUnit) → m PUnit
  redBlackForIn : RBMap Nat Nat compare → Nat → (Nat × Nat → Nat → m (ForInStep Nat)) → m Nat
  treeFoldM : RBTree Nat compare → (Nat → Nat → m Nat) → Nat → m Nat
  treeForM : RBTree Nat compare → (Nat → m PUnit) → m PUnit
  prefixFoldM : PrefixTree Nat Nat compare → (Nat → Nat → m Nat) → Nat → m Nat
  prefixForM : PrefixTree Nat Nat compare → (Nat → m PUnit) → m PUnit
  prefixFoldMatchingM : PrefixTree Nat Nat compare → List Nat → Nat → (Nat → Nat → m Nat) → m Nat
  prefixForMatchingM : PrefixTree Nat Nat compare → List Nat → (Nat → m PUnit) → m PUnit
  trieFoldM : NameTrie Nat → Nat → (Nat → Nat → m Nat) → m Nat
  trieFoldMatchingM : NameTrie Nat → Name → Nat → (Nat → Nat → m Nat) → m Nat
set_option linter.deprecated false in
instance maps {m : Type → Type} [Monad m] : Maps m where
  foldlM t f init := t.foldlM f init
  forM t f := t.forM f
  forIn t init f := PersistentHashMap.forIn t init f
  mapM t f := t.mapM f
  setFoldM t f init := t.foldM f init
  stagedFoldM t f init := t.foldM f init
  stagedForM t f := t.forM f
  redBlackFoldM t f init := t.foldM f init
  redBlackForM t f := t.forM f
  redBlackForIn t init f := RBMap.forIn t init f
  treeFoldM t f init := t.foldM f init
  treeForM t f := t.forM f
  prefixFoldM t f init := t.foldM init f
  prefixForM t f := t.forM f
  prefixFoldMatchingM t k init f := t.foldMatchingM k init f
  prefixForMatchingM t k f := t.forMatchingM k f
  trieFoldM t init f := t.foldM init f
  trieFoldMatchingM t k init f := t.foldMatchingM k init f

/-- A map's nodes by a hash of three values: keys meet in one node, and past its last level in a collision node. -/
def crowded (keys : List Nat) : PersistentHashMap.Node Nat Nat :=
  let _ : Hashable Nat := ⟨fun k => (k % 3).toUInt64⟩
  (keys.foldl (fun m k => m.insert k (k + 1)) (PersistentHashMap.empty : PersistentHashMap Nat Nat)).root
set_option linter.deprecated false in
@[noinline, nospecialize] def onMaps (l : Maps Log) (n : Nat) : IO Unit := do
  IO.println s!"maps of {n}"
  let keys := (List.range n).map (· * 7 % 101)
  let h : PersistentHashMap Nat Nat := keys.foldl (fun m k => m.insert k (k + 1)) {}
  let c : PersistentHashMap Nat Nat := ⟨crowded keys⟩
  let f := fun s k v => step s!"{k}" (s * 3 + k + v)
  for (name, m) in [("", h), ("collisions ", c)] do
    say s!"{name}foldlM" (l.foldlM m f 1)
    say s!"{name}forM" (l.forM m fun k _ => step s!"{k}" ⟨⟩)
    for at_ in [0, 14, 200] do
      say s!"{name}forIn {at_}" (l.forIn m 1 fun (k, v) s => step s!"{k}" (if k == at_ then .done (s + v) else .yield (s * 3 + v)))
    let u := l.mapM m fun v => step s!"{v}" (v * 2)
    say s!"{name}mapM" ⟨u.log, u.val.toList⟩
  let s : PersistentHashSet Nat := keys.foldl (·.insert ·) {}
  say "set foldM" (l.setFoldM s (fun s k => step s!"{k}" (s * 3 + k)) 1)
  for switch in [0, 2, n] do
    let m : SMap Nat Nat := ((List.range n).zip keys).foldl (fun m (i, k) => (if i == switch then m.switch else m).insert k (k + 1)) {}
    say s!"staged foldM {switch}" (l.stagedFoldM m f 1)
    say s!"staged forM {switch}" (l.stagedForM m fun k _ => step s!"{k}" ⟨⟩)
  let r : RBMap Nat Nat compare := keys.foldl (fun m k => m.insert k (k + 1)) {}
  say "red-black foldM" (l.redBlackFoldM r f 1)
  say "red-black forM" (l.redBlackForM r fun k _ => step s!"{k}" ⟨⟩)
  say "red-black forIn" (l.redBlackForIn r 1 fun (k, v) s => step s!"{k}" (if k == 14 then .done (s + v) else .yield (s * 3 + v)))
  let t : RBTree Nat compare := keys.foldl (·.insert ·) {}
  say "red-black set foldM" (l.treeFoldM t (fun s k => step s!"{k}" (s * 3 + k)) 1)
  say "red-black set forM" (l.treeForM t fun k => step s!"{k}" ⟨⟩)
  let p : PrefixTree Nat Nat compare := keys.foldl (fun m k => m.insert [k % 3, k % 2, k] k) .empty
  say "prefix tree foldM" (l.prefixFoldM p (fun x s => step s!"{x}" (s * 3 + x)) 1)
  say "prefix tree forM" (l.prefixForM p fun x => step s!"{x}" ⟨⟩)
  for k in [[], [1], [2, 1], [5]] do
    say s!"prefix tree foldMatchingM {k}" (l.prefixFoldMatchingM p k 1 fun x s => step s!"{x}" (s * 3 + x))
    say s!"prefix tree forMatchingM {k}" (l.prefixForMatchingM p k fun x => step s!"{x}" ⟨⟩)
  let q : NameTrie Nat := keys.foldl (fun m k => m.insert (.num (.str .anonymous s!"a{k % 3}") k) k) .empty
  say "name trie foldM" (l.trieFoldM q 1 fun x s => step s!"{x}" (s * 3 + x))
  say "name trie foldMatchingM" (l.trieFoldMatchingM q `a1 1 fun x s => step s!"{x}" (s * 3 + x))

class Contexts (m : Type → Type) where
  foldlM : LocalContext → (Nat → LocalDecl → m Nat) → Nat → Nat → m Nat
  foldrM : LocalContext → (LocalDecl → Nat → m Nat) → Nat → m Nat
  findDeclM? : LocalContext → (LocalDecl → m (Option Nat)) → m (Option Nat)
  findDeclRevM? : LocalContext → (LocalDecl → m (Option Nat)) → m (Option Nat)
  messages : MessageLog → (Message → m Unit) → m Unit
  infos : InfoTree → (ContextInfo → Info → Nat → m Nat) → Nat → m Nat
instance contexts {m : Type → Type} [Monad m] : Contexts m where
  foldlM l f init start := l.foldlM f init start
  foldrM l f init := l.foldrM f init
  findDeclM? l f := l.findDeclM? f
  findDeclRevM? l f := l.findDeclRevM? f
  messages l f := l.forM f
  infos t f init := t.foldInfoM f init

@[noinline, nospecialize] def onContexts (l : Contexts Log) (n : Nat) : IO Unit := do
  IO.println s!"a context of {n}"
  let v := fun i => (⟨.num `x i⟩ : FVarId)
  let c : LocalContext := (List.range n).foldl (fun c i => c.mkLocalDecl (v i) (.num `x i) (.sort 0)) {}
  -- every third declaration is a hole
  let c := (List.range n).foldl (fun c i => if i % 3 == 1 then c.erase (v i) else c) c
  let f := fun s (d : LocalDecl) => step s!"{d.index}" (s * 3 + d.index)
  for start in [0, 2, 33, n] do
    say s!"foldlM {start}" (l.foldlM c f 1 start)
  say "foldrM" (l.foldrM c (fun d s => f s d) 1)
  for at_ in [0, 3, 33, 500] do
    let g := fun (d : LocalDecl) => step s!"{d.index}" (if d.index == at_ then some at_ else none)
    say s!"findDeclM? {at_}" (l.findDeclM? c g)
    say s!"findDeclRevM? {at_}" (l.findDeclRevM? c g)
  let log : MessageLog := (List.range n).foldl (fun m i => m.add { fileName := "", pos := ⟨i, 0⟩, data := "" }) {}
  say "messages" (l.messages log fun m => step s!"{m.pos.line}" ())

structure Mark where
deriving TypeName
/-- Info trees of width `n` and depth `d`, with a context above the first node only. -/
def tree (n : Nat) : Nat → InfoTree
  | 0 => .hole ⟨`h⟩
  | d + 1 => .node (.ofCustomInfo ⟨.missing, .mk Mark.mk⟩) ((List.range n).foldl (fun t i => t.push (tree i d)) {})
def treeWithContext (n d : Nat) : IO InfoTree := do
  let env ← mkEmptyEnvironment
  return .context (.commandCtx { env, fileMap := default, ngen := {} }) (tree n d)
@[noinline, nospecialize] def onInfos (l : Contexts Log) (n d : Nat) : IO Unit := do
  say s!"info tree {n} {d}" (l.infos (← treeWithContext n d) (fun _ i s => step (if i matches .ofCustomInfo _ then "i" else "?") (s + 1)) 0)
  say s!"info tree {n} {d} without its context" (l.infos (tree n d) (fun _ _ s => step "i" (s + 1)) 0)

#eval for n in [0, 1, 3, 32, 33, 40, 70, 1024, 1057, 1100] do onArrays arrays n ((List.range n).foldl (·.push ·) {})
#eval for n in [0, 1, 2, 3, 7, 40] do onMaps maps n
#eval for n in [0, 1, 2, 5, 33, 40, 100] do onContexts contexts n
#eval for (n, d) in [(0, 0), (0, 1), (1, 2), (3, 2), (4, 3)] do onInfos contexts n d
