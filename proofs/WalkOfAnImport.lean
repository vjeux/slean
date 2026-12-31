/-!
# An import's walk over its modules, by numbers (spec 012 FR2)

`importModulesCore` (Lean/Environment.lean) goes through the imports of a file and of all modules below it. It leaves which modules the import has, in
which order, with which flags, and the parts that it read of each. It looks each module up by its name, reads its parts where it comes to it, and
changes its map again wherever a module's flags are raised. Ours (`import_walk.rs`) goes the same way over the modules' numbers. It asks what
a pack says of a module's parts and imports without building any of it, builds all that isn't built when the walk is over, and then makes the map and the
list of names once.

What has to hold: **both leave the same modules in the same order, each with the same flags and the same parts, and the same map, bucket for
bucket; and both end without an error, or with the same one.** An error leaves a state as well: a program that catches it goes on from there, or
makes an environment of it. `leanGo` is `importModulesCore.go`, line by line as in its source, and `ourGo` is ours. `walk_same` says it of all of the
import, for every graph, circles too, and any number of steps. `map_same`: the map made once has the buckets of the one that Lean changes module by
module, each with its entries in the same order, whatever the names' hashes are and wherever a map grows.

* **Built afterwards.** Lean reads a module's parts where it comes to the module, ours builds a pack's when the walk is over. Where all that it took
  can be built, that's the same walk, with the same error or without one (`lazy_same`). Where something can't be built, Lean's walk ended there
  already: then ours is gone once more, and each module is built where Lean reads it (`go_same`). A control has what the first one would say there:
  another error, and modules that Lean never came to (`Controls.the_walk_goes_on_past_what_cannot_be_built`).
* **Fewer parts.** Of a module in a pack ours has only the parts that an import may ask for, as `getData?` does (spec 017 FR65; `IsTaken`): the walk goes by none of the
  others (`main_of_few`).
* **Asked again.** Where a module comes up once more, Lean loads again what it had found nothing of, a module's code that isn't there, though no
  flag changes; ours doesn't. It's the same module's, so nothing comes of it (`loadIf_again`).
* **A state that a program made.** `importModulesCore` can go on from any state. What's proved is from the empty one, which is where `lean` begins, and from any that such a walk
  left (`go_same` is about any two that are the same). Of a module that a program itself put there ours asks again where Lean does (`Walk::again`), since its files needn't be what the
  state says; that's by reading alone.

What's taken for granted (`World`): what a module's file or pack says is one thing for the whole import (spec 017 FR82: ours keeps the very pack that it asked; and a walk that came to two versions
of a package's pack doesn't count, another one follows, `has_two_versions`), a pack says
of a part what the part says once it's built (`right`: both are read from the same rows, whose shape both ask by `each_import`: what isn't made as Lean makes an `Import` is an error in both), and a number is
one name's for good (so the walk keeps the numbers of a package's pack by the rows of its names, for itself, and asks for each once). That a part is built says nothing of its constants, which may wait (spec 017 FR101):
one that can't be read is an error where somebody reads it, after the import. The two walks over files whose identity doesn't tell of a change (spec 011 FR32) are `reading_for`'s, around both. That the walk ends isn't
here either: Lean's is a `partial def`, and ours takes as many steps. And `Walk::go` hands in the files of the modules that it is about to come to, for other threads to
validate ahead of it (spec 017 FR28): what it reads and answers doesn't go by that, only who has read a file first. So it is with the modules' own packs that `read_ahead` has other threads read before
the walk begins: the walk finds and opens each of them itself, and takes what's kept of it only if that's of the pack that it has open, by the pack's key (`Record::there`). What `read_ahead` can't read,
or doesn't come to, the walk reads.

| here | in the code | as read |
|---|---|---|
| `below` | `ports/slean-lean/src/env/import_needs.rs` `Takes::below` | `487a7a50` |
| `codeAtFirst` | `ports/slean-lean/src/env/import_needs.rs` `Takes::code_at_first` | `e9d55ecb` |
| `codeAgain` | `ports/slean-lean/src/env/import_needs.rs` `Takes::code_again` | `eb37ed89` |
| `few`, `limit` | `ports/slean-lean/src/env/import_needs.rs` `Takes::parts` | `f9d8340d` |
| `Takes.or` | `ports/slean-lean/src/env/import_needs.rs` `Takes::and` | `ed04059b` |
| `ourGo` | `ports/slean-lean/src/env/import_walk.rs` `Walk::go` | `199f9e50` |
| `ourGo`: a module once more; `put` | `ports/slean-lean/src/env/import_walk.rs` `Walk::again` | `0af53d87` |
| `takeIf` | `ports/slean-lean/src/env/import_walk.rs` `Walk::take` | `5bee045b` |
| `World.find` of data | `ports/slean-lean/src/env/import_walk.rs` `Walk::load_data` | `a075ac68` |
| `World.find` of code | `ports/slean-lean/src/env/import_walk.rs` `Walk::load_ir` | `7a5e3e34` |
| the same: in a pack | `ports/slean-lean/src/env/import_walk.rs` `Walk::in_pack` | `f80984aa` |
| `limit`: all of a module that was taken in part | `ports/slean-lean/src/env/import_walk.rs` `Walk::whole` | `e81f496b` |
| `main`, `Met.main` | `ports/slean-lean/src/env/import_walk.rs` `main_of` | `4dcf396a` |
| `Has.seen` | `ports/slean-lean/src/env/import_walk.rs` `Has::says` | `d5a62f12` |
| the same: code in files, asked where the walk goes by it | `ports/slean-lean/src/env/import_walk.rs` `Walk::goes_by_code` | `119bfaae` |
| `Has.isEmpty` | `ports/slean-lean/src/env/import_walk.rs` `Has::len` | `41faf530` |
| `World.right`: what a pack says of a module | `ports/slean-lean/src/env/import_walk.rs` `Walk::record` | `1489661f` |
| the same: what it says of each part | `ports/slean-lean/src/env/import_walk.rs` `Record::read` | `aa3acc87` |
| the same: of the very pack that's asked, at this path | `ports/slean-lean/src/env/import_walk.rs` `Record::there` | `331140d9` |
| the same: of a module's own pack | `ports/slean-lean/src/env/import_walk.rs` `Record::of_its_own` | `34664da6` |
| who reads such files before the walk comes to them | `ports/slean-lean/src/env/import_walk.rs` `read_ahead` | `b980d734` |
| the same: a part's imports | `engines/slean-pack/src/adapter.rs` `each_import` | `d0a0b5a1` |
| the same: a part, built | `ports/slean-lean/src/env/pack_read.rs` `PackMat::parts_of_range` | `96ca58ca` |
| a number is one name's | `ports/slean-lean/src/env/import_walk.rs` `number` | `1004fd36` |
| `ourAll` | `ports/slean-lean/src/env/import_walk.rs` `Walk::of` | `49869a12` |
| `walk` | `ports/slean-lean/src/env/import_walk.rs` `walk` | `de3ac3e0` |
| `Same` of the state that a program begins with | `ports/slean-lean/src/env/import_walk.rs` `Walk::begin` | `9795fb55` |
| `held`: what of a module a pack holds | `ports/slean-lean/src/env/import_walk.rs` `Met::jobs` | `ae368c25` |
| `bad` | `ports/slean-lean/src/env/import_walk.rs` `Walk::build` | `e828a228` |
| `takeIf`, with `now` | `ports/slean-lean/src/env/import_walk.rs` `built` | `883f8428` |
| `left`, `Met.whole` | `ports/slean-lean/src/env/import_walk.rs` `Walk::left` | `4b648112` |
| the state after an error | `ports/slean-lean/src/env/module_data.rs` `import_modules_core` | `e8051caf` |
| `World.build`: many of them, on threads | `ports/slean-lean/src/env/pack_read.rs` `build_all_of` | `4f1738f6` |
| `mapOf`, once | `ports/slean-lean/src/env/import_walk.rs` `state` | `7a185a3b` |
| `insert` | `engines/slean-rt/src/containers/hash_map.rs` `insert_with` | `1d719072` |
| the same: a map that waits is copied first, any other one is itself | `engines/lean-obj/src/later.rs` `to_change` | `dc8a3939` |
| `insert`: a new key | `engines/slean-rt/src/containers/hash_map.rs` `add_new` | `eed5dbc8` |
| `expand` | `engines/slean-rt/src/containers/hash_map.rs` `reinsert` | `9b75ce2c` |
-/

namespace WalkOfAnImport

variable {N P Err V : Type}

/-! ## What both go by -/

/-- One import of a module: with its `import all`, `public import` and `meta import`. -/
structure Import (N : Type) where
  of : N
  all : Bool
  exported : Bool
  isMeta : Bool

/-- What a part of a module says of it. -/
structure Says (N : Type) where
  isModule : Bool
  imports : List (Import N)

/-- `globalLevel` and `loadIRSig`. (`globalLevel ≥ .server` is `globalLevel > .exported`.) -/
structure Asks where
  isPrivate : Bool
  server : Bool
  signatures : Bool

/-- `importAll`, `isExported`, `needsData`, `needsIRTrans` of a module. -/
structure Takes where
  all : Bool
  exported : Bool
  data : Bool
  codeBelow : Bool
deriving DecidableEq

inductive Phases where
  | runtime
  | comptime
  | all
deriving DecidableEq

/-- The first lines of `go`'s loop; `none` where it goes on to the next import. -/
def below (a : Asks) (up : Takes) (i : Import N) : Option Takes :=
  let data := up.data && (i.exported || up.all)
  let all := a.isPrivate || (up.all && i.all)
  let exported := up.exported && i.exported
  let codeBelow := up.codeBelow || (!a.signatures && data && i.isMeta)
  let needsIR := codeBelow || all || a.server || (a.signatures && data)
  if !data && !needsIR then none else some ⟨all, exported, data, codeBelow⟩

/-- `needsIR` of a module that's new. -/
def codeAtFirst (a : Asks) (t : Takes) : Bool := t.codeBelow || t.all || a.server || (a.signatures && t.data)

/-- `needsIR` of one that the import had come to before. -/
def codeAgain (a : Asks) (t : Takes) : Bool := t.codeBelow || t.all || (a.signatures && t.data)

def phasesOf (t : Takes) : Phases := if t.all then .all else if t.codeBelow then .comptime else .runtime

def phasesOnce (new old : Phases) : Phases := if new = old then new else .all

def Takes.or (x y : Takes) : Takes := ⟨x.all || y.all, x.exported || y.exported, x.data || y.data, x.codeBelow || y.codeBelow⟩

/-- `mainModule?` by what the parts say: of its data the first one, or the private one, the third; else the last one of its code. -/
def main (t : Takes) (parts code : List (Says N)) : Option (Says N) :=
  if t.data then
    match parts[0]? with
    | none => none
    | some p => if t.all && p.isModule then parts[2]? else some p
  else code.getLast?

def importsOf : Option (Says N) → List (Import N)
  | some s => s.imports
  | none => []

/-- What there is of a module's data, or of its code: files of its own, all of which are read, or the pack that holds it, which says at once
what each part says. -/
inductive Has (N P : Type) where
  | files (ps : List P)
  | held (r : List (Says N))

structure World (N P Err : Type) where
  says : P → Says N
  /-- Where the module's data is (`false`), or its code (`true`). -/
  find : Bool → N → Except Err (Has N P)
  /-- The parts that a pack has of it, built. -/
  build : Bool → N → Except Err (List P)
  /-- A pack says of a part what that part says, once it's built. -/
  right : ∀ {ir n r ps}, find ir n = .ok (.held r) → build ir n = .ok ps → ps.map says = r
  notAModule : N → Err

/-! ## Lean's walk -/

/-- `ImportedModule` -/
structure Mod (P : Type) where
  takes : Takes
  phases : Phases
  isMeta : Bool
  parts : List P
  code : List P

/-- `ImportState`. `log`: what was put into `moduleNameMap`, the last one first. -/
structure Lean (N P : Type) where
  log : List (N × Mod P) := []
  names : List N := []

/-- `moduleNameMap[n]?` -/
def get [DecidableEq N] : List (N × V) → N → Option V
  | [], _ => none
  | x :: log, n => if x.1 = n then some x.2 else get log n

/-- `loadData`, `loadIR`: the parts are read, and are there or not. -/
def load (w : World N P Err) (ir : Bool) (n : N) : Except Err (List P) :=
  match w.find ir n with
  | .error e => .error e
  | .ok (.files ps) => .ok ps
  | .ok (.held _) => w.build ir n

/-- A walk's state with the error that it ended with, if one: `ImportStateM`'s reference keeps what it holds when an error comes. The error `none`:
the steps weren't enough. -/
abbrev Ended (S Err : Type) := S × Option (Option Err)

/-- `x; k`: what comes after goes on from there, or there was an error. -/
def andThen {S : Type} (r : Ended S Err) (k : S → Ended S Err) : Ended S Err :=
  match r.2 with
  | some _ => r
  | none => k r.1

/-- `if c then loadData i else pure old`, in the state `s`, and what comes after it. -/
def loadIf {S : Type} (w : World N P Err) (c : Bool) (old : List P) (ir : Bool) (n : N) (s : S) (k : List P → Ended S Err) : Ended S Err :=
  if c then
    match load w ir n with
    | .error e => (s, some (some e))
    | .ok ps => k ps
  else k old

def Mod.main (w : World N P Err) (m : Mod P) : Option (Says N) := WalkOfAnImport.main m.takes (m.parts.map w.says) (m.code.map w.says)

/-- `importModulesCore.go`. It's a `partial def`: here with so many steps. -/
def leanGo [DecidableEq N] (w : World N P Err) (a : Asks) : Nat → List (Import N) → Takes → Lean N P → Ended (Lean N P) Err
  | 0, _, _, l => (l, some none)
  | _ + 1, [], _, l => (l, none)
  | fuel + 1, i :: is, up, l =>
    match below a up i with
    | none => leanGo w a fuel is up l
    | some t =>
      match get l.log i.of with
      | some m =>
        let now := t.or m.takes
        let phases := phasesOnce (phasesOf t) m.phases
        loadIf w (now.data && m.parts.isEmpty) m.parts false i.of l fun parts =>
        loadIf w (codeAgain a now && m.code.isEmpty) m.code true i.of l fun code =>
        if now ≠ m.takes ∨ phases ≠ m.phases then
          andThen (leanGo w a fuel (importsOf (m.main w)) t { l with log := (i.of, { m with takes := now, phases, parts, code }) :: l.log })
            fun l => leanGo w a fuel is up l
        else leanGo w a fuel is up l
      | none =>
        loadIf w t.data [] false i.of l fun parts =>
        loadIf w (codeAtFirst a t) [] true i.of l fun code =>
        let m := ⟨t, phasesOf t, i.isMeta, parts, code⟩
        andThen (leanGo w a fuel (importsOf (m.main w)) t l) fun l => leanGo w a fuel is up ⟨(i.of, m) :: l.log, l.names ++ [i.of]⟩

/-- `importModulesCore`: the walk, then no module outside the module system for one inside. -/
def leanAll [DecidableEq N] (w : World N P Err) (a : Asks) (fuel : Nat) (is : List (Import N)) (up : Takes) : Ended (Lean N P) Err :=
  andThen (leanGo w a fuel is up {}) fun l =>
    match is.find? fun i => !a.isPrivate && ((get l.log i.of).bind (·.main w)).any (!·.isModule) with
    | some i => (l, some (some (w.notAModule i.of)))
    | none => (l, none)

/-! ## Ours -/

/-- `Met`: a module that the walk has come to. -/
structure Met (N P : Type) where
  of : N
  takes : Takes
  phases : Phases
  isMeta : Bool
  data : Has N P
  code : Has N P

/-- `Walk`. `order`: the modules, the last one first; a module's place is where it's first in it (`at`). `held`: what's to be built, in the
order in which the walk took it. (The code asks each module for what a pack holds of it. That's the same; which one can't be built, it doesn't say.) -/
structure Walk (N P : Type) where
  order : List (Met N P) := []
  held : List (N × Bool) := []

/-- How many parts of a module's data are taken of a pack that has more. -/
def few (a : Asks) : Nat := if a.server then 2 else 1

/-- `Has::says`, of all that's taken -/
def Has.seen (w : World N P Err) (n : Option Nat) : Has N P → List (Says N)
  | .files ps => ps.map w.says
  | .held r => match n with
    | none => r
    | some n => r.take n

def Has.isEmpty : Has N P → Bool
  | .files ps => ps.isEmpty
  | .held r => r.isEmpty

def limit (a : Asks) (t : Takes) : Option Nat := if t.all then none else some (few a)

/-- `main_of` -/
def Met.main (w : World N P Err) (a : Asks) (m : Met N P) : Option (Says N) :=
  WalkOfAnImport.main m.takes (m.data.seen w (limit a m.takes)) (m.code.seen w none)

/-- `take`: nothing of a pack is built here, or with `now` (`Walk::at_once`) what's taken of it, and that's an error where it can't be. -/
def takeIf (w : World N P Err) (now : Bool) (c : Bool) (old : Has N P) (ir : Bool) (n : N) (f : Walk N P) (k : Walk N P → Has N P → Ended (Walk N P) Err) :
    Ended (Walk N P) Err :=
  if c then
    match w.find ir n with
    | .error e => (f, some (some e))
    | .ok (.files ps) => k f (.files ps)
    | .ok (.held r) =>
      match now, w.build ir n with
      | true, .error e => (f, some (some e))
      | _, _ => k { f with held := f.held ++ [(n, ir)] } (.held r)
  else k f old

/-- `Walk::at`: a module's place is the last one that it got. -/
def find [DecidableEq N] : List (Met N P) → N → Option (Met N P)
  | [], _ => none
  | x :: xs, n => if x.of = n then some x else find xs n

/-- `self.met[at] = m` -/
def put [DecidableEq N] (m : Met N P) : List (Met N P) → List (Met N P)
  | [] => []
  | x :: xs => if x.of = m.of then m :: xs else x :: put m xs

/-- `Walk::go` and `Walk::again`. -/
def ourGo [DecidableEq N] (w : World N P Err) (a : Asks) (once : Bool) : Nat → List (Import N) → Takes → Walk N P → Ended (Walk N P) Err
  | 0, _, _, f => (f, some none)
  | _ + 1, [], _, f => (f, none)
  | fuel + 1, i :: is, up, f =>
    match below a up i with
    | none => ourGo w a once fuel is up f
    | some t =>
      match find f.order i.of with
      | some m =>
        let now := m.takes.or t
        let phases := phasesOnce (phasesOf t) m.phases
        if now ≠ m.takes ∨ phases ≠ m.phases then
          takeIf w once (now.data && m.data.isEmpty) m.data false i.of f fun f data =>
          takeIf w once (codeAgain a now && m.code.isEmpty) m.code true i.of f fun f code =>
          andThen (ourGo w a once fuel (importsOf (m.main w a)) t { f with order := put { m with takes := now, phases, data, code } f.order })
            fun f => ourGo w a once fuel is up f
        else ourGo w a once fuel is up f
      | none =>
        takeIf w once t.data (.files []) false i.of f fun f data =>
        takeIf w once (codeAtFirst a t) (.files []) true i.of f fun f code =>
        let m := ⟨i.of, t, phasesOf t, i.isMeta, data, code⟩
        andThen (ourGo w a once fuel (importsOf (m.main w a)) t f) fun f => ourGo w a once fuel is up { f with order := m :: f.order }

/-- `Walk::of` -/
def ourAll [DecidableEq N] (w : World N P Err) (a : Asks) (once : Bool) (fuel : Nat) (is : List (Import N)) (up : Takes) : Ended (Walk N P) Err :=
  andThen (ourGo w a once fuel is up {}) fun f =>
    match is.find? fun i => !a.isPrivate && ((find f.order i.of).bind (·.main w a)).any (!·.isModule) with
    | some i => (f, some (some (w.notAModule i.of)))
    | none => (f, none)

/-- The first of these that can't be built. -/
def bad (w : World N P Err) (held : List (N × Bool)) : Option Err :=
  held.findSome? fun (n, ir) => match w.build ir n with
    | .error e => some e
    | .ok _ => none

/-- The parts of it that the import has when all is built. -/
def Has.whole (w : World N P Err) (ir : Bool) (of : N) (n : Option Nat) : Has N P → List P
  | .files ps => ps
  | .held _ => match w.build ir of with
    | .error _ => []
    | .ok ps => match n with
      | none => ps
      | some n => ps.take n

/-- `Whole` -/
def Met.whole (w : World N P Err) (a : Asks) (m : Met N P) : N × Mod P :=
  (m.of, ⟨m.takes, m.phases, m.isMeta, m.data.whole w false m.of (limit a m.takes), m.code.whole w true m.of none⟩)

/-- `Walk::left`: the modules that it has come to, the last one first. -/
def left (w : World N P Err) (a : Asks) (f : Walk N P) : List (N × Mod P) := f.order.map (·.whole w a)

/-- `walk`: nothing is built until it's over. Where something can't be built then, it's gone again, and each module is built where it's taken. -/
def walk [DecidableEq N] (w : World N P Err) (a : Asks) (fuel : Nat) (is : List (Import N)) (up : Takes) : Ended (List (N × Mod P)) Err :=
  let first := ourAll w a false fuel is up
  if bad w first.1.held = none then (left w a first.1, first.2)
  else
    let again := ourAll w a true fuel is up
    (left w a again.1, again.2)

/-! ## What's the same about their states -/

section
variable [DecidableEq N] (w : World N P Err) (a : Asks)

/-- `ps` is all that there is of what ours has as `h`: a file's parts, or those of a pack once they are built. -/
def Has.IsAll (ir : Bool) (n : N) (h : Has N P) (ps : List P) : Prop :=
  match h with
  | .files qs => ps = qs ∧ (qs = [] ∨ w.find ir n = .ok (.files qs))
  | .held r => w.find ir n = .ok (.held r) ∧ w.build ir n = .ok ps

/-- One module, as Lean's map has it and as ours has it. -/
structure SameMod (n : N) (m : Mod P) (x : Met N P) : Prop where
  of : x.of = n
  takes : x.takes = m.takes
  phases : x.phases = m.phases
  isMeta : x.isMeta = m.isMeta
  data : x.data.IsAll w false n m.parts
  code : x.code.IsAll w true n m.code
  /-- What there is of it was read, and what's needed. -/
  read : m.takes.data = true ∨ m.parts ≠ [] → load w false n = .ok m.parts
  readCode : codeAgain a m.takes = true ∨ m.code ≠ [] → load w true n = .ok m.code

def Rel (n : N) : Option (Mod P) → Option (Met N P) → Prop
  | none, none => True
  | some m, some x => SameMod w a n m x
  | _, _ => False

/-- The keys of a map in the order in which they came into it first, the last one first. -/
def firsts : List N → List N
  | [] => []
  | k :: ks => if k ∈ firsts ks then firsts ks else k :: firsts ks

/-- The same state. -/
structure Same (l : Lean N P) (f : Walk N P) : Prop where
  names : l.names = (f.order.map (·.of)).reverse
  firsts : firsts (l.log.map (·.1)) = firsts (f.order.map (·.of))
  mods : ∀ n, Rel w a n (get l.log n) (find f.order n)

/-- Both have come to the same state, with the same error or without one. -/
def Ends (r : Ended (Lean N P) Err) (r' : Ended (Walk N P) Err) : Prop := r.2 = r'.2 ∧ Same w a r.1 r'.1

end

/-! ## One after the other -/

theorem mem_firsts [DecidableEq N] {k : N} {ks : List N} : k ∈ firsts ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [firsts]
  | cons x ks ih =>
    simp only [firsts]
    split
    · next h => rw [ih, List.mem_cons]; exact ⟨Or.inr, fun o => o.elim (fun e => e ▸ ih.1 (e ▸ h)) id⟩
    · simp [ih]

theorem get_mem [DecidableEq N] {log : List (N × V)} {n : N} : (get log n).isSome = true ↔ n ∈ log.map (·.1) := by
  induction log with
  | nil => simp [get]
  | cons x log ih =>
    simp only [get, List.map_cons, List.mem_cons]
    by_cases h : x.1 = n
    · simp [h]
    · simp [h, ih, Ne.symm h]

theorem put_names [DecidableEq N] (m : Met N P) (xs : List (Met N P)) : (put m xs).map (·.of) = xs.map (·.of) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [put]
    split
    · next h => simp [h]
    · simp [ih]

theorem find_put [DecidableEq N] (m : Met N P) (xs : List (Met N P)) (n : N) :
    find (put m xs) n = if m.of = n then (find xs n).map fun _ => m else find xs n := by
  induction xs with
  | nil => simp [put, find]
  | cons x xs ih =>
    by_cases h : x.of = m.of
    · by_cases e : m.of = n
      · simp [put, find, h, e]
      · simp [put, find, h, e]
    · by_cases e : m.of = n
      · have : x.of ≠ n := fun h' => h (h'.trans e.symm)
        simp [put, find, this, ih, e]
      · simp only [put, h, ↓reduceIte, find, ih, e]

theorem find_of [DecidableEq N] {xs : List (Met N P)} {n : N} {x : Met N P} (h : find xs n = some x) : x.of = n := by
  induction xs with
  | nil => simp [find] at h
  | cons y xs ih =>
    simp only [find] at h
    split at h
    · next e => cases h; exact e
    · exact ih h

theorem bad_append (w : World N P Err) (xs ys : List (N × Bool)) : bad w (xs ++ ys) = (bad w xs).or (bad w ys) := by
  simp [bad, List.findSome?_append]

section
variable [DecidableEq N] {w : World N P Err} {a : Asks}

omit [DecidableEq N] in
/-- One more load of Lean's, and what ours takes for it. -/
theorem ends_load [DecidableEq N] {c : Bool} {old : Has N P} {ps : List P} {ir : Bool} {n : N} {l : Lean N P} {f : Walk N P} {k : List P → Ended (Lean N P) Err}
    {k' : Walk N P → Has N P → Ended (Walk N P) Err} (s : Same w a l f) (o : old.IsAll w ir n ps)
    (h : ∀ f' h qs, f'.order = f.order → h.IsAll w ir n qs → (c = true → load w ir n = .ok qs) → (c = false → qs = ps) → Ends w a (k qs) (k' f' h)) :
    Ends w a (loadIf w c ps ir n l k) (takeIf w true c old ir n f k') := by
  unfold loadIf takeIf
  cases c with
  | false => simpa using h f old ps rfl o (by simp) (by simp)
  | true =>
    simp only [↓reduceIte]
    cases hf : w.find ir n with
    | error e => simp only [load, hf]; exact ⟨rfl, s⟩
    | ok x =>
      cases x with
      | files qs => simpa [load, hf] using h f (.files qs) qs rfl ⟨rfl, .inr hf⟩ (by simp [load, hf]) (by simp)
      | held r =>
        have l' : load w ir n = w.build ir n := by simp [load, hf]
        rw [l']
        cases hb : w.build ir n with
        | error e => exact ⟨rfl, s⟩
        | ok qs => exact h { f with held := f.held ++ [(n, ir)] } (.held r) qs rfl ⟨hf, hb⟩ (fun _ => l'.trans hb) (by simp)

/-- And one part of the walk after another. -/
theorem ends_then {r : Ended (Lean N P) Err} {r' : Ended (Walk N P) Err} {k : Lean N P → Ended (Lean N P) Err} {k' : Walk N P → Ended (Walk N P) Err}
    (h : Ends w a r r') (hk : ∀ l f, Same w a l f → Ends w a (k l) (k' f)) : Ends w a (andThen r k) (andThen r' k') := by
  obtain ⟨e, s⟩ := h
  unfold andThen
  rw [← e]
  cases hr : r.2 with
  | none => exact hk _ _ s
  | some x => exact ⟨by rw [← e], s⟩

end

/-! ## What the walk goes by is the same -/

section
variable [DecidableEq N] {w : World N P Err} {a : Asks}

omit [DecidableEq N] in
/-- A pack's parts that aren't taken are none that the walk goes by. -/
theorem main_of_few (t : Takes) (h : t.all = false) (a : Asks) (xs code : List (Says N)) : main t (xs.take (few a)) code = main t xs code := by
  unfold main few
  cases xs <;> cases a.server <;> simp [h]

omit [DecidableEq N] in
theorem isAll_says {ir : Bool} {n : N} {h : Has N P} {ps : List P} (i : h.IsAll w ir n ps) : ps.map w.says = h.seen w none := by
  cases h with
  | files qs => simp [i.1, Has.seen]
  | held r => simpa [Has.seen] using w.right i.1 i.2

omit [DecidableEq N] in
theorem isAll_empty {ir : Bool} {n : N} {h : Has N P} {ps : List P} (i : h.IsAll w ir n ps) : h.isEmpty = ps.isEmpty := by
  cases h with
  | files qs => simp [i.1, Has.isEmpty]
  | held r => have := w.right i.1 i.2; subst this; simp [Has.isEmpty]

omit [DecidableEq N] in
/-- `main_of` is `mainModule?`. -/
theorem main_same {n : N} {m : Mod P} {x : Met N P} (h : SameMod w a n m x) : x.main w a = m.main w := by
  unfold Met.main Mod.main
  rw [h.takes, isAll_says h.data, isAll_says h.code]
  cases hx : x.data with
  | files ps => simp [Has.seen]
  | held r =>
    unfold limit
    cases ht : m.takes.all with
    | true => simp
    | false => simpa [Has.seen] using main_of_few _ ht a r _

omit [DecidableEq N] in
theorem or_comm' (x y : Takes) : x.or y = y.or x := by simp [Takes.or, Bool.or_comm]

omit [DecidableEq N] in
theorem again_at_first {t : Takes} (h : codeAgain a t = true) : codeAtFirst a t = true := by
  simp only [codeAgain, codeAtFirst, Bool.or_eq_true] at *; rcases h with (h | h) | h <;> simp [h]

omit [DecidableEq N] in
/-- What Lean reads again it had read before: nothing's there. -/
theorem loadIf_again {S : Type} {c : Bool} {old : List P} {ir : Bool} {n : N} {s : S} {k : List P → Ended S Err} (h : c = true → load w ir n = .ok old) :
    loadIf w c old ir n s k = k old := by
  unfold loadIf
  cases c with
  | false => rfl
  | true => simp [h rfl]

omit [DecidableEq N] in
/-- What's known of a module once more was read of it. -/
theorem read_on {need need' : Bool} {old new : List P} {ir : Bool} {n : N} (before : need = true ∨ old ≠ [] → load w ir n = .ok old)
    (l : (need' && old.isEmpty) = true → load w ir n = .ok new) (o : (need' && old.isEmpty) = false → new = old) (h : need' = true ∨ new ≠ []) :
    load w ir n = .ok new := by
  cases c : need' && old.isEmpty with
  | true => exact l c
  | false =>
    have e := o c
    subst e
    refine before (.inr fun nil => ?_)
    subst nil
    rcases h with h | h
    · simp [h] at c
    · exact h rfl

theorem rel_cons {l : Lean N P} {f : Walk N P} (s : Same w a l f) {n : N} {m : Mod P} {x : Met N P} (h : SameMod w a n m x) (k : N) :
    Rel w a k (get ((n, m) :: l.log) k) (find (x :: f.order) k) := by
  have := h.of
  by_cases e : n = k
  · subst e; simpa [get, find, this, Rel] using h
  · simpa [get, find, this, e] using s.mods k

theorem rel_put {l : Lean N P} {f : Walk N P} (s : Same w a l f) {n : N} {m m' : Mod P} {x : Met N P} (known : get l.log n = some m')
    (h : SameMod w a n m x) (k : N) : Rel w a k (get ((n, m) :: l.log) k) (find (put x f.order) k) := by
  have := h.of
  rw [find_put]
  by_cases e : n = k
  · subst e
    have r := s.mods n
    rw [known] at r
    cases hf : find f.order n with
    | none => rw [hf] at r; exact r.elim
    | some y => simpa [get, this, Rel] using h
  · simpa [get, this, e] using s.mods k

/-! ## The walk that builds where Lean reads -/

/-- **From states that are the same, any number of steps of both come to states that are the same, with the same error or without one.** -/
theorem go_same (fuel : Nat) : ∀ (is : List (Import N)) (up : Takes) (l : Lean N P) (f : Walk N P), Same w a l f →
    Ends w a (leanGo w a fuel is up l) (ourGo w a true fuel is up f) := by
  induction fuel with
  | zero => intro is up l f s; exact ⟨rfl, s⟩
  | succ fuel ih =>
    intro is up l f s
    cases is with
    | nil => exact ⟨rfl, s⟩
    | cons i is =>
      simp only [leanGo, ourGo]
      cases below a up i with
      | none => exact ih is up l f s
      | some t =>
        have r := s.mods i.of
        cases hl : get l.log i.of with
        | some m =>
          cases hf : find f.order i.of with
          | none => rw [hl, hf] at r; exact r.elim
          | some x =>
            rw [hl, hf] at r
            have r : SameMod w a i.of m x := r
            simp only [r.takes, r.phases, isAll_empty r.data, isAll_empty r.code]
            rw [or_comm' m.takes t]
            by_cases c : t.or m.takes ≠ m.takes ∨ phasesOnce (phasesOf t) m.phases ≠ m.phases
            · simp only [c, ↓reduceIte]
              refine ends_load s r.data fun f1 d ps o1 i1 l1 e1 => ?_
              have s1 : Same w a l f1 := ⟨by rw [o1]; exact s.names, by rw [o1]; exact s.firsts, by rw [o1]; exact s.mods⟩
              refine ends_load s1 r.code fun f2 c2 qs o2 i2 l2 e2 => ?_
              have order : f2.order = f.order := o2.trans o1
              rw [order, main_same r]
              refine ends_then (ih _ _ _ _ ⟨?_, ?_, ?_⟩) fun l' f' s' => ih _ _ _ _ s'
              · simp [put_names, s.names]
              · have : i.of ∈ firsts (l.log.map (·.1)) := mem_firsts.2 (get_mem.1 (by simp [hl]))
                rw [List.map_cons, put_names, WalkOfAnImport.firsts, ite_eq_left this, s.firsts]
              · refine rel_put s hl ⟨r.of, rfl, rfl, r.isMeta, i1, i2, ?_, ?_⟩
                · exact read_on r.read l1 e1
                · exact read_on r.readCode l2 e2
            · -- nothing changes, and what Lean reads again is as it was
              have same : t.or m.takes = m.takes := Decidable.not_not.1 fun h => c (.inl h)
              simp only [c, ↓reduceIte]
              rw [loadIf_again, loadIf_again]
              · exact ih _ _ _ _ s
              · intro h; rw [same] at h; exact r.readCode (.inl (by simpa using (Bool.and_eq_true _ _ ▸ h).1))
              · intro h; rw [same] at h; exact r.read (.inl (by simpa using (Bool.and_eq_true _ _ ▸ h).1))
        | none =>
          cases hf : find f.order i.of with
          | some x => rw [hl, hf] at r; exact r.elim
          | none =>
            simp only
            refine ends_load (ps := []) s ⟨rfl, .inl rfl⟩ fun f1 d ps o1 i1 l1 e1 => ?_
            have s1 : Same w a l f1 := ⟨by rw [o1]; exact s.names, by rw [o1]; exact s.firsts, by rw [o1]; exact s.mods⟩
            refine ends_load (ps := []) s1 ⟨rfl, .inl rfl⟩ fun f2 c2 qs o2 i2 l2 e2 => ?_
            have new : SameMod w a i.of ⟨t, phasesOf t, i.isMeta, ps, qs⟩ ⟨i.of, t, phasesOf t, i.isMeta, d, c2⟩ := by
              refine ⟨rfl, rfl, rfl, rfl, i1, i2, fun h => ?_, fun h => ?_⟩
              · cases c : t.data with
                | true => exact l1 c
                | false => have := e1 c; subst this; simp [c] at h
              · cases c : codeAtFirst a t with
                | true => exact l2 c
                | false =>
                  have := e2 c; subst this
                  rcases h with h | h
                  · rw [again_at_first h] at c; cases c
                  · exact (h rfl).elim
            rw [main_same new]
            have order : f2.order = f.order := o2.trans o1
            refine ends_then (ih _ _ _ _ ⟨?_, ?_, ?_⟩) fun l' f' s' => ih _ _ _ _ ⟨?_, ?_, ?_⟩
            · rw [order]; exact s.names
            · rw [order]; exact s.firsts
            · rw [order]; exact s.mods
            · simp [s'.names]
            · simp only [List.map_cons, firsts, s'.firsts]
            · exact rel_cons s' new

end

/-! ## The walk that builds nothing on its way -/

section
variable [DecidableEq N] {w : World N P Err} {a : Asks}

/-- What ours has taken of packs only grows. -/
def Grows (f : Walk N P) (r : Ended (Walk N P) Err) : Prop := ∃ more, r.1.held = f.held ++ more

omit [DecidableEq N] in
theorem Grows.takeIf {once c : Bool} {old : Has N P} {ir : Bool} {n : N} {f : Walk N P} {k : Walk N P → Has N P → Ended (Walk N P) Err}
    (h : ∀ f h, Grows f (k f h)) : Grows f (takeIf w once c old ir n f k) := by
  unfold WalkOfAnImport.takeIf
  split
  · split
    · exact ⟨[], by simp⟩
    · exact h _ _
    · split
      · exact ⟨[], by simp⟩
      · obtain ⟨more, e⟩ := h { f with held := f.held ++ [(n, ir)] } (.held _)
        exact ⟨[(n, ir)] ++ more, by rw [e]; simp⟩
  · exact h _ _

omit [DecidableEq N] in
theorem Grows.andThen {f : Walk N P} {r : Ended (Walk N P) Err} {k : Walk N P → Ended (Walk N P) Err} (h : Grows f r) (hk : ∀ f, Grows f (k f)) :
    Grows f (andThen r k) := by
  unfold WalkOfAnImport.andThen
  split
  · exact h
  · obtain ⟨x, e⟩ := h
    obtain ⟨y, e'⟩ := hk r.1
    exact ⟨x ++ y, by rw [e', e]; simp⟩

omit [DecidableEq N] in
theorem Grows.order {f : Walk N P} {o : List (Met N P)} {r : Ended (Walk N P) Err} (h : Grows { f with order := o } r) : Grows f r := h

theorem ourGo_grows {once : Bool} (fuel : Nat) : ∀ (is : List (Import N)) (up : Takes) (f : Walk N P), Grows f (ourGo w a once fuel is up f) := by
  induction fuel with
  | zero => intro is up f; exact ⟨[], by simp [ourGo]⟩
  | succ fuel ih =>
    intro is up f
    cases is with
    | nil => exact ⟨[], by simp [ourGo]⟩
    | cons i is =>
      simp only [ourGo]
      split
      · exact ih _ _ _
      · split
        · split
          · refine Grows.takeIf fun f _ => Grows.takeIf fun f _ => Grows.andThen ?_ fun f => ih _ _ _
            exact Grows.order (ih _ _ _)
          · exact ih _ _ _
        · refine Grows.takeIf fun f _ => Grows.takeIf fun f _ => Grows.andThen (ih _ _ _) fun f => ?_
          exact Grows.order (ih _ _ _)

/-- All that it took of packs can be built. -/
def IsRight (w : World N P Err) (r : Ended (Walk N P) Err) : Prop := bad w r.1.held = none

omit [DecidableEq N] in
theorem IsRight.before {f : Walk N P} {r : Ended (Walk N P) Err} (g : Grows f r) (h : IsRight w r) : bad w f.held = none := by
  obtain ⟨more, g⟩ := g
  have b : bad w r.1.held = none := h
  rw [g, bad_append] at b
  cases e : bad w f.held with
  | none => rfl
  | some e' => rw [e] at b; cases b

omit [DecidableEq N] in
theorem takeIf_same {c : Bool} {old : Has N P} {ir : Bool} {n : N} {f : Walk N P} {k k' : Walk N P → Has N P → Ended (Walk N P) Err}
    (g : ∀ f h, Grows f (k' f h)) (r : IsRight w (takeIf w false c old ir n f k')) (h : ∀ f h, IsRight w (k' f h) → k f h = k' f h) :
    takeIf w true c old ir n f k = takeIf w false c old ir n f k' := by
  unfold takeIf at *
  cases c with
  | false => exact h _ _ r
  | true =>
    simp only [↓reduceIte] at *
    cases hf : w.find ir n with
    | error e => rfl
    | ok x =>
      cases x with
      | files qs => rw [hf] at r; exact h _ _ r
      | held q =>
        rw [hf] at r
        simp only at r ⊢
        cases hb : w.build ir n with
        | ok qs => exact h _ _ r
        | error e =>
          have b := r.before (g _ _)
          simp only [bad_append] at b
          have one : bad w [(n, ir)] = some e := by simp [bad, hb]
          rw [one] at b
          cases h' : bad w f.held <;> rw [h'] at b <;> cases b

omit [DecidableEq N] in
theorem andThen_same {r r' : Ended (Walk N P) Err} {k k' : Walk N P → Ended (Walk N P) Err} (g : ∀ f, Grows f (k' f)) (h : IsRight w (andThen r' k'))
    (hr : IsRight w r' → r = r') (hk : ∀ f, IsRight w (k' f) → k f = k' f) : andThen r k = andThen r' k' := by
  unfold andThen at *
  cases e : r'.2 with
  | some x => rw [e] at h; rw [hr h, e]
  | none =>
    rw [e] at h
    rw [hr (h.before (g _)), e]
    exact hk _ h

/-- **Where all that's taken of packs can be built, both are one walk, with the same error or without one:** it can be built at once or later. -/
theorem lazy_same (fuel : Nat) : ∀ (is : List (Import N)) (up : Takes) (f : Walk N P), IsRight w (ourGo w a false fuel is up f) →
    ourGo w a true fuel is up f = ourGo w a false fuel is up f := by
  induction fuel with
  | zero => intro is up f _; rfl
  | succ fuel ih =>
    intro is up f r
    cases is with
    | nil => rfl
    | cons i is =>
      simp only [ourGo] at r ⊢
      cases hb : below a up i with
      | none => rw [hb] at r; exact ih _ _ _ r
      | some t =>
        rw [hb] at r
        simp only at r ⊢
        cases hf : find f.order i.of with
        | some m =>
          rw [hf] at r
          simp only at r ⊢
          split at r
          · next c =>
            simp only [c, ↓reduceIte]
            refine takeIf_same (fun f _ => ?_) r fun f d r => takeIf_same (fun f _ => ?_) r fun f c r => andThen_same (fun f => ?_) r (ih _ _ _) fun f => ih _ _ _
            · refine Grows.takeIf fun f _ => Grows.andThen (Grows.order (ourGo_grows _ _ _ _)) fun f => ourGo_grows _ _ _ _
            · exact Grows.andThen (Grows.order (ourGo_grows _ _ _ _)) fun f => ourGo_grows _ _ _ _
            · exact ourGo_grows _ _ _ _
          · next c => simp only [c, ↓reduceIte]; exact ih _ _ _ r
        | none =>
          rw [hf] at r
          simp only at r ⊢
          refine takeIf_same (fun f _ => ?_) r fun f d r => takeIf_same (fun f _ => ?_) r fun f c r => andThen_same (fun f => ?_) r (ih _ _ _) fun f => ih _ _ _
          · refine Grows.takeIf fun f _ => Grows.andThen (ourGo_grows _ _ _ _) fun f => Grows.order (ourGo_grows _ _ _ _)
          · exact Grows.andThen (ourGo_grows _ _ _ _) fun f => Grows.order (ourGo_grows _ _ _ _)
          · exact Grows.order (ourGo_grows _ _ _ _)

end

/-! ## The map, made once -/

/-- `Std.HashMap`: the lists of its buckets, how many buckets there are, and how many entries. -/
structure Map (K V : Type) where
  buckets : Nat → List (K × V)
  count : Nat
  size : Nat

section
variable {K V W : Type} [DecidableEq K] (idx : Nat → K → Nat) (hold : Nat → Nat → Bool)

/-- `AssocList.replace` -/
def replace (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => []
  | e :: es => if e.1 = k then (k, v) :: es else e :: replace k v es

/-- `expand`: all entries, bucket after bucket and each bucket from its head on, go to the head of their buckets among twice as many. -/
def expand (m : Map K V) : Map K V :=
  { m with count := 2 * m.count, buckets := fun j => (((List.range m.count).flatMap m.buckets).filter fun e => idx (2 * m.count) e.1 = j).reverse }

/-- `insert`: a key that's there gets its new value where it is; another one goes to the head of its bucket. `idx n k` is the bucket of `k` among `n`
(`mkIdx`), and `hold n s` whether `n` are enough for `s` entries. -/
def insert (m : Map K V) (k : K) (v : V) : Map K V :=
  let j := idx m.count k
  if (m.buckets j).any (·.1 = k) then { m with buckets := fun i => if i = j then replace k v (m.buckets i) else m.buckets i }
  else
    let m := { m with buckets := fun i => if i = j then (k, v) :: m.buckets i else m.buckets i, size := m.size + 1 }
    if hold m.count m.size then m else expand idx m

/-- The map after these were put into it, the last one first. It begins with eight empty buckets. -/
def mapOf : List (K × V) → Map K V
  | [] => ⟨fun _ => [], 8, 0⟩
  | e :: log => insert idx hold (mapOf log) e.1 e.2

/-- The same map with each value replaced by what `g` gives for it. -/
def Map.vals (g : K → V → W) (m : Map K V) : Map K W := { m with buckets := fun j => (m.buckets j).map fun e => (e.1, g e.1 e.2) }

theorem replace_vals (g : K → V → W) (k : K) (v : V) (es : List (K × V)) :
    (replace k v es).map (fun e => (e.1, g e.1 e.2)) = replace k (g k v) (es.map fun e => (e.1, g e.1 e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases h : e.1 = k <;> simp [replace, h, ih]

/-- Where a key goes doesn't depend on the values. -/
theorem insert_vals (g : K → V → W) (m : Map K V) (k : K) (v : V) : (insert idx hold m k v).vals g = insert idx hold (m.vals g) k (g k v) := by
  have same : ((m.vals g).buckets (idx m.count k)).any (·.1 = k) = (m.buckets (idx m.count k)).any (·.1 = k) := by
    simp [Map.vals, List.any_map, Function.comp_def]
  unfold insert
  simp only [show (m.vals g).count = m.count from rfl, show (m.vals g).size = m.size from rfl, same]
  split
  · simp only [Map.vals, Map.mk.injEq, and_true]
    funext j; by_cases e : j = idx m.count k <;> simp [e, replace_vals]
  · have cons : (fun i => (if i = idx m.count k then (k, v) :: m.buckets i else m.buckets i).map fun e => (e.1, g e.1 e.2)) =
        fun i => if i = idx m.count k then (k, g k v) :: (m.vals g).buckets i else (m.vals g).buckets i := by
      funext i; by_cases e : i = idx m.count k <;> simp [e, Map.vals]
    split
    · simp only [Map.vals, cons]
    · have all : ∀ b : Nat → List (K × V), (List.range m.count).flatMap (fun i => (b i).map fun e => (e.1, g e.1 e.2)) =
          ((List.range m.count).flatMap b).map fun e => (e.1, g e.1 e.2) := fun b => by
        induction List.range m.count <;> simp_all
      simp only [Map.vals, expand, Map.mk.injEq, and_true]
      funext j
      have := all fun i => if i = idx m.count k then (k, v) :: m.buckets i else m.buckets i
      rw [cons] at this
      simp only [Map.vals] at this
      rw [this, List.filter_map, List.map_reverse]
      rfl

theorem mapOf_vals (g : K → V → W) (log : List (K × V)) :
    (mapOf idx hold log).vals g = mapOf idx hold (log.map fun e => (e.1, g e.1 e.2)) := by
  induction log with
  | nil => rfl
  | cons e log ih => simp only [mapOf, List.map_cons, insert_vals, ih]

/-- What holds of a map that `log` was put into. -/
structure Holds (log : List (K × V)) (m : Map K V) : Prop where
  count : 0 < m.count
  place : ∀ j, ∀ e ∈ m.buckets j, idx m.count e.1 = j
  apart : ∀ j, (m.buckets j).Pairwise fun x y => x.1 ≠ y.1
  there : ∀ k ∈ log.map (·.1), ∃ e ∈ m.buckets (idx m.count k), e.1 = k
  value : ∀ j, ∀ e ∈ m.buckets j, get log e.1 = some e.2

theorem mem_replace {k : K} {v : V} {es : List (K × V)} (h : es.Pairwise fun x y => x.1 ≠ y.1) {e : K × V} (m : e ∈ replace k v es) :
    e = (k, v) ∧ (∃ x ∈ es, x.1 = k) ∨ e ∈ es ∧ e.1 ≠ k := by
  induction es with
  | nil => cases m
  | cons x es ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [replace] at m
    split at m
    · next hx =>
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨rfl, x, by simp, hx⟩
      · exact .inr ⟨by simp [m], fun e' => h1 e m (hx.trans e'.symm)⟩
    · next hx =>
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr ⟨by simp, hx⟩
      · rcases ih h2 m with ⟨a, y, b, c⟩ | ⟨a, b⟩
        · exact .inl ⟨a, y, by simp [b], c⟩
        · exact .inr ⟨by simp [a], b⟩

theorem replace_keys (k : K) (v : V) (es : List (K × V)) : (replace k v es).map (·.1) = es.map (·.1) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [replace]; split <;> simp_all

theorem holds_expand (lt : ∀ n k, 0 < n → idx n k < n) {log : List (K × V)} {m : Map K V} (h : Holds idx log m) : Holds idx log (expand idx m) := by
  have all : ∀ e, e ∈ (List.range m.count).flatMap m.buckets ↔ e ∈ m.buckets (idx m.count e.1) := fun e => by
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨fun ⟨j, _, e'⟩ => h.place j e e' ▸ e', fun e' => ⟨_, lt _ _ h.count, e'⟩⟩
  refine ⟨by have := h.count; simp only [expand]; omega, fun j e m' => ?_, fun j => ?_, fun k hk => ?_, fun j e m' => ?_⟩
  · simp only [expand, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at m'; exact m'.2
  · simp only [expand, List.pairwise_reverse]
    refine List.Pairwise.filter _ (List.Pairwise.imp (fun h => Ne.symm h) (List.pairwise_flatMap.2 ⟨fun j _ => h.apart j, ?_⟩))
    refine List.Pairwise.imp (fun {i j} l x hx y hy e => ?_) List.pairwise_lt_range
    have := h.place i x hx; have := h.place j y hy; rw [e] at *; omega
  · obtain ⟨e, he, rfl⟩ := h.there k hk
    exact ⟨e, by simp only [expand, List.mem_reverse, List.mem_filter, decide_eq_true_eq]; exact ⟨(all e).2 he, trivial⟩, rfl⟩
  · simp only [expand, List.mem_reverse, List.mem_filter] at m'
    exact h.value _ e ((all e).1 m'.1)

theorem holds_mapOf (lt : ∀ n k, 0 < n → idx n k < n) : ∀ log : List (K × V), Holds idx log (mapOf idx hold log)
  | [] => ⟨by simp [mapOf], by simp [mapOf], by simp [mapOf], by simp, by simp [mapOf]⟩
  | (k, v) :: log => by
    have h := holds_mapOf lt log
    simp only [mapOf, insert]
    generalize mapOf idx hold log = m at h
    split
    · next known =>
      simp only [List.any_eq_true, decide_eq_true_eq] at known
      have mem : ∀ {j e}, e ∈ (if j = idx m.count k then replace k v (m.buckets j) else m.buckets j) → e = (k, v) ∧ j = idx m.count k ∨ e ∈ m.buckets j ∧ e.1 ≠ k := by
        intro j e he
        split at he
        · next hj => rcases mem_replace (h.apart j) he with x | x
                     · exact .inl ⟨x.1, hj⟩
                     · exact .inr x
        · next hj => exact .inr ⟨he, fun e' => hj ((h.place j e he).symm.trans (by rw [e']))⟩
      refine ⟨h.count, fun j e he => ?_, fun j => ?_, fun k' hk' => ?_, fun j e he => ?_⟩
      · rcases mem he with ⟨rfl, rfl⟩ | x
        · rfl
        · exact h.place j e x.1
      · simp only
        split
        · have := h.apart j
          rw [← List.pairwise_map (f := fun e : K × V => e.1) (R := fun a b => a ≠ b)] at this ⊢
          rwa [replace_keys]
        · exact h.apart j
      · obtain ⟨x, hx, rfl⟩ : ∃ e ∈ m.buckets (idx m.count k'), e.1 = k' := by
          rcases List.mem_cons.1 hk' with e | e
          · subst e; exact known
          · exact h.there k' e
        by_cases e : idx m.count x.1 = idx m.count k
        · have : x.1 ∈ (replace k v (m.buckets (idx m.count x.1))).map (·.1) := by rw [replace_keys]; exact List.mem_map_of_mem hx
          obtain ⟨y, hy, e'⟩ := List.mem_map.1 this
          exact ⟨y, by simpa [e] using (e ▸ hy), e'⟩
        · exact ⟨x, by simpa [e] using hx, rfl⟩
      · rcases mem he with ⟨rfl, rfl⟩ | x
        · simp [get]
        · simp [get, Ne.symm x.2, h.value j e x.1]
    · next new =>
      simp only [List.any_eq_true, decide_eq_true_eq] at new
      have none' : get log k = none := by
        cases g : get log k with
        | none => rfl
        | some v' => exact (new (h.there k (get_mem.1 (by simp [g])))).elim
      have more : Holds idx ((k, v) :: log) { m with buckets := fun i => if i = idx m.count k then (k, v) :: m.buckets i else m.buckets i, size := m.size + 1 } := by
        have mem : ∀ {j e}, e ∈ (if j = idx m.count k then (k, v) :: m.buckets j else m.buckets j) → e = (k, v) ∧ j = idx m.count k ∨ e ∈ m.buckets j := by
          intro j e he
          split at he
          · next hj => exact (List.mem_cons.1 he).imp (⟨·, hj⟩) id
          · exact .inr he
        refine ⟨h.count, fun j e he => ?_, fun j => ?_, fun k' hk' => ?_, fun j e he => ?_⟩
        · rcases mem he with ⟨rfl, rfl⟩ | x
          · rfl
          · exact h.place j e x
        · simp only
          split
          · next hj => exact List.pairwise_cons.2 ⟨fun e he e' => new ⟨e, hj ▸ he, e'.symm⟩, h.apart j⟩
          · exact h.apart j
        · rcases List.mem_cons.1 hk' with e | e
          · exact ⟨(k, v), by simp [e], e.symm⟩
          · obtain ⟨x, hx, e'⟩ := h.there k' e
            refine ⟨x, ?_, e'⟩
            simp only; split
            · exact List.mem_cons_of_mem _ hx
            · exact hx
        · rcases mem he with ⟨rfl, rfl⟩ | x
          · simp [get]
          · have : e.1 ≠ k := fun e' => by have := h.value j e x; rw [e', none'] at this; cases this
            simp [get, Ne.symm this, h.value j e x]
      split
      · exact more
      · exact holds_expand idx lt more

/-- Of the keys alone: one that's there already changes nothing. -/
theorem keys_once (lt : ∀ n k, 0 < n → idx n k < n) (ks : List K) :
    mapOf idx hold (ks.map (·, ())) = mapOf idx hold ((firsts ks).map (·, ())) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mapOf, firsts]
    split
    · next h =>
      rw [ih]
      have there := (holds_mapOf idx hold lt ((firsts ks).map (·, ()))).there k (by simpa using h)
      generalize mapOf idx hold ((firsts ks).map (·, ())) = m at there
      have : (m.buckets (idx m.count k)).any (·.1 = k) = true := by simpa [List.any_eq_true] using there
      simp only [insert, this, ↓reduceIte]
      have same : ∀ es : List (K × Unit), replace k () es = es := fun es => by
        induction es with
        | nil => rfl
        | cons e es ih =>
          simp only [replace, ih]
          split
          · next h => exact congrArg (· :: es) (Prod.ext h.symm rfl)
          · rfl
      simp [same]
    · simp only [List.map_cons, mapOf, ih]

/-- **A map is known by the order in which its keys came first and by each one's last value,** bucket for bucket. -/
theorem same_map (lt : ∀ n k, 0 < n → idx n k < n) {log log' : List (K × V)} (keys : firsts (log.map (·.1)) = firsts (log'.map (·.1)))
    (value : ∀ k, get log k = get log' k) : mapOf idx hold log = mapOf idx hold log' := by
  have shape : (mapOf idx hold log).vals (fun _ _ => ()) = (mapOf idx hold log').vals (fun _ _ => ()) := by
    have key : ∀ l : List (K × V), (l.map fun e => (e.1, ())) = (l.map (·.1)).map (·, ()) := fun l => by simp [Function.comp_def]
    rw [mapOf_vals, mapOf_vals, key, key, keys_once idx hold lt, keys, ← keys_once idx hold lt]
  have h := holds_mapOf idx hold lt log
  have h' := holds_mapOf idx hold lt log'
  generalize mapOf idx hold log = m at shape h
  generalize mapOf idx hold log' = m' at shape h'
  obtain ⟨b, c, s⟩ := m
  obtain ⟨b', c', s'⟩ := m'
  simp only [Map.vals, Map.mk.injEq] at shape ⊢
  refine ⟨funext fun j => ?_, shape.2⟩
  have e := congrFun shape.1 j
  have v := h.value j
  have v' := h'.value j
  simp only at v v' e
  generalize b j = es at v e
  generalize b' j = es' at v' e
  induction es generalizing es' with
  | nil => cases es' with
    | nil => rfl
    | cons => simp at e
  | cons x es ih => cases es' with
    | nil => simp at e
    | cons y es' =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true] at e
      have a := v x (by simp)
      have a' := v' y (by simp)
      rw [value, e.1, a'] at a
      rw [ih (fun e he => v e (List.mem_cons_of_mem _ he)) es' (fun e he => v' e (List.mem_cons_of_mem _ he)) e.2]
      exact congrArg (· :: es') (Prod.ext e.1 (Option.some.inj a.symm))

end

/-! ## From the first import to the last -/

section
variable [DecidableEq N] {w : World N P Err} {a : Asks}

/-- What ours has of a module at the end is what Lean has of it, but for the parts of a pack's module that no import may ask of it (spec 017 FR65):
the private one, and the server's, where the module is taken without them. -/
structure IsTaken (a : Asks) (m m' : Mod P) : Prop where
  takes : m'.takes = m.takes
  phases : m'.phases = m.phases
  isMeta : m'.isMeta = m.isMeta
  code : m'.code = m.code
  parts : m'.parts = m.parts ∨ m.takes.all = false ∧ m'.parts = m.parts.take (few a)

omit [DecidableEq N] in
theorem whole_taken {n : N} {m : Mod P} {x : Met N P} (h : SameMod w a n m x) : IsTaken a m (x.whole w a).2 := by
  have hd := h.data
  have hc := h.code
  have of := h.of
  refine ⟨h.takes, h.phases, h.isMeta, ?_, ?_⟩
  · simp only [Met.whole]
    cases e : x.code with
    | files qs => rw [e] at hc; simp [Has.whole, hc.1]
    | held r => rw [e] at hc; rw [← of] at hc; simp [Has.whole, hc.2]
  · simp only [Met.whole]
    cases e : x.data with
    | files qs => rw [e] at hd; exact .inl (by simp [Has.whole, hd.1])
    | held r =>
      rw [e] at hd; rw [← of] at hd
      rw [h.takes]
      unfold limit
      cases t : m.takes.all with
      | true => exact .inl (by simp [Has.whole, hd.2])
      | false => exact .inr ⟨rfl, by simp [Has.whole, hd.2]⟩

/-- What ours leaves is what Lean leaves: the same modules in the same order, each with the same flags and parts. -/
theorem left_same {l : Lean N P} {f : Walk N P} (s : Same w a l f) :
    (left w a f).reverse.map (·.1) = l.names ∧ ∀ n, match get l.log n, get (left w a f) n with
      | some m, some m' => IsTaken a m m'
      | none, none => True
      | _, _ => False := by
  refine ⟨?_, fun n => ?_⟩
  · unfold left; rw [s.names, ← List.map_reverse, List.map_map, ← List.map_reverse]; rfl
  · have r := s.mods n
    have : get (left w a f) n = (find f.order n).map fun x => (x.whole w a).2 := by
      unfold left
      clear r s
      induction f.order with
      | nil => rfl
      | cons x xs ih =>
        have of : (x.whole w a).1 = x.of := rfl
        simp only [List.map_cons, get, find, ih, of]
        by_cases h : x.of = n <;> simp [h]
    rw [this]
    cases h : get l.log n <;> cases h' : find f.order n <;> rw [h, h'] at r
    · trivial
    · exact r.elim
    · exact r.elim
    · exact whole_taken r

/-- The walk that builds at once, from the first import to the last look at what these are. -/
theorem all_same (fuel : Nat) (is : List (Import N)) (up : Takes) : Ends w a (leanAll w a fuel is up) (ourAll w a true fuel is up) := by
  have start : Same w a {} ({} : Walk N P) := ⟨rfl, rfl, fun n => trivial⟩
  refine ends_then (go_same fuel is up {} {} start) fun l f s => ?_
  have same : ∀ i : Import N, (get l.log i.of).bind (·.main w) = (find f.order i.of).bind (·.main w a) := fun i => by
    have r := s.mods i.of
    cases h : get l.log i.of <;> cases h' : find f.order i.of <;> rw [h, h'] at r
    · rfl
    · exact r.elim
    · exact r.elim
    · exact (main_same r).symm
  simp only [same]
  split <;> exact ⟨rfl, s⟩

/-- **`walk` is `importModulesCore`: it ends with the same error or without one, and in both cases it leaves the same modules in the same order, each with
the same flags and parts.** -/
theorem walk_same (fuel : Nat) (is : List (Import N)) (up : Takes) :
    (walk w a fuel is up).2 = (leanAll w a fuel is up).2 ∧
    (walk w a fuel is up).1.reverse.map (·.1) = (leanAll w a fuel is up).1.names ∧
    ∀ n, match get (leanAll w a fuel is up).1.log n, get (walk w a fuel is up).1 n with
      | some m, some m' => IsTaken a m m'
      | none, none => True
      | _, _ => False := by
  have e := all_same (w := w) (a := a) fuel is up
  unfold walk
  simp only
  split
  · next h =>
    have r : IsRight w (ourAll w a false fuel is up) := h
    have one : ourAll w a true fuel is up = ourAll w a false fuel is up := by
      unfold ourAll at r ⊢
      refine andThen_same (fun f => ?_) r (lazy_same _ _ _ _) fun _ _ => rfl
      split <;> exact ⟨[], by simp⟩
    rw [one] at e
    exact ⟨e.1.symm, left_same e.2⟩
  · exact ⟨e.1.symm, left_same e.2⟩

end

/-! ## The map, and the names -/

section
variable [DecidableEq N] {w : World N P Err} {a : Asks} (idx : Nat → N → Nat) (hold : Nat → Nat → Bool)

/-- `state`: **the map made once of the list at the end has the buckets of the one that Lean changes module by module,** each with its entries in the same
order, whatever the names' hashes are; the module that a name has there is `walk_same`'s. -/
theorem map_same (lt : ∀ n k, 0 < n → idx n k < n) {l : Lean N P} {f : Walk N P} (s : Same w a l f) :
    (mapOf idx hold (left w a f)).vals (fun _ m => m.takes) = (mapOf idx hold l.log).vals (fun _ m => m.takes) ∧
    (mapOf idx hold (left w a f)).vals (fun _ m => m.phases) = (mapOf idx hold l.log).vals (fun _ m => m.phases) ∧
    ∀ (V : Type) (g : N → Mod P → V), (∀ n m m', IsTaken a m m' → g n m' = g n m) →
      (mapOf idx hold (left w a f)).vals g = (mapOf idx hold l.log).vals g := by
  have all : ∀ (V : Type) (g : N → Mod P → V), (∀ n m m', IsTaken a m m' → g n m' = g n m) →
      (mapOf idx hold (left w a f)).vals g = (mapOf idx hold l.log).vals g := fun V g hg => by
    rw [mapOf_vals, mapOf_vals]
    refine same_map idx hold lt ?_ fun n => ?_
    · simpa [left, Function.comp_def, Met.whole] using s.firsts.symm
    · have r := s.mods n
      have ours : get ((left w a f).map fun e => (e.1, g e.1 e.2)) n = (find f.order n).map fun x => g n (x.whole w a).2 := by
        clear s r
        unfold left
        induction f.order with
        | nil => rfl
        | cons x xs ih =>
          have of : (x.whole w a).1 = x.of := rfl
          simp only [List.map_cons, get, find, ih, of]
          by_cases h : x.of = n
          · subst h; simp
          · simp [h]
      have leans : get (l.log.map fun e => (e.1, g e.1 e.2)) n = (get l.log n).map (g n) := by
        clear s r
        induction l.log with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, get, ih]
          by_cases h : x.1 = n
          · subst h; simp
          · simp [h]
      rw [ours, leans]
      cases h : get l.log n <;> cases h' : find f.order n <;> rw [h, h'] at r
      · rfl
      · exact r.elim
      · exact r.elim
      · exact congrArg some (hg _ _ _ (whole_taken r))
  exact ⟨all _ _ fun _ _ _ h => h.takes, all _ _ fun _ _ _ h => h.phases, all⟩

end

/-! ## Controls -/

namespace Controls

/-- Modules `0` to `3`, all in packs, each with what its one part says; `broken` can't be built. -/
def packs (imports : Nat → List (Import Nat)) (broken : Nat → Bool) : World Nat (Says Nat) String where
  says := id
  find ir n := if ir then .ok (.files []) else if n < 4 then .ok (.held [⟨true, imports n⟩]) else .error s!"no module {n}"
  build ir n := if ir then .ok [] else if broken n then .error s!"{n} is broken" else .ok [⟨true, imports n⟩]
  right := by
    intro ir n r ps h h'
    split at h
    · cases h
    · split at h
      · cases h
        rw [ite_eq_right (by assumption)] at h'
        split at h'
        · cases h'
        · cases h'; rfl
      · cases h
  notAModule n := s!"{n} is no module"

def pub (n : Nat) : Import Nat := ⟨n, false, true, false⟩
def asks : Asks := ⟨false, false, false⟩
def root : Takes := ⟨true, true, true, false⟩

/-- `0` is broken, `1` isn't, and `9` is nowhere. Lean reads `0` before it looks for `9`. -/
def two : World Nat (Says Nat) String := packs (fun _ => []) (· = 0)

/-- What the walk ends with that builds nothing on its way is another error than Lean's, and another state: it has come to `0` and `1`, Lean to nothing. -/
theorem the_walk_goes_on_past_what_cannot_be_built :
    (leanAll two asks 9 [pub 0, pub 1, pub 9] root).2 = some (some "0 is broken") ∧
    (leanAll two asks 9 [pub 0, pub 1, pub 9] root).1.names = [] ∧
    (ourAll two asks false 9 [pub 0, pub 1, pub 9] root).2 = some (some "no module 9") ∧
    (ourAll two asks false 9 [pub 0, pub 1, pub 9] root).1.order.map (·.of) = [1, 0] ∧
    (walk two asks 9 [pub 0, pub 1, pub 9] root).2 = some (some "0 is broken") ∧
    (walk two asks 9 [pub 0, pub 1, pub 9] root).1.map (·.1) = [] := by
  decide

/-- An import's state after an error is what it had come to: `1`, before `9`. Nothing of that is built twice: it's the first walk's. -/
theorem an_error_leaves_what_was_there :
    bad two (ourAll two asks false 9 [pub 1, pub 9] root).1.held = none ∧
    (leanAll two asks 9 [pub 1, pub 9] root).1.names = [1] ∧ (walk two asks 9 [pub 1, pub 9] root).1.map (·.1) = [1] ∧
    (walk two asks 9 [pub 1, pub 9] root).2 = some (some "no module 9") := by
  decide

end Controls

end WalkOfAnImport

#print axioms WalkOfAnImport.go_same
#print axioms WalkOfAnImport.lazy_same
#print axioms WalkOfAnImport.walk_same
#print axioms WalkOfAnImport.same_map
#print axioms WalkOfAnImport.map_same
#print axioms WalkOfAnImport.Controls.the_walk_goes_on_past_what_cannot_be_built
#print axioms WalkOfAnImport.Controls.an_error_leaves_what_was_there
