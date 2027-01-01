/-!
# The walk over the modules below another one (spec 031 FR143)

Before Lake builds a module, it walks all modules below it and asks two jobs of each: what it imports, and which files its importers are given
(`fetchTransImportArts`, `src/lake/Lake/Build/Module.lean`). A module in the middle of a large library has thousands below it, and each module of a build asks
the same jobs again. Ours keeps what a job said once it was done, for all modules of the build, and goes by numbers where Lake goes by names.

What has to hold: **it goes the same way and comes to the same end.** `lakeStep` is Lake's walk, line by line as in its source, and with it what slean
does beside it: a module that nobody builds may bring others (spec 031 FR138). `flatStep` is ours, with whatever the other threads have put into the
table meanwhile. `step_same`: from states that are the same (`Same`) both come to states that are the same, or to the same error. So they do in any
number of steps (`runs_are_the_same`): each module gets the same files in the same map, and the build says the same lines, in the same order.

* What's in the table is right (`Right`), whoever puts it there and when: a thread keeps what the job itself said to it, and only where the job
  logged nothing (`kept_is_right`). A job that's done stays as it is.
* A number is one key's for good, and each key has one (`number_tells`, `number_stays`).
* Two controls: a table that keeps what a job said together with lines would lose the lines (`Controls.a_line_is_lost`); and one that goes by the
  module's name alone gives the files of another package's module (`Controls.another_package_s_files`).

Not here: that the walk ends (Lake's is a `partial def`; ours takes as many steps), and that a job has one value for good, which is how a task is. (So it's
the same whether Lake has it from the snapshot of the store that it takes first, or from the store.)

| here | in the code | as read |
|---|---|---|
| `flatStep`, but for the map | `ports/slean-lake/src/build/below.rs` `visit_below` | `52de4f53` |
| `flatStep`'s map: `putAll` | `ports/slean-lake/src/build/below.rs` `trans_import_arts` | `47ba3a9e` |
| `firsts` | `ports/slean-lake/src/build/below.rs` `packs_below` | `58484d7f` |
| the same: the pack of a module's files | `ports/slean-lake/src/build/below.rs` `Below::rows` | `26861395` |
| `pushes` | `ports/slean-lake/src/build/below.rs` `Walk::enqueue` | `ba374190` |
| `said`, `kept_is_right` | `ports/slean-lake/src/build/below.rs` `Walk::said` | `d7b5098c` |
| `World.server`, `World.isPrivate`, `Known.there` | `ports/slean-lake/src/build/below.rs` `parts_of` | `83e92138` |
| `number`: of modules | `ports/slean-lake/src/build/below.rs` `Table::number` | `45654545` |
| `number`: of names | `ports/slean-lake/src/build/below.rs` `Numbers::name` | `f36237f0` |
| `numbered` | `ports/slean-lake/src/build/below.rs` `Table::imports` | `fdcaa560` |
| the table is one build's | `ports/slean-lake/src/build/fetch.rs` `kept_in` | `c0b72423` |
| which jobs are asked | `ports/slean-lake/src/build/module_imports.rs` `from_here` | `f1934615` |
| what the setup's walk begins with | `ports/slean-lake/src/build/module_imports.rs` `module_setup` | `68b8c2b5` |
| the same, without a setup | `ports/slean-lake/src/build/module_imports.rs` `packs_below` | `c13cbcb2` |
-/

namespace WalkBelow

variable {Mod Name X Arts Err Line : Type}

/-- What an import names: a module of the workspace, or one that nobody builds. -/
inductive Of (M X : Type) where
  | mod (m : M)
  | nobodys (x : X)

/-- `ModuleImport`: with its `import all`, `public import` and `meta import`. -/
structure Import (M X : Type) where
  of : Of M X
  all : Bool
  exported : Bool
  isMeta : Bool

/-- `TransImportEntry`. -/
structure Entry (M : Type) where
  m : M
  all : Bool
  needsMeta : Bool

/-- What a job gives, or a question to it: a value with the lines that it logged, or an error. -/
abbrev Said (Err Line T : Type) := Except Err (T × List Line)

structure World (Mod Name X Arts Err Line : Type) where
  name : Mod → Name
  /-- The job `input`'s imports, once it's done. -/
  imports : Mod → Said Err Line (List (Import Mod X))
  /-- The job `metaExportInfo`'s `arts` and `allArts`, once it's done. -/
  files : Mod → Said Err Line (Arts × Arts)
  /-- The modules that come with one that nobody builds. -/
  brought : X → Said Err Line (List Mod)
  /-- `arts.oleanServer?.isSome` -/
  server : Arts → Bool
  /-- `arts.oleanPrivate?.isSome` -/
  isPrivate : Arts → Bool

/-- `OLeanLevel`: how much of its imports the file is loaded with. -/
inductive Level where
  | exported | server | «private»
  deriving DecidableEq

def set {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x

/-- The body of `enqueue importAll needsMeta input q`'s `foldr`: what the import `i` puts on the stack `q`. -/
def push {M : Type} (brought : X → Said Err Line (List M)) (level : Level) (all needsMeta : Bool) (i : Import M X) (q : List (Entry M)) (log : List Line) :
    Said Err Line (List (Entry M)) :=
  let reachable := all || i.exported
  let importAll := level == .private || (all && i.all)
  let needsMeta := needsMeta || (reachable && i.isMeta)
  bif reachable || needsMeta || level != .exported then
    match i.of with
    | .mod m => .ok (⟨m, importAll, needsMeta⟩ :: q, log)
    | .nobodys x =>
      match brought x with
      | .error e => .error e
      | .ok (ms, lines) => .ok ((ms.map (⟨·, true, true⟩)).reverse ++ q, log ++ lines)
  else .ok (q, log)

/-- `enqueue importAll needsMeta input q`: a `foldr` over the imports, `q` with the entry in front that's taken next. -/
def pushes {M : Type} (brought : X → Said Err Line (List M)) (level : Level) (all needsMeta : Bool) :
    List (Import M X) → List (Entry M) → List Line → Said Err Line (List (Entry M))
  | [], q, log => .ok (q, log)
  | i :: is, q, log =>
    match pushes brought level all needsMeta is q log with
    | .error e => .error e
    | .ok (q, log) => push brought level all needsMeta i q log

/-! ## Lake's walk -/

structure Lake (Mod Name Arts Line : Type) where
  s : Name → Option Arts
  allVisited : Name → Bool
  metaVisited : Name → Bool
  q : List (Entry Mod)
  log : List Line

section
variable [DecidableEq Name] (w : World Mod Name X Arts Err Line) (level : Level)

/-- The rest of `walk`, where the module is new or gets wider. -/
def lakeVisit (l : Lake Mod Name Arts Line) (e : Entry Mod) (q : List (Entry Mod)) : Except Err (Lake Mod Name Arts Line) :=
  let n := w.name e.m
  let allVisited := if e.all then set l.allVisited n true else l.allVisited
  let metaVisited := if e.needsMeta then set l.metaVisited n true else l.metaVisited
  let wantAll := allVisited n || (l.s n).any w.isPrivate
  match w.files e.m with
  | .error x => .error x
  | .ok ((plain, all), lines) =>
    let s := set l.s n (some (if wantAll then all else plain))
    match w.imports e.m with
    | .error x => .error x
    | .ok (is, more) =>
      match pushes w.brought level e.all e.needsMeta is q (l.log ++ lines ++ more) with
      | .error x => .error x
      | .ok (q, log) => .ok { s, allVisited, metaVisited, q, log }

/-- `walk`: one turn of it. -/
def lakeStep (l : Lake Mod Name Arts Line) : Except Err (Lake Mod Name Arts Line) :=
  match l.q with
  | [] => .ok l
  | e :: q =>
    let n := w.name e.m
    let doAll := e.all && !l.allVisited n
    let doMeta := e.needsMeta && !l.metaVisited n
    match l.s n with
    | some arts => if w.server arts && (doAll || doMeta) then lakeVisit w level l e q else .ok { l with q }
    | none => lakeVisit w level l e q

end

/-! ## Ours -/

/-- `THERE`, `SERVER`, `PRIVATE`, `ALL_VISITED`, `META_VISITED`. -/
structure Known where
  there : Bool
  server : Bool
  isPrivate : Bool
  all : Bool
  needsMeta : Bool

structure Flat (Name Arts Line : Type) where
  s : Name → Option Arts
  /-- By a name's number. -/
  known : Nat → Known
  q : List (Entry Nat)
  log : List Line

/-- What jobs said, by a module's number. -/
structure Table (X Arts : Type) where
  imports : Nat → Option (List (Import Nat X))
  files : Nat → Option (Arts × Arts)

/-- What a number is of: `mod` of a module's is that module, and no two names have one number. -/
structure Numbered (num : Mod → Nat) (mod : Nat → Mod) (nameNum : Name → Nat) : Prop where
  back : ∀ m, mod (num m) = m
  names : ∀ {a b}, nameNum a = nameNum b → a = b

def Of.map (num : Mod → Nat) : Of Mod X → Of Nat X
  | .mod m => .mod (num m)
  | .nobodys x => .nobodys x

def Import.map (num : Mod → Nat) (i : Import Mod X) : Import Nat X := ⟨i.of.map num, i.all, i.exported, i.isMeta⟩

def Entry.map (num : Mod → Nat) (e : Entry Mod) : Entry Nat := ⟨num e.m, e.all, e.needsMeta⟩

/-- A question's answer with modules' numbers in the place of the modules. -/
def numbered {A B : Type} (f : A → B) : Said Err Line (List A) → Said Err Line (List B)
  | .error e => .error e
  | .ok (v, lines) => .ok (v.map f, lines)

/-- What a job said: as it's kept, else as the job says it now. -/
def said {T : Type} (kept : Option T) (job : Said Err Line T) : Said Err Line T :=
  match kept with
  | some v => .ok (v, [])
  | none => job

section
variable [DecidableEq Name] (w : World Mod Name X Arts Err Line) (num : Mod → Nat) (mod : Nat → Mod) (nameNum : Name → Nat) (level : Level)

/-- One turn of ours; `t` is the table as it's seen for the files, and `t'` as it's seen for the imports. -/
def flatStep (t t' : Table X Arts) (f : Flat Name Arts Line) : Except Err (Flat Name Arts Line) :=
  match f.q with
  | [] => .ok f
  | e :: q =>
    let name := w.name (mod e.m)
    let k := f.known (nameNum name)
    let widens := (e.all && !k.all) || (e.needsMeta && !k.needsMeta)
    if k.there && !(k.server && widens) then .ok { f with q }
    else
      let all := k.all || e.all
      let needsMeta := k.needsMeta || e.needsMeta
      let wantAll := all || k.isPrivate
      match said (t.files e.m) (w.files (mod e.m)) with
      | .error x => .error x
      | .ok (files, lines) =>
        let arts := if wantAll then files.2 else files.1
        let known := set f.known (nameNum name) ⟨true, w.server arts, w.isPrivate arts, all, needsMeta⟩
        let s := set f.s name (some arts)
        match said (t'.imports e.m) (numbered (Import.map num) (w.imports (mod e.m))) with
        | .error x => .error x
        | .ok (is, more) =>
          match pushes (fun x => numbered num (w.brought x)) level e.all e.needsMeta is q (f.log ++ lines ++ more) with
          | .error x => .error x
          | .ok (q, log) => .ok { s, known, q, log }

/-- What's kept is what the job says, and it logged nothing. -/
structure Right (t : Table X Arts) : Prop where
  imports : ∀ n is, t.imports n = some is → numbered (Import.map num) (w.imports (mod n)) = .ok (is, [])
  files : ∀ n fs, t.files n = some fs → w.files (mod n) = .ok (fs, [])

/-- The same state. -/
structure Same (l : Lake Mod Name Arts Line) (f : Flat Name Arts Line) : Prop where
  s : f.s = l.s
  q : f.q = l.q.map (Entry.map num)
  log : f.log = l.log
  known : ∀ n, f.known (nameNum n) =
    ⟨(l.s n).isSome, (l.s n).any w.server, (l.s n).any w.isPrivate, l.allVisited n, l.metaVisited n⟩

/-- Both at the same state, or at the same error. -/
def Together : Except Err (Lake Mod Name Arts Line) → Except Err (Flat Name Arts Line) → Prop
  | .ok l, .ok f => Same w num nameNum l f
  | .error e, .error e' => e = e'
  | _, _ => False

end

/-! ## The table -/

/-- It begins with nothing in it. -/
theorem nothing_is_right (w : World Mod Name X Arts Err Line) (num : Mod → Nat) (mod : Nat → Mod) :
    Right w num mod ⟨fun _ => none, fun _ => none⟩ :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

/-- `Walk::said`: a thread keeps what the job said to it, where that logged nothing. (Both facets; one at a time.) -/
theorem kept_is_right (w : World Mod Name X Arts Err Line) (num : Mod → Nat) (mod : Nat → Mod) {t : Table X Arts} (r : Right w num mod t) (m : Nat) :
    (∀ is, numbered (Import.map num) (w.imports (mod m)) = .ok (is, []) → Right w num mod { t with imports := set t.imports m (some is) }) ∧
    (∀ fs, w.files (mod m) = .ok (fs, []) → Right w num mod { t with files := set t.files m (some fs) }) := by
  refine ⟨fun is h => ⟨fun n js hn => ?_, r.files⟩, fun fs h => ⟨r.imports, fun n gs hn => ?_⟩⟩
  · by_cases e : n = m
    · subst e; simp [set] at hn; exact hn ▸ h
    · simp only [set, e, ↓reduceIte] at hn; exact r.imports n js hn
  · by_cases e : n = m
    · subst e; simp [set] at hn; exact hn ▸ h
    · simp only [set, e, ↓reduceIte] at hn; exact r.files n gs hn

/-- So whoever asks has what the job says, kept or not. -/
theorem said_is_the_job_s {T : Type} (kept : Option T) (job : Said Err Line T) (h : ∀ v, kept = some v → job = .ok (v, [])) : said kept job = job := by
  cases kept with
  | none => rfl
  | some v => exact (h v rfl).symm

/-! ## The walks -/

/-- Going by numbers changes nothing in what's put on the stack: by one import, -/
theorem push_by_number (num : Mod → Nat) (brought : X → Said Err Line (List Mod)) (level : Level) (all needsMeta : Bool) (i : Import Mod X) (q : List (Entry Mod))
    (log : List Line) :
    push (fun x => numbered num (brought x)) level all needsMeta (i.map num) (q.map (Entry.map num)) log =
      numbered (Entry.map num) (push brought level all needsMeta i q log) := by
  obtain ⟨of, iAll, exported, isMeta⟩ := i
  simp only [push, Import.map]
  cases (all || exported || (needsMeta || (all || exported) && isMeta) || level != .exported) with
  | false => rfl
  | true => cases of with
    | mod m => rfl
    | nobodys x => cases h : brought x with
      | error e => simp [Of.map, h, numbered]
      | ok b => simp [Of.map, h, numbered, Entry.map, Function.comp_def]

/-- and by all of them. -/
theorem pushes_by_number (num : Mod → Nat) (brought : X → Said Err Line (List Mod)) (level : Level) (all needsMeta : Bool) (is : List (Import Mod X)) (q : List (Entry Mod))
    (log : List Line) :
    pushes (fun x => numbered num (brought x)) level all needsMeta (is.map (Import.map num)) (q.map (Entry.map num)) log =
      numbered (Entry.map num) (pushes brought level all needsMeta is q log) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, pushes, ih]
    cases pushes brought level all needsMeta is q log with
    | error e => rfl
    | ok r => exact push_by_number num brought level all needsMeta i r.1 r.2

variable [DecidableEq Name] (w : World Mod Name X Arts Err Line) {num : Mod → Nat} {mod : Nat → Mod} {nameNum : Name → Nat}

private theorem known_set (h : Numbered num mod nameNum) (k : Nat → Known) (n : Name) (v : Known) (m : Name) :
    set k (nameNum n) v (nameNum m) = if m = n then v else k (nameNum m) := by
  by_cases e : m = n
  · subst e; simp [set]
  · have : nameNum m ≠ nameNum n := fun x => e (h.names x)
    simp [set, e, this]

/-- The turn where a module is new or gets wider, with the tables as any other thread has left them. -/
private theorem visit_same (h : Numbered num mod nameNum) (level : Level) {t t' : Table X Arts} (r : Right w num mod t) (r' : Right w num mod t')
    {l : Lake Mod Name Arts Line} {f : Flat Name Arts Line} (same : Same w num nameNum l f) (e : Entry Mod) (q : List (Entry Mod)) (hq : l.q = e :: q)
    (go : ¬ ((l.s (w.name e.m)).isSome && !((l.s (w.name e.m)).any w.server &&
      ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m))))) = true) :
    Together w num nameNum (lakeVisit w level l e q) (flatStep w num mod nameNum level t t' f) := by
  have fq : f.q = e.map num :: q.map (Entry.map num) := by rw [same.q, hq]; rfl
  unfold flatStep
  rw [fq]
  simp only [Entry.map, h.back, same.known]
  rw [ite_eq_right go]
  rw [said_is_the_job_s _ _ (fun v hv => by have := r.files _ v hv; rwa [h.back] at this)]
  unfold lakeVisit
  cases w.files e.m with
  | error x => simp [Together]
  | ok a =>
    obtain ⟨⟨plain, all⟩, lines⟩ := a
    simp only
    rw [said_is_the_job_s _ _ (fun v hv => by have := r'.imports _ v hv; rwa [h.back] at this)]
    cases w.imports e.m with
    | error x => simp [numbered, Together]
    | ok b =>
      obtain ⟨is, more⟩ := b
      have : numbered (Err := Err) (Import.map num) (.ok (is, more)) = .ok (is.map (Import.map num), more) := rfl
      rw [this]
      simp only [same.log]
      rw [pushes_by_number num w.brought level e.all e.needsMeta is q]
      cases pushes w.brought level e.all e.needsMeta is q (l.log ++ lines ++ more) with
      | error x => simp [numbered, Together]
      | ok c =>
        obtain ⟨q', log'⟩ := c
        have both (a b : Bool) (v : Name → Bool) (m n : Name) : (if a then set v n true else v) m = if m = n then v n || a else v m := by
          cases a <;> by_cases e : m = n <;> simp [set, e]
        have wants : ((if e.all then set l.allVisited (w.name e.m) true else l.allVisited) (w.name e.m) || (l.s (w.name e.m)).any w.isPrivate) =
            (l.allVisited (w.name e.m) || e.all || (l.s (w.name e.m)).any w.isPrivate) := by rw [both _ true]; simp
        simp only [numbered, Together]
        refine ⟨?_, rfl, rfl, fun n => ?_⟩
        · simp only [same.s, wants]
        · dsimp only
          rw [known_set h, wants, both _ true, both _ true]
          by_cases x : n = w.name e.m
          · subst x; simp [set]
          · simp [set, x, same.known]

/-- **A turn of ours does what a turn of Lake's does.** -/
theorem step_same (h : Numbered num mod nameNum) (level : Level) {t t' : Table X Arts} (r : Right w num mod t) (r' : Right w num mod t')
    {l : Lake Mod Name Arts Line} {f : Flat Name Arts Line} (same : Same w num nameNum l f) :
    Together w num nameNum (lakeStep w level l) (flatStep w num mod nameNum level t t' f) := by
  cases hq : l.q with
  | nil =>
    have fq : f.q = [] := by rw [same.q, hq]; rfl
    simp only [lakeStep, hq, flatStep, fq, Together]; exact same
  | cons e q =>
    by_cases go : ((l.s (w.name e.m)).isSome && !((l.s (w.name e.m)).any w.server &&
      ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m))))) = true
    · have fq : f.q = e.map num :: q.map (Entry.map num) := by rw [same.q, hq]; rfl
      have ours : flatStep w num mod nameNum level t t' f = .ok { f with q := q.map (Entry.map num) } := by
        unfold flatStep; rw [fq]; simp only [Entry.map, h.back, same.known]; rw [ite_eq_left go]
      rw [ours]
      cases hs : l.s (w.name e.m) with
      | none => rw [hs] at go; simp at go
      | some arts =>
        rw [hs] at go
        have no : (w.server arts && ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m)))) = false := by
          simp only [Option.isSome_some, Option.any_some, Bool.true_and] at go
          cases h : (w.server arts && ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m))))
          · rfl
          · rw [h] at go; cases go
        simp only [lakeStep, hq, hs, no, Bool.false_eq_true, ↓reduceIte, Together]
        exact ⟨same.s, rfl, same.log, same.known⟩
    · have := visit_same w h level r r' same e q hq go
      cases hs : l.s (w.name e.m) with
      | none => simpa only [lakeStep, hq, hs] using this
      | some arts =>
        rw [hs] at go
        have yes : (w.server arts && ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m)))) = true := by
          simp only [Option.isSome_some, Option.any_some, Bool.true_and] at go
          cases h : (w.server arts && ((e.all && !l.allVisited (w.name e.m)) || (e.needsMeta && !l.metaVisited (w.name e.m))))
          · rw [h] at go; exact absurd rfl go
          · rfl
        simpa only [lakeStep, hq, hs, yes, ↓reduceIte] using this

/-! ## From the first turn to the last -/

/-- `n` turns of Lake's walk. -/
def lakeRun (level : Level) : Nat → Lake Mod Name Arts Line → Except Err (Lake Mod Name Arts Line)
  | 0, l => .ok l
  | n + 1, l => match lakeStep w level l with
    | .error e => .error e
    | .ok l => lakeRun level n l

/-- `n` turns of ours, each with the tables of its moment. -/
def flatRun (num : Mod → Nat) (mod : Nat → Mod) (nameNum : Name → Nat) (level : Level) (seen : Nat → Table X Arts × Table X Arts) :
    Nat → Flat Name Arts Line → Except Err (Flat Name Arts Line)
  | 0, f => .ok f
  | n + 1, f => match flatStep w num mod nameNum level (seen n).1 (seen n).2 f with
    | .error e => .error e
    | .ok f => flatRun num mod nameNum level seen n f

/-- **After any number of turns both are at the same state, or have ended with the same error,** whatever the other threads put into the tables. -/
theorem runs_are_the_same (h : Numbered num mod nameNum) (level : Level) (seen : Nat → Table X Arts × Table X Arts)
    (r : ∀ n, Right w num mod (seen n).1 ∧ Right w num mod (seen n).2) (n : Nat) {l : Lake Mod Name Arts Line} {f : Flat Name Arts Line} (same : Same w num nameNum l f) :
    Together w num nameNum (lakeRun w level n l) (flatRun w num mod nameNum level seen n f) := by
  induction n generalizing l f with
  | zero => exact same
  | succ n ih =>
    have := step_same w h level (r n).1 (r n).2 same
    unfold lakeRun flatRun
    cases hl : lakeStep w level l with
    | error e => cases hf : flatStep w num mod nameNum level (seen n).1 (seen n).2 f with
      | error e' => rw [hl, hf] at this; exact this
      | ok f' => rw [hl, hf] at this; exact this.elim
    | ok l' => cases hf : flatStep w num mod nameNum level (seen n).1 (seen n).2 f with
      | error e' => rw [hl, hf] at this; exact this.elim
      | ok f' => rw [hl, hf] at this; exact ih this

/-- So where Lake's has nothing left to do, neither has ours, and it has the same map and the same lines. -/
theorem same_end (h : Numbered num mod nameNum) (level : Level) (seen : Nat → Table X Arts × Table X Arts)
    (r : ∀ n, Right w num mod (seen n).1 ∧ Right w num mod (seen n).2) (n : Nat) {l l' : Lake Mod Name Arts Line} {f : Flat Name Arts Line} (same : Same w num nameNum l f)
    (e : lakeRun w level n l = .ok l') (done : l'.q = []) :
    ∃ f', flatRun w num mod nameNum level seen n f = .ok f' ∧ f'.q = [] ∧ f'.s = l'.s ∧ f'.log = l'.log := by
  have t := runs_are_the_same w h level seen r n same
  rw [e] at t
  cases hf : flatRun w num mod nameNum level seen n f with
  | error x => rw [hf] at t; exact t.elim
  | ok f' => rw [hf] at t; exact ⟨f', rfl, by rw [t.q, done]; rfl, t.s, t.log⟩

omit [DecidableEq Name] in
/-- Both begin at the same state: `directArts`, nobody visited, and the direct imports' own imports on the stack, which `pushes` puts there in both. -/
theorem same_start (directArts : Name → Option Arts) (q : List (Entry Mod)) (log : List Line) (known : Nat → Known)
    (k : ∀ n, known (nameNum n) = ⟨(directArts n).isSome, (directArts n).any w.server, (directArts n).any w.isPrivate, false, false⟩) :
    Same w num nameNum ⟨directArts, fun _ => false, fun _ => false, q, log⟩ ⟨directArts, known, q.map (Entry.map num), log⟩ :=
  ⟨rfl, rfl, rfl, k⟩

/-! ## The packs alone (spec 043 FR34)

Whether a module stays as it is, though one below it changed, is asked with the packs that its setup would name, and without that setup: the walk is the same
one (`visit_below`), and what it puts is listed in place of a map. -/

/-- The map once each of `ps` was put into it, in order: what `trans_import_arts` does with what the walk gives it. -/
def putAll {V : Type} (s : Name → Option V) (ps : List (Name × V)) : Name → Option V := ps.foldl (fun s p => set s p.1 (some p.2)) s

/-- Of each name the first in `ps`, but for those `seen`: `packs_below`, which goes from the last to the first. -/
def firsts {V : Type} (seen : List Name) : List (Name × V) → List (Name × V)
  | [] => []
  | p :: ps => if p.1 ∈ seen then firsts seen ps else p :: firsts (p.1 :: seen) ps

theorem putAll_eq {V : Type} (ps : List (Name × V)) : ∀ (s : Name → Option V) (n : Name),
    putAll s ps n = ((ps.reverse.find? (·.1 = n)).map (·.2)).or (s n) := by
  induction ps with
  | nil => intro s n; simp [putAll]
  | cons p ps ih =>
    intro s n
    have : putAll s (p :: ps) = putAll (set s p.1 (some p.2)) ps := rfl
    rw [this, ih, List.reverse_cons, List.find?_append]
    cases h : ps.reverse.find? (·.1 = n) with
    | some q => simp
    | none =>
      by_cases e : p.1 = n
      · subst e; simp [set]
      · have e' : n ≠ p.1 := fun x => e x.symm
        simp [set, e, e']

theorem mem_firsts {V : Type} : ∀ (ps : List (Name × V)) (seen : List Name) (n : Name) (v : V),
    (n, v) ∈ firsts seen ps ↔ n ∉ seen ∧ (ps.find? (·.1 = n)).map (·.2) = some v
  | [], seen, n, v => by simp [firsts]
  | p :: ps, seen, n, v => by
    unfold firsts
    split
    · next h =>
      rw [mem_firsts ps seen n v]
      by_cases e : p.1 = n
      · subst e; simp [h]
      · simp [e]
    · next h =>
      rw [List.mem_cons, mem_firsts ps (p.1 :: seen) n v]
      by_cases e : p.1 = n
      · subst e
        simp only [List.mem_cons, not_true_eq_false, false_and, or_false, h, not_false_eq_true, decide_true, List.find?_cons_of_pos, Option.map_some,
          Option.some.injEq, true_and]
        exact ⟨fun q => (congrArg Prod.snd q).symm, fun q => by rw [← q]⟩
      · have : n ≠ p.1 := fun x => e x.symm
        have : (n, v) ≠ p := fun x => e (by rw [← x])
        simp [*]

/-- **They're those that the setup names, each once:** the direct imports' files (`direct`, as the map lists them), and over them what the walk puts (`ps`). -/
theorem packs_are_the_map {V : Type} (direct ps : List (Name × V)) (n : Name) (v : V) :
    (n, v) ∈ firsts [] (direct ++ ps).reverse ↔ putAll (putAll (fun _ => none) direct) ps n = some v := by
  rw [mem_firsts, putAll_eq, putAll_eq, List.reverse_append, List.find?_append]
  cases h : ps.reverse.find? (·.1 = n) <;> simp

/-! ## The numbers -/

/-- The keys that have a number, the first one's 0. A new one gets the next. -/
def number {K : Type} [DecidableEq K] (ks : List K) (k : K) : List K × Nat :=
  match ks.findIdx? (fun x => decide (x = k)) with
  | some i => (ks, i)
  | none => (ks ++ [k], ks.length)

/-- The number that a key is given is its own. -/
theorem number_tells {K : Type} [DecidableEq K] (ks : List K) (k : K) : (number ks k).1[(number ks k).2]? = some k := by
  unfold number
  split
  · next i h =>
    obtain ⟨hi, hk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some (of_decide_eq_true hk)
  · simp

/-- It stays so, whoever is given one later. So no two keys ever have one number, and a key's is always the same. -/
theorem number_stays {K : Type} [DecidableEq K] (ks : List K) (k : K) (i : Nat) (other : K) (h : ks[i]? = some other) :
    (number ks k).1[i]? = some other := by
  unfold number
  split
  · exact h
  · have : i < ks.length := by
      rcases Nat.lt_or_ge i ks.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp only
    rw [List.getElem?_append_left this]; exact h

/-! ## Controls -/

namespace Controls

/-- One module, `0`, whose job of its files says a line. -/
def logs : World Nat Nat Unit Bool Unit String where
  name := id
  imports _ := .ok ([], [])
  files _ := .ok ((false, false), ["a warning"])
  brought _ := .ok ([], [])
  server _ := false
  isPrivate _ := false

def lines {T : Type} (log : T → List String) : Except Unit T → List String
  | .ok t => log t
  | .error _ => []

/-- A table that keeps what a job said, though that logged a line: the next module's build doesn't say it. -/
theorem a_line_is_lost :
    lines Lake.log (lakeStep logs .exported ⟨fun _ => none, fun _ => false, fun _ => false, [⟨0, false, false⟩], []⟩) = ["a warning"] ∧
    lines Flat.log (flatStep logs id id id .exported ⟨fun _ => none, fun _ => some (false, false)⟩ ⟨fun _ => none, fun _ => none⟩
      ⟨fun _ => none, fun _ => ⟨false, false, false, false, false⟩, [⟨0, false, false⟩], []⟩) = [] := by
  decide

/-- Two packages, `false` and `true`, each with a module of the name `0`; its files are the package's. -/
def two : World Bool Nat Unit Bool Unit String where
  name _ := 0
  imports _ := .ok ([], [])
  files p := .ok ((p, p), [])
  brought _ := .ok ([], [])
  server _ := false
  isPrivate _ := false

def filesOf {T : Type} (s : T → Nat → Option Bool) : Except Unit T → Option Bool
  | .ok t => s t 0
  | .error _ => none

/-- Numbers by the name alone: whoever asked first decides whose files the module of that name has. -/
theorem another_package_s_files :
    filesOf Lake.s (lakeStep two .exported ⟨fun _ => none, fun _ => false, fun _ => false, [⟨true, false, false⟩], []⟩) = some true ∧
    filesOf Flat.s (flatStep two (fun _ => 0) (fun _ => true) id .exported ⟨fun _ => none, fun _ => some (false, false)⟩ ⟨fun _ => none, fun _ => none⟩
      ⟨fun _ => none, fun _ => ⟨false, false, false, false, false⟩, [⟨0, false, false⟩], []⟩) = some false := by
  decide

end Controls

end WalkBelow

#print axioms WalkBelow.step_same
#print axioms WalkBelow.runs_are_the_same
#print axioms WalkBelow.same_end
#print axioms WalkBelow.same_start
#print axioms WalkBelow.packs_are_the_map
#print axioms WalkBelow.nothing_is_right
#print axioms WalkBelow.kept_is_right
#print axioms WalkBelow.number_tells
#print axioms WalkBelow.number_stays
#print axioms WalkBelow.Controls.a_line_is_lost
#print axioms WalkBelow.Controls.another_package_s_files
