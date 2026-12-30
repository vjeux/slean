/-!
# `grind` goes on from where the last one with the same hypotheses stood (spec 027 FR75, spec 006 FR19)

After `constructor <;> grind` each goal has the hypotheses of the one before it. `grind` begins with a step that prepares them
(`processHypotheses`), and slean keeps what the last one left there. A later call takes it over where its own step would do the same.

What has to hold: **what's taken over is what the step would leave now**, with as many names and as many heartbeats, whatever was added
to the environment in between, but for entries of caches that nobody can ask for (`taken_over_is_the_steps`, `no_limit_is_passed`); and
what comes after the step can't tell (`a_cache_without_them_answers_the_same`, `the_rest_is_the_same`).

## The model

A step is a program (`Prog`): one thing after the other, each chosen by what came before. It asks the environment something and goes on
by the answer. It makes a name. It asks which of two names' hashes is the lower one. It charges heartbeats. At its end it leaves a state
and the entries of its caches, in which its names may stand anywhere (`Made`). Nothing is said of what the questions, the answers and
the states are.

What a step begins with, the hypotheses, `grind`'s parameters and the contexts and states of its monads, is compared by content. So a
later step that begins the same is the same program, and there is one `p` below for both.

**The names are the one thing that differs:** the later step's have other numbers. A program knows a name of its own by which of them it
is (`Fin k`, the `k` made so far): two are the same in one run where they are in the other, and neither is one from before the step. A
program can have set the generator back, and an import has names of variables, too, with whatever numbers they had when it was made: a
pattern of `grind`'s has its level variables', `_uniq.7101` in that of `List.length_erase`. So it's looked at, for the kept step as for
the later one: none of the names is in what the step begins with or in what the environment answered it, all of an import's data in
there included, and none is a metavariable's already. More than that only their hashes show. So a step that asks for an order of two of
them isn't kept.

Much of what an import has isn't made yet when that's asked (spec 017 FR59, FR101): the entries that a module has of a table wait in its
file until somebody reads them. Then their rows are gone through there, and none is made. The numbers are those that the objects would have
(`a_file_says_the_same`), however many arrays of one file are asked, one after another.

**None of them is in what's put in place**, so it doesn't matter which they were (`its_names_dont_matter`), and nobody can meet one there
later. Only caches have some, those of `simp` and `Sym.canon`, `Meta`'s and `Core`'s. An entry with one in its key is left out
(`without`): it's only found by that key, and the names in it are nobody's any more. If one is in what another entry gives, or anywhere
in the states, or whoever looks can't be sure, the start isn't taken over (`Kept.Of`). That's looked for when it's first about to be;
what's kept never changes, so it's the same as at the step's end.

| here | in the code | as read |
|---|---|---|
| one `p` for both: what is compared | `ports/slean-lean/src/grind/kept_start.rs` `Start::of` | `4bccb0fd` |
| the same, by content | `ports/slean-lean/src/grind/kept_start.rs` `Start::differs` | `9a18686a` |
| the same: whose imports it has, by where they lie | `ports/slean-lean/src/grind/kept_start.rs` `imports_at` | `78238fcb` |
| the same: a start of others is let go of | `ports/slean-lean/src/grind/kept_start.rs` `Last::of` | `ebad93a4` |
| the same: what of the environment isn't asked for by a question | `ports/slean-lean/src/grind/kept_start.rs` `of_the_environment` | `3ffa344a` |
| `Kept`, `Kept.Of`: what of a step is kept, and which one is | `ports/slean-lean/src/grind/kept_start.rs` `make` | `0f7eb90d` |
| that it left nothing beside | `ports/slean-lean/src/grind/kept_start.rs` `left_beside` | `e289eb68` |
| `answers`, `within`, and that the names are new ones: whether it stands for the step | `ports/slean-lean/src/grind/kept_start.rs` `Kept::differs` | `ea11cd96` |
| that the names are new ones: no metavariable has one | `ports/slean-lean/src/grind/kept_start.rs` `are_new` | `5e7c7c6e` |
| the same: which numbers they have | `ports/slean-lean/src/grind/kept_start.rs` `Kept::numbers_from` | `8b6f34b2` |
| the same: that none is in what was there before | `engines/slean-rt/src/containers/walked.rs` `Looked::were_there` | `b4e8170c` |
| the same: which name has a number of the step's kind | `engines/slean-rt/src/containers/walked.rs` `Looked::number` | `ed177b9b` |
| the same: an array that waits is asked of its file, a map of what it's made of | `engines/slean-rt/src/containers/walked.rs` `waits_for_entries` | `4f7a3608` |
| `InFiles.Rows.walk`: what's below a row, by the rows | `engines/slean-pack/src/below.rs` `Below::numbers` | `2c8ba308` |
| `InFiles.Rows.refs`: what a row refers to, noted as it's read | `engines/slean-pack/src/below.rs` `ToDo::at` | `72a6d449` |
| `InFiles.Closed`: what was gone through of each file, for all arrays of one question | `ports/slean-lean/src/env/pack_read.rs` `numbers_in_files` | `c5124247` |
| the same: which of the environment's answers can have one | `ports/slean-lean/src/env/asked.rs` `Asked::with_names` | `b39f7609` |
| `Kept.Of`: that none of its names is in its state | `ports/slean-lean/src/grind/kept_start.rs` `Kept::without_names` | `130f77b3` |
| the same: that whoever looks is sure, else nothing is taken over | `ports/slean-lean/src/grind/kept_start.rs` `Kept::stands_for` | `8295f183` |
| `without`, `Free`: of a persistent map | `ports/slean-lean/src/grind/kept_start.rs` `without` | `8a6b44c0` |
| `without`, `Free`: of a `Std.HashMap` | `ports/slean-lean/src/grind/kept_start.rs` `without_in` | `adf6674d` |
| `Made.names`: whether an object has a name of the step's | `engines/slean-rt/src/containers/walked.rs` `Looked::finds` | `d168c07e` |
| that it's put in the step's place, with its counts | `ports/slean-lean/src/grind/kept_start.rs` `Kept::take_over` | `4a12a4e7` |
| the same: when an instance was found, by the environment's count | `ports/slean-lean/src/grind/kept_start.rs` `found_now` | `1b495e08` |
| `Left.asked`: each question once, in order, of the environment that it began with | `ports/slean-lean/src/env/asked.rs` `note` | `92f81046` |
| the same: which environments answer alike | `ports/slean-lean/src/env/asked.rs` `same_answers` | `0b24713d` |
| `answers` | `ports/slean-lean/src/env/asked.rs` `Asked::differs_in` | `54fe88a0` |
| `answers`: of a constant | `ports/slean-lean/src/env/environment.rs` `constant_here` | `1c897fef` |
| `Left.ordered`: a walk over a map | `engines/slean-rt/src/containers/walked.rs` `Walk::look` | `cce893ab` |
| `Left.ordered`: two that are compared | `engines/slean-rt/src/containers/walked.rs` `compared` | `cbb7fc5c` |
| that a step does nothing else | `engines/slean-base/src/step.rs` `make` | `421e02d7` |

## What's taken for granted

- **Whoever does something else says so where he does it** (`slean_base::step::spoils`), and the step isn't kept: a user's code, a task,
  another thread, a walk over the constants, a question for the kernel, a panic's message, a cell that others have, too, anything outside
  of Lean. A program's code can come in by three doors alone, the application of a function (`Closure`), the interpreter and a thunk.
  `tests/lean/grind/starts_that_arent_kept.lean` has one of each kind that a program can bring about, beside official Lean, and
  slean-cli's `grind_starts` sees that each of them did.
- **Every question about the environment is asked through `asked.rs`:** a constant of the file, an extension's state, how far a constant may
  be unfolded, what is realized for one, an instance that was found before. `tests/lean/grind/starts_one_after_another.lean` changes each
  of these between two goals with the same hypotheses.
- What's worked out once and for all beside a step (`step::beside`: the information about a function) is the same for whoever asks first.
  A step that asks another environment than its own any question isn't kept.
- `Meta`'s caches and `Core`'s are empty where a step that's kept begins, so nothing that others left there answers it. What slean's
  engine keeps for itself of the file's own constants, of attributes and of reductions answers no step that hasn't asked for it itself
  (`SessionEnv::is_known_now`); what it goes on with is what the imports say, which is the same for the whole file.
- A constant's type and value have no variable of a proof in progress, and what's realized for a constant is a constant. So a step's names
  aren't looked for there, or in the environment's tables, whose names are those of constants and modules.
- Nothing that a step makes becomes one of the things that are never freed while it runs, so none of its own names is in one, and what it
  left isn't looked at there. Three can make one so: a program's code (`Runtime.markPersistent`), a thunk that nobody had asked and a cell,
  each of which says so.
- An object that's kept has its address for itself, and one that somebody else has isn't changed in place.
- A program that lists one of these caches by its own code finds fewer entries. So does one that has set the generator back since and made
  a variable that has the name of one of the step's: official Lean's cache answers for the older one there (`DIFFERENCES.md`).
-/

namespace KeptStart

variable {Q A X : Type}

/-- A part of what a step leaves: anything at all, with names among it. -/
inductive Made (X N : Type) where
  | of (x : X)
  | name (n : N)
  | node (x : X) (l r : Made X N)

/-- The same with other names. -/
def Made.map {N M : Type} (f : N → M) : Made X N → Made X M
  | .of x => .of x
  | .name n => .name (f n)
  | .node x l r => .node x (l.map f) (r.map f)

/-- The names in it. -/
def Made.names {N : Type} : Made X N → List N
  | .of _ => []
  | .name n => [n]
  | .node _ l r => l.names ++ r.names

/-- A cache's entries: what each is asked for by, and what it gives. -/
abbrev Cache (X N : Type) := List (Made X N × Made X N)

def Cache.numbered {N M : Type} (f : N → M) (c : Cache X N) : Cache X M := c.map fun e => (e.1.map f, e.2.map f)

/-- What a step does that has made `k` names so far. It knows a name by which of them it is, and by nothing else. -/
inductive Prog (Q A X : Type) : Nat → Type where
  | done {k : Nat} (state : Made X (Fin k)) (cache : Cache X (Fin k)) : Prog Q A X k
  | ask {k : Nat} (q : Q) (next : A → Prog Q A X k) : Prog Q A X k
  | name {k : Nat} (next : Prog Q A X (k + 1)) : Prog Q A X k
  /-- Whether the hash of its name `a` is before that of `b`. -/
  | before {k : Nat} (a b : Fin k) (next : Bool → Prog Q A X k) : Prog Q A X k
  | beat {k : Nat} (n : Nat) (next : Prog Q A X k) : Prog Q A X k

/-- What a run leaves. -/
structure Left (Q A X : Type) where
  /-- How many names it made. -/
  names : Nat
  state : Made X (Fin names)
  cache : Cache X (Fin names)
  beats : Nat
  /-- How many heartbeats there were at each charge, when the limit is looked at. -/
  charged : List Nat
  /-- What was asked, with the answers, in order. -/
  asked : List (Q × A)
  /-- Of which names the order of their hashes was asked for. -/
  ordered : List (Nat × Nat)

/-- The same with one more question in front, one more order that was asked for, one more charge. -/
def Left.asks (l : Left Q A X) (e : Q × A) : Left Q A X := { l with asked := e :: l.asked }
def Left.orders (l : Left Q A X) (e : Nat × Nat) : Left Q A X := { l with ordered := e :: l.ordered }
def Left.charges (l : Left Q A X) (n : Nat) : Left Q A X := { l with charged := n :: l.charged }

/-- A run where the environment answers by `env`, `num` is the number that each of its names gets, and `lt` says of two numbers
which name's hash is before the other's. -/
def Prog.run (env : Q → A) (lt : Nat → Nat → Bool) (num : Nat → Nat) : {k : Nat} → Prog Q A X k → Nat → Left Q A X
  | k, .done state cache, b => ⟨k, state, cache, b, [], [], []⟩
  | _, .ask q next, b => ((next (env q)).run env lt num b).asks (q, env q)
  | _, .name next, b => next.run env lt num b
  | _, .before x y next, b => ((next (lt (num x) (num y))).run env lt num b).orders (x.val, y.val)
  | _, .beat n next, b => (next.run env lt num (b + n)).charges (b + n)

/-- **Both runs leave the same**, where the environment gives the same answers to what the first one asked, and the names whose order
it asked for stand in the same order. -/
theorem run_the_same (env now : Q → A) (lt : Nat → Nat → Bool) (num num' : Nat → Nat) {k : Nat} (p : Prog Q A X k) (b : Nat)
    (answers : ∀ e ∈ (p.run env lt num b).asked, now e.1 = e.2)
    (orders : ∀ e ∈ (p.run env lt num b).ordered, lt (num' e.1) (num' e.2) = lt (num e.1) (num e.2)) :
    p.run now lt num' b = p.run env lt num b := by
  induction p generalizing b with
  | done state cache => rfl
  | ask q next ih =>
    have here : now q = env q := answers (q, env q) (List.mem_cons_self ..)
    simp only [Prog.run, here]
    rw [ih (env q) b (fun e he => answers e (List.mem_cons_of_mem _ he)) orders]
  | name next ih => exact ih b answers orders
  | before x y next ih =>
    have here : lt (num' x) (num' y) = lt (num x) (num y) := orders (x.val, y.val) (List.mem_cons_self ..)
    simp only [Prog.run, here]
    rw [ih _ b answers fun e he => orders e (List.mem_cons_of_mem _ he)]
  | beat n next ih =>
    simp only [Prog.run]
    rw [ih (b + n) answers orders]

/-! ## None of its names is in what's put in place -/

/-- An entry whose key has no name of the step's gives none either. -/
def Free {N : Type} (c : Cache X N) : Prop := ∀ e ∈ c, e.1.names = [] → e.2.names = []

/-- The entries that are put in place. -/
def without {N : Type} (c : Cache X N) : Cache X N := c.filter (·.1.names.isEmpty)

theorem map_of_none {N M : Type} (f g : N → M) (m : Made X N) (none : m.names = []) : m.map f = m.map g := by
  induction m with
  | of => rfl
  | name => simp [Made.names] at none
  | node x l r h h' =>
    simp only [Made.names, List.append_eq_nil_iff] at none
    simp [Made.map, h none.1, h' none.2]

/-- **Theorem 1.** It doesn't matter which numbers the step's names had: what's put in place is the same with any others. -/
theorem its_names_dont_matter {N M : Type} (f g : N → M) (state : Made X N) (cache : Cache X N) (none : state.names = [])
    (free : Free cache) : state.map f = state.map g ∧ (without cache).numbered f = (without cache).numbered g := by
  refine ⟨map_of_none f g state none, List.map_congr_left fun e he => ?_⟩
  obtain ⟨here, key⟩ := List.mem_filter.mp he
  have key : e.1.names = [] := List.isEmpty_iff.mp key
  rw [map_of_none f g e.1 key, map_of_none f g e.2 (free e here key)]

/-- What's kept of a step whose first name had the number `first`. -/
structure Kept (Q A X : Type) where
  first : Nat
  left : Left Q A X

/-- What's put in the step's place. -/
def Kept.state (k : Kept Q A X) : Made X Nat := k.left.state.map fun n => k.first + n.val
def Kept.cache (k : Kept Q A X) : Cache X Nat := (without k.left.cache).numbered fun n => k.first + n.val

/-- `Kept` is what a run of `p` left, in some environment. No order of its names was asked for, or it wasn't kept, and none is in its
state, or in what an entry gives whose key has none, or it isn't taken over. -/
structure Kept.Of (k : Kept Q A X) (p : Prog Q A X 0) (lt : Nat → Nat → Bool) : Prop where
  made : ∃ env, k.left = p.run env lt (k.first + ·) 0
  no_order : k.left.ordered = []
  none : k.left.state.names = []
  free : Free k.left.cache

/-- **Theorem 2.** What's taken over is what the step `p` leaves now, whose first name would get the number `next`: as many names, as
many heartbeats, its state, and its caches' entries but for those whose key has one of its names. -/
theorem taken_over_is_the_steps {k : Kept Q A X} {p : Prog Q A X 0} {lt : Nat → Nat → Bool} (of : k.Of p lt) (now : Q → A)
    (answers : ∀ e ∈ k.left.asked, now e.1 = e.2) (next : Nat) :
    let its := p.run now lt (next + ·) 0
    its.names = k.left.names ∧ its.beats = k.left.beats ∧ its.state.map (fun n => next + n.val) = k.state ∧
      (without its.cache).numbered (fun n => next + n.val) = k.cache := by
  obtain ⟨env, is⟩ := of.made
  have same : p.run now lt (next + ·) 0 = k.left := by
    rw [is]
    exact run_the_same env now lt _ _ p 0 (is ▸ answers) (by simp [← is, of.no_order])
  intro its
  have same : its = k.left := same
  rw [same]
  have dont := its_names_dont_matter (fun n => next + n.val) (fun n => k.first + n.val) k.left.state k.left.cache of.none of.free
  exact ⟨rfl, rfl, dont.1, dont.2⟩

theorem charged_at_most (env : Q → A) (lt : Nat → Nat → Bool) (num : Nat → Nat) {k : Nat} (p : Prog Q A X k) (b : Nat) :
    b ≤ (p.run env lt num b).beats ∧ ∀ c ∈ (p.run env lt num b).charged, c ≤ (p.run env lt num b).beats := by
  induction p generalizing b with
  | done => simp [Prog.run]
  | ask q next ih => exact ih _ b
  | name next ih => exact ih b
  | before x y next ih => exact ih _ b
  | beat n next ih =>
    obtain ⟨h, h'⟩ := ih (b + n)
    refine ⟨by simp only [Prog.run, Left.charges]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · exact h' c hc

/-- **Theorem 3.** The step wouldn't have come to the limit: `used` heartbeats before it and all of its own are within `most`, so they
are at each of its charges. -/
theorem no_limit_is_passed {k : Kept Q A X} {p : Prog Q A X 0} {lt : Nat → Nat → Bool} (of : k.Of p lt) (used most : Nat)
    (within : used + k.left.beats ≤ most) : ∀ c ∈ k.left.charged, used + c ≤ most := by
  obtain ⟨env, is⟩ := of.made
  intro c hc
  rw [is] at hc within
  have := (charged_at_most env lt (k.first + ·) p 0).2 c hc
  omega

/-! ## What comes after the step -/

/-- What a cache has under the key `x`: the first entry whose key is equal. -/
def lookup [DecidableEq (Made X Nat)] (cache : Cache X Nat) (x : Made X Nat) : Option (Made X Nat) :=
  (cache.find? (·.1 = x)).map (·.2)

theorem names_of_map {N M : Type} (f : N → M) (m : Made X N) : (m.map f).names = m.names.map f := by
  induction m with
  | of | name => rfl
  | node x l r h h' => simp [Made.map, Made.names, h, h']

/-- **Theorem 4.** The step's own cache, whose names have the numbers `num`, and the same without the entries that have one of them in
their key give the same to whoever asks with a key that has none of them. (It may well have a name that the kept step had.) -/
theorem a_cache_without_them_answers_the_same [DecidableEq (Made X Nat)] {N : Type} (num : N → Nat) (cache : Cache X N) (x : Made X Nat)
    (asked : ∀ n ∈ x.names, ∀ i, n ≠ num i) :
    lookup ((without cache).numbered num) x = lookup (cache.numbered num) x := by
  induction cache with
  | nil => rfl
  | cons e cache ih =>
    by_cases none : e.1.names = []
    · -- no name of the step's in this entry's key: it's there both times
      have : without (e :: cache) = e :: without cache := by simp [without, none]
      rw [this]
      by_cases is : e.1.map num = x
      · simp [lookup, Cache.numbered, is]
      · simpa [lookup, Cache.numbered, is] using ih
    · -- one with a name of the step's: nobody asks for it
      have : without (e :: cache) = without cache := by simp [without, none]
      rw [this]
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ none
      have not_x : e.1.map num ≠ x := fun is =>
        asked (num i) (is ▸ names_of_map num e.1 ▸ List.mem_map_of_mem hi) i rfl
      simpa [lookup, Cache.numbered, not_x] using ih

/-- **Theorem 5.** What comes after does the same, whatever it is (`rest`). It has the state and what the caches give, and it asks them
with keys that have none of the step's names: none is in the state, and the generator is past them. -/
theorem the_rest_is_the_same [DecidableEq (Made X Nat)] {k : Kept Q A X} {p : Prog Q A X 0} {lt : Nat → Nat → Bool} (of : k.Of p lt)
    (now : Q → A) (answers : ∀ e ∈ k.left.asked, now e.1 = e.2) (next : Nat) {R : Type}
    (rest : Made X Nat → ({x : Made X Nat // ∀ n ∈ x.names, n < next ∨ next + k.left.names ≤ n} → Option (Made X Nat)) → R) :
    let its := p.run now lt (next + ·) 0
    rest k.state (fun x => lookup k.cache x.1) =
      rest (its.state.map fun n => next + n.val) fun x => lookup (its.cache.numbered fun n => next + n.val) x.1 := by
  intro its
  obtain ⟨names, _, state, cache⟩ := taken_over_is_the_steps of now answers next
  rw [← state, ← cache]
  congr
  funext x
  refine a_cache_without_them_answers_the_same _ its.cache x.1 fun n hn i is => ?_
  have := x.2 n hn
  have i_lt : i.val < k.left.names := Nat.lt_of_lt_of_eq i.isLt names
  omega

/-! ## The numbers of the names that an import has, where they wait in its files -/

namespace InFiles

/-- What a walk sees of an object: its number, where it's a name that begins as the step's do (`Looked::number`), and its parts. -/
inductive Tree where
  | node (number : Option Nat) (parts : List Tree)

/-- The numbers in it. Nobody looks below a name that has one: what's before its number is what the step's names begin with. -/
def Tree.numbers : Tree → List Nat
  | .node (some n) _ => [n]
  | .node none parts => parts.attach.flatMap fun ⟨t, _⟩ => t.numbers

/-- A file: which number each of its rows has, where it's such a name, and what it refers to. That's earlier rows alone, as the readers see to
(`RowsAsked.lean`, whose order this is: of all tables together). -/
structure Rows where
  number : Nat → Option Nat
  refs : Nat → List Nat
  earlier : ∀ {r p}, p ∈ refs r → p < r

/-- What's made of a row: its parts are what's made of the rows that it refers to. -/
def Rows.object (f : Rows) (r : Nat) : Tree :=
  .node (f.number r) ((f.refs r).attach.map fun ⟨p, h⟩ => have := f.earlier h; f.object p)
termination_by r

/-- The walk: the rows that are to be gone through, those that were (`seen`), and the numbers so far (`told`). It ends without an answer where more
than `left` rows were to be looked at. (Over objects, by their addresses, it's the same: `Looked::were_there`.) -/
def Rows.walk (f : Rows) (left : Nat) (todo seen told : List Nat) : Option (List Nat × List Nat) :=
  match todo with
  | [] => some (seen, told)
  | r :: todo =>
    if r ∈ seen then f.walk left todo seen told
    else match left with
      | 0 => none
      | left + 1 => match f.number r with
        | some n => f.walk left todo (r :: seen) (n :: told)
        | none => f.walk left ((f.refs r).reverse ++ todo) (r :: seen) told
termination_by (left, todo.length)

/-- What was gone through is all told, or stands among what's still to be. -/
def Closed (f : Rows) (seen todo told : List Nat) : Prop :=
  ∀ r ∈ seen, (∀ n, f.number r = some n → n ∈ told) ∧ (f.number r = none → ∀ p ∈ f.refs r, p ∈ seen ∨ p ∈ todo)

theorem numbers_of (f : Rows) (r n : Nat) :
    n ∈ (f.object r).numbers ↔ f.number r = some n ∨ f.number r = none ∧ ∃ p ∈ f.refs r, n ∈ (f.object p).numbers := by
  rw [Rows.object]
  cases f.number r with
  | some m => simp [Tree.numbers, eq_comm]
  | none =>
    simp only [Tree.numbers, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map, reduceCtorEq, false_or]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact ⟨p, hp, h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨_, ⟨p, hp, rfl⟩, h⟩

theorem walk_goes (f : Rows) (left : Nat) (todo seen told : List Nat) {seen' told' : List Nat}
    (ends : f.walk left todo seen told = some (seen', told')) (closed : Closed f seen todo told) :
    Closed f seen' [] told' ∧ (∀ r, r ∈ seen ∨ r ∈ todo → r ∈ seen') ∧ (∀ n ∈ told, n ∈ told') ∧
      ∀ n ∈ told', n ∈ told ∨ ∃ r ∈ todo, n ∈ (f.object r).numbers := by
  fun_induction Rows.walk f left todo seen told with
  | case1 left seen told =>
    obtain ⟨rfl, rfl⟩ : seen = seen' ∧ told = told' := by simpa using ends
    exact ⟨closed, by simp, fun _ h => h, fun _ h => .inl h⟩
  | case2 left seen told r todo known ih =>
    have here : Closed f seen todo told := fun s hs => ⟨(closed s hs).1, fun none p hp => by
      rcases (closed s hs).2 none p hp with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl known
        · exact .inr h⟩
    obtain ⟨c, all, before, only⟩ := ih ends here
    refine ⟨c, fun s hs => ?_, before, fun n hn => (only n hn).imp_right fun ⟨s, hs, h⟩ => ⟨s, List.mem_cons_of_mem _ hs, h⟩⟩
    rcases hs with h | h
    · exact all s (.inl h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact all _ (.inl known)
      · exact all s (.inr h)
  | case3 => cases ends
  | case4 seen told r todo new left m is ih =>
    have here : Closed f (r :: seen) todo (m :: told) := fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨fun n h => by simp [is] at h; simp [h], fun none => by simp [is] at none⟩
      · refine ⟨fun n h => List.mem_cons_of_mem _ ((closed s hs).1 n h), fun none p hp => ?_⟩
        rcases (closed s hs).2 none p hp with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (List.mem_cons_self ..)
          · exact .inr h
    obtain ⟨c, all, before, only⟩ := ih ends here
    refine ⟨c, fun s hs => ?_, fun n hn => before n (List.mem_cons_of_mem _ hn), fun n hn => ?_⟩
    · rcases hs with h | h
      · exact all s (.inl (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact all _ (.inl (List.mem_cons_self ..))
        · exact all s (.inr h)
    · rcases only n hn with h | ⟨s, hs, h⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨r, List.mem_cons_self .., (numbers_of f r n).2 (.inl is)⟩
        · exact .inl h
      · exact .inr ⟨s, List.mem_cons_of_mem _ hs, h⟩
  | case5 seen told r todo new left is ih =>
    have here : Closed f (r :: seen) ((f.refs r).reverse ++ todo) told := fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨fun n h => by simp [is] at h, fun _ p hp => .inr (by simp [hp])⟩
      · refine ⟨(closed s hs).1, fun none p hp => ?_⟩
        rcases (closed s hs).2 none p hp with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (List.mem_cons_self ..)
          · exact .inr (by simp [h])
    obtain ⟨c, all, before, only⟩ := ih (by simpa using ends) (by simpa using here)
    refine ⟨c, fun s hs => ?_, before, fun n hn => ?_⟩
    · rcases hs with h | h
      · exact all s (.inl (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact all _ (.inl (List.mem_cons_self ..))
        · exact all s (.inr (by simp [h]))
    · rcases only n hn with h | ⟨s, hs, h⟩
      · exact .inl h
      · rcases List.mem_append.1 (by simpa using hs : s ∈ (f.refs r).reverse ++ todo) with hs | hs
        · exact .inr ⟨r, List.mem_cons_self .., (numbers_of f r n).2 (.inr ⟨is, s, by simpa using hs, h⟩)⟩
        · exact .inr ⟨s, List.mem_cons_of_mem _ hs, h⟩

/-- Once nothing is left to be gone through, all numbers below what was are told. -/
theorem all_told (f : Rows) {seen told : List Nat} (closed : Closed f seen [] told) (r : Nat) (hr : r ∈ seen) :
    ∀ n ∈ (f.object r).numbers, n ∈ told := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro n hn
    rcases (numbers_of f r n).1 hn with is | ⟨none, p, hp, h⟩
    · exact (closed r hr).1 n is
    · rcases (closed r hr).2 none p hp with there | there
      · exact ih p (f.earlier hp) there n h
      · cases there

/-- **Theorem 6.** What the walk adds for a row are the numbers of the object that would be made of it, no more and no less, whichever rows of the
file were gone through before for another array; and so it stays for the next one. -/
theorem a_file_says_the_same (f : Rows) (left r : Nat) {seen told seen' told' : List Nat} (closed : Closed f seen [] told)
    (ends : f.walk left [r] seen told = some (seen', told')) :
    Closed f seen' [] told' ∧ ∀ n, n ∈ told' ↔ n ∈ told ∨ n ∈ (f.object r).numbers := by
  have here : Closed f seen [r] told := fun s hs => ⟨(closed s hs).1, fun none p hp => ((closed s hs).2 none p hp).imp_right fun h => by cases h⟩
  obtain ⟨c, all, before, only⟩ := walk_goes f left [r] seen told ends here
  refine ⟨c, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · rcases only n hn with h | ⟨s, hs, h⟩
    · exact .inl h
    · obtain rfl : s = r := by simpa using hs
      exact .inr h
  · exact hn.elim (before n) (all_told f c r (all r (.inr (List.mem_singleton_self r))) n)

/-- Nothing was gone through at first. -/
theorem at_first (f : Rows) : Closed f [] [] [] := fun _ h => by cases h

/-- **Control 6.** Rows that count as gone through though nobody told their numbers, as those of another question would: a number is missed. -/
theorem why_each_question_begins_anew :
    ∃ (f : Rows) (seen' told' : List Nat), f.walk 10 [1] [0] [] = some (seen', told') ∧ 7 ∈ (f.object 1).numbers ∧ 7 ∉ told' := by
  refine ⟨⟨fun r => if r = 0 then some 7 else none, fun r => if r = 1 then [0] else [], fun {r p} h => ?_⟩, [1, 0], [], ?_, ?_, by simp⟩
  · split at h
    · simp only [List.mem_singleton] at h; omega
    · cases h
  · simp [Rows.walk]
  · rw [numbers_of]; right
    refine ⟨by simp, 0, by simp, ?_⟩
    rw [numbers_of]; left; simp

end InFiles

/-! ## Controls: what the conditions are for -/

/-- **Control 1.** An answer that's another one now: the step would leave something else. -/
theorem why_answers_are_compared :
    ∃ (p : Prog Unit Bool Bool 0) (env now : Unit → Bool) (lt : Nat → Nat → Bool),
      p.run now lt id 0 ≠ p.run env lt id 0 :=
  ⟨.ask () fun a => .done (.of a) [], fun _ => true, fun _ => false, fun _ _ => false, by simp [Prog.run, Left.asks]⟩

/-- **Control 2.** A step that went by an order of its names: with other numbers it leaves something else. -/
theorem why_an_order_isnt_kept :
    ∃ (p : Prog Unit Unit Bool 0) (env : Unit → Unit) (lt : Nat → Nat → Bool) (first next : Nat),
      p.run env lt (next + ·) 0 ≠ p.run env lt (first + ·) 0 :=
  ⟨.name (.name (.before 0 1 fun x => .done (.of x) [])), id, fun a _ => a == 0, 0, 1, by simp [Prog.run, Left.orders]⟩

/-- **Control 3.** A name of the step's in its state: with other numbers it's another state. -/
theorem why_a_state_is_looked_through :
    ∃ (state : Made Unit (Fin 1)) (first next : Nat), state.map (fun n => first + n.val) ≠ state.map fun n => next + n.val :=
  ⟨.name 0, 0, 1, by simp [Made.map]⟩

/-- **Control 4.** An entry that gives a name of the step's to a key without one: with other numbers it gives something else. -/
theorem why_an_entry_is_looked_through :
    ∃ (cache : Cache Unit (Fin 1)) (first next : Nat),
      (without cache).numbered (fun n => first + n.val) ≠ (without cache).numbered fun n => next + n.val :=
  ⟨[(.of (), .name 0)], 0, 1, by simp [without, Cache.numbered, Made.map, Made.names]⟩

/-- **Control 5.** Somebody asks with a key that has a name of the step's, as where the generator was set back to a name that's there
already: the step's own cache can give something, and the one without it nothing. -/
theorem why_names_have_to_be_new [DecidableEq (Made Unit Nat)] :
    ∃ (cache : Cache Unit (Fin 1)) (num : Fin 1 → Nat) (x : Made Unit Nat),
      lookup ((without cache).numbered num) x ≠ lookup (cache.numbered num) x :=
  ⟨[(.name 0, .of ())], fun _ => 7, .name 7, by simp [without, Cache.numbered, Made.map, Made.names, lookup]⟩

/-- **All conditions can hold together:** a step that asks something, makes two names, compares none, charges twice and leaves a state
and two entries, of which one is by its own names; taken over in another environment that answers the same. -/
example : ∃ (p : Prog Bool Nat Unit 0) (k : Kept Bool Nat Unit) (lt : Nat → Nat → Bool) (now : Bool → Nat), k.Of p lt ∧
    now ≠ (fun _ => 1) ∧ (∀ e ∈ k.left.asked, now e.1 = e.2) ∧ 100 + k.left.beats ≤ 107 ∧ k.left.names = 2 ∧
    k.left.cache.length = 2 ∧ k.cache.length = 1 := by
  let c : Cache Unit (Fin 2) := [(.node () (.name 0) (.name 1), .name 1), (.of (), .of ())]
  have free : Free c := by
    intro e he key
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Made.names] at key
    · rfl
  refine ⟨.beat 3 (.ask true fun _ => .name (.name (.beat 4 (.done (.of ()) c)))),
    ⟨5, ⟨2, .of (), c, 7, [3, 7], [(true, 1)], []⟩⟩, fun _ _ => true, fun b => if b then 1 else 2,
    ⟨⟨fun _ => 1, rfl⟩, rfl, rfl, free⟩, fun h => ?_, by simp, by simp, rfl, rfl, rfl⟩
  exact absurd (congrFun h false) (by simp)

#print axioms its_names_dont_matter
#print axioms taken_over_is_the_steps
#print axioms no_limit_is_passed
#print axioms a_cache_without_them_answers_the_same
#print axioms the_rest_is_the_same
#print axioms why_answers_are_compared
#print axioms why_an_order_isnt_kept
#print axioms why_a_state_is_looked_through
#print axioms why_an_entry_is_looked_through
#print axioms why_names_have_to_be_new
#print axioms InFiles.a_file_says_the_same
#print axioms InFiles.why_each_question_begins_anew

end KeptStart
