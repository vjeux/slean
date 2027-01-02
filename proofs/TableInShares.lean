/-!
# A table in shares is one table (spec 010 FR117)

What all threads of a process come to (which modules are built, who builds one, which pack an object is of) lies in tables with 256 shares, each with a lock of its own. A key is
always in the same share. So who comes for one thing hardly ever waits for who comes for another.

What has to hold, for any keys, any way to spread them, and any threads:

* `one_table`: whatever the threads do, each thing at one key under the lock of that key's share, and in whatever order they come: afterwards the table gives for each key what
  one table gives in which the same was done in the same order. `found`: and each of them found there what he'd have found in that one.
* `extend_is_one_by_one`: many entries put in by shares, those of one share in their order, are there as if put in one after the other: of two with one key the later one stays.
* `each_is_once`: an entry is in one share, its key's: so a pass over the shares sees each once (`for_each`).
* `a_pass_finds_what_stays`: while others go on, such a pass finds all that was there as it began, if nobody takes that out.
* `one_of_them_sees`: who puts an entry there and then asks whether there's native code, and who says that there is and then goes through the table: one of them sees the
  other one's. (So no entries are left that such code would find empty: `defer`, `build_all`.)

Not here: that a lock keeps others out (std's `RwLock`), that equal keys have equal hashes (each key's `Hash` is derived), and that two things done to different keys at one moment
aren't seen as one: who asks for two keys may find the one from before a change and the other from after it. Nobody who asks for several needs that: what's put into those tables stays
there, or goes with the run that had it, and each entry is right by itself. (From `Turns` entries go, but nobody asks it for two keys. A file's region gives way to a later one of the same path; whoever asks for the regions of many files asks each
file besides whether it's still what was read, and MomentsOfAnImport.lean says of that why it may be done one after the other.) And `build_all` doesn't look at all if no entries wait: that's
`one_of_them_sees` once more, since `defer` raises their count before it puts them there and asks after both.

| here | in the code | as read |
|---|---|---|
| `at_` | `engines/slean-base/src/shares.rs` `Shares::at` | `a5340856` |
| `Shares.get` | `engines/slean-base/src/shares.rs` `Shares::look` | `81d022c8` |
| `Shares.does` | `engines/slean-base/src/shares.rs` `Shares::change` | `40ea8413` |
| `Shares.does`: takes it out | `engines/slean-base/src/shares.rs` `Shares::remove` | `ded4c0f7` |
| `puts` | `engines/slean-base/src/shares.rs` `Shares::insert` | `9922c128` |
| `extend_is_one_by_one` | `engines/slean-base/src/shares.rs` `Shares::extend` | `862935ad` |
| `Pass` | `engines/slean-base/src/shares.rs` `Shares::for_each` | `a64c46a1` |
| `Shares.does`: who gets the turn | `engines/slean-rt-core/src/turns.rs` `Turns::begin` | `0804e8fa` |
| `Shares.does`: it's over | `engines/slean-rt-core/src/turns.rs` `Turns::over` | `cd298d86` |
| `puts`: a module's parts, their packs before that | `ports/slean-lean/src/env/pack_read.rs` `keep_parts` | `f1b59bc5` |
| `Shares.get`: each by itself | `ports/slean-lean/src/env/pack_read.rs` `pack_numbers` | `d89ee37e` |
| the same: each by itself | `ports/slean-lean/src/env/pack_read.rs` `kept_all` | `e2a76eef` |
| the same: each by itself | `ports/slean-lean/src/env/pack_read.rs` `Job::is_built` | `214bb9fa` |
| the same: each by itself | `engines/slean-olean-abi/src/reader.rs` `pack_of` | `91d1658c` |
| `puts`: the pack of a region, before its reader has it | `engines/slean-olean-abi/src/reader.rs` `note_pack` | `79438fee` |
| `Shares.get`: the region of a file that was read before, by its path, and what's known of it, each by itself | `engines/slean-olean-abi/src/reader.rs` `shared_read` | `c163cd61` |
| `Shares.does`: a region that's read now, with those that the path had before | `engines/slean-olean-abi/src/reader.rs` `shared_note` | `77bb9caa` |
| `Shares.get`: each file of an import that's kept, one after the other | `engines/slean-olean-abi/src/reader.rs` `first_changed` | `36041547` |
| `Shares.does`, on Windows: each region of an import is counted as given in its own share; if one is gone, those before it are given back | `engines/slean-olean-abi/src/reader.rs` `are_read_again` | `3dbd29d0` |
| the same: one is given back, and goes from its file with the last who had it | `engines/slean-olean-abi/src/reader.rs` `let_go` | `6ab41c9b` |
| `Shares.get`: the number of a name; `puts`: a new one, by who gives the numbers | `ports/slean-lean/src/env/import_walk.rs` `number` | `1004fd36` |
| `Shares.get`: whether a cell is a registry's | `engines/slean-rt-core/src/init_watch.rs` `watch_write` | `1ea28fc7` |
| `puts`: a run's own tables, made as it first asks | `engines/slean-ir/src/own.rs` `of` | `ebe3f96b` |
| `Shares.does`: they go | `engines/slean-ir/src/own.rs` `take` | `51f8aa23` |
| `Shares.get`: an environment by its number | `engines/slean-ir/src/interp.rs` `stub_env` | `f38f1831` |
| `Shares.get`, `puts`: which modules a name means in a build's workspace | `ports/slean-lake/src/config/config_target.rs` `workspace_find_modules` | `451f7c9c` |
| `Shares.does`: a key is taken by who finds nobody at it, and given back | `ports/slean-lake/src/build/creating.rs` `Creating::find_or_create` | `baaef992` |
| the same: one more that a job's making asked for | `ports/slean-lake/src/build/creating.rs` `Creating::asks` | `94096fc8` |
| `Shares.get`: of one after the other, each at its moment, asked again as long as somebody waits | `ports/slean-lake/src/build/creating.rs` `Creating::needs` | `4127c6c1` |
| `Shares.get`, `puts`: what a module's own files say of the packs that may hold it | `engines/slean-pack/src/lake_traces.rs` `own_files` | `247ccd4f` |
| `Shares.get`, `Shares.does`: a pack's records, by its path and by its file; of two that come at once both go by the first one's | `engines/slean-pack/src/lake_traces.rs` `records_of` | `ee8b2e46` |
| `Shares.does`: they're read again, and each by itself | `engines/slean-pack/src/lake_traces.rs` `read_again` | `5e8e7470` |
| `Shares.get`: the record of an array whose entries wait | `ports/slean-lean/src/env/pack_read/by_place.rs` `deferred_at` | `b93249f8` |
| the same: a thread asks again for what it has found, which stays as it is | `engines/slean-base/src/shares.rs` `Known::get` | `b0b71059` |
| `one_of_them_sees`: puts, then asks | `ports/slean-lean/src/env/pack_read.rs` `defer` | `811911bf` |
| the same: puts | `ports/slean-lean/src/env/pack_read.rs` `record_all` | `20c28553` |
| the same: puts | `ports/slean-lean/src/env/pack_read.rs` `Deferred::record` | `a716fdb0` |
| `one_of_them_sees`, `a_pass_finds_what_stays`: goes through it | `ports/slean-lean/src/env/pack_read.rs` `waiting` | `fa791dcf` |
| the same: once some wait | `ports/slean-lean/src/env/pack_read.rs` `build_all` | `6f09583f` |
-/

namespace TableInShares

variable {K V : Type} [DecidableEq K]

/-- One table: what it has for each key. -/
abbrev Table (K V : Type) := K → Option V

/-- Something that's done at one key: what's there afterwards, by what's there. -/
structure Does (K V : Type) where
  key : K
  to : Option V → Option V

/-- It has `v` for `k` from now on. -/
def puts (k : K) (v : V) : Does K V := ⟨k, fun _ => some v⟩

def Table.does (t : Table K V) (d : Does K V) : Table K V := fun k => if k = d.key then d.to (t k) else t k

/-- The shares, each a table. -/
abbrev Shares (K V : Type) := Nat → Table K V

variable (at_ : K → Nat)

/-- Done in the share of its key, whose lock nobody else has meanwhile. -/
def Shares.does (s : Shares K V) (d : Does K V) : Shares K V := fun i => if i = at_ d.key then (s i).does d else s i

/-- What's found for `k`: that share is asked and no other. -/
def Shares.get (s : Shares K V) (k : K) : Option V := s (at_ k) k

theorem does_get (s : Shares K V) (d : Does K V) : (s.does at_ d).get at_ = Table.does (s.get at_) d := by
  funext k
  by_cases h : k = d.key
  · subst h; simp [Shares.get, Shares.does, Table.does]
  · by_cases hi : at_ k = at_ d.key <;> simp [Shares.get, Shares.does, Table.does, h, hi]

/-- **Whatever is done, in whatever order it comes, the table gives what one table gives.** -/
theorem one_table (ds : List (Does K V)) (s : Shares K V) : (ds.foldl (Shares.does at_) s).get at_ = ds.foldl Table.does (s.get at_) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => simp only [List.foldl_cons, ih, does_get]

/-- **And who does something finds what he'd find in that one,** after whatever was done before. -/
theorem found (ds : List (Does K V)) (s : Shares K V) (k : K) : (ds.foldl (Shares.does at_) s).get at_ k = (ds.foldl Table.does (s.get at_)) k := by
  rw [one_table]

/-! ## Many entries at once -/

/-- What's there for `k` after some were put in one after the other goes by those of its key alone. -/
theorem puts_by_key (es : List (K × V)) (t : Table K V) (k : K) :
    (es.map fun e => puts e.1 e.2).foldl Table.does t k = (((es.filter fun e => e.1 = k).map fun e => some e.2).getLast?.getD (t k)) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.foldl_cons, ih]
    by_cases h : e.1 = k
    · subst h
      cases hf : (es.filter fun e' => e'.1 = e.1) <;> simp [hf, Table.does, puts, List.getLast?_cons]
    · simp [h, Table.does, puts, Ne.symm h]

/-- **Put in by shares, those of one share in their order:** as if they were put in one after the other. -/
theorem extend_is_one_by_one (es by_shares : List (K × V)) (s : Shares K V)
    (h : ∀ i, (by_shares.filter fun e => at_ e.1 = i) = es.filter fun e => at_ e.1 = i) :
    ((by_shares.map fun e => puts e.1 e.2).foldl (Shares.does at_) s).get at_ = ((es.map fun e => puts e.1 e.2).foldl (Shares.does at_) s).get at_ := by
  rw [one_table, one_table]
  funext k
  have of_key : ∀ l : List (K × V), (l.filter fun e => e.1 = k) = (l.filter fun e => at_ e.1 = at_ k).filter fun e => e.1 = k := fun l => by
    rw [List.filter_filter]
    congr 1; funext e
    by_cases hk : e.1 = k <;> simp [hk]
  rw [puts_by_key, puts_by_key, of_key es, of_key by_shares, h]

/-! ## A pass over all shares -/

/-- Nothing is in another share than its key's. -/
def InItsOwn (s : Shares K V) : Prop := ∀ i k, s i k ≠ none → i = at_ k

theorem in_its_own (s : Shares K V) (d : Does K V) (h : InItsOwn at_ s) : InItsOwn at_ (s.does at_ d) := by
  intro i k hk
  by_cases hi : i = at_ d.key
  · by_cases e : k = d.key
    · rw [hi, e]
    · exact h i k (by simpa [Shares.does, Table.does, hi, e] using hk)
  · exact h i k (by simpa [Shares.does, hi] using hk)

/-- **An entry is in one share:** where any has something for `k`, it's what the table gives for it, and no other one has any. -/
theorem each_is_once (ds : List (Does K V)) (i : Nat) (k : K) (v : V) (h : (ds.foldl (Shares.does at_) fun _ _ => none) i k = some v) :
    i = at_ k ∧ (ds.foldl (Shares.does at_) fun _ _ => none).get at_ k = some v := by
  have own : ∀ (ds : List (Does K V)) (s : Shares K V), InItsOwn at_ s → InItsOwn at_ (ds.foldl (Shares.does at_) s) := fun ds => by
    induction ds with
    | nil => exact fun _ h => h
    | cons d ds ih => exact fun s h => ih _ (in_its_own at_ s d h)
  have hi := own ds (fun _ _ => none) (fun _ _ h => absurd rfl h) i k (by rw [h]; simp)
  exact ⟨hi, by rw [Shares.get, ← hi, h]⟩

/-- A pass while others go on: the next share that it looks into, and what it saw. -/
structure Pass (K V : Type) where
  s : Shares K V
  next : Nat
  seen : Table K V

/-- Somebody does something, or the pass looks into the next share. -/
inductive Step (K V : Type) where
  | does (d : Does K V)
  | looks

def Pass.step (p : Pass K V) : Step K V → Pass K V
  | .does d => { p with s := p.s.does at_ d }
  | .looks => { p with next := p.next + 1, seen := fun k => (p.s p.next k).or (p.seen k) }

/-- **A pass finds all that was there as it began, if nobody takes it out,** once it has looked into the share where that is. -/
theorem a_pass_finds_what_stays (steps : List (Step K V)) (p : Pass K V) (k : K) (there : p.s.get at_ k ≠ none ∧ p.next ≤ at_ k ∨ p.seen k ≠ none)
    (stays : ∀ d, .does d ∈ steps → d.key = k → ∀ o, o ≠ none → d.to o ≠ none) (all : at_ k < (steps.foldl (Pass.step at_) p).next) :
    (steps.foldl (Pass.step at_) p).seen k ≠ none := by
  induction steps generalizing p with
  | nil =>
    rcases there with ⟨_, h⟩ | h
    · exact absurd all (Nat.not_lt.2 h)
    · exact h
  | cons st steps ih =>
    refine ih _ ?_ (fun d h => stays d (List.mem_cons_of_mem _ h)) all
    cases st with
    | does d =>
      rcases there with ⟨h, hn⟩ | h
      · refine .inl ⟨?_, hn⟩
        show (p.s.does at_ d).get at_ k ≠ none
        rw [does_get, Table.does]
        split
        · next e => exact stays d List.mem_cons_self e.symm _ h
        · exact h
      · exact .inr h
    | looks =>
      rcases there with ⟨h, hn⟩ | h
      · by_cases e : p.next = at_ k
        · refine .inr ?_
          show (p.s p.next k).or (p.seen k) ≠ none
          rw [Shares.get, ← e] at h
          simp [Option.or_eq_none_iff, h]
        · exact .inl ⟨h, by show p.next + 1 ≤ at_ k; omega⟩
      · refine .inr ?_
        show (p.s p.next k).or (p.seen k) ≠ none
        simp [Option.or_eq_none_iff, h]

/-- **Of two of whom each says something and then looks for the other one's, one sees it,** in whatever order these four come: who puts entries there (`put`) and then asks for
native code (`asks`), and who says that there is some (`says`) and then looks into the share where they are (`looks`). -/
theorem one_of_them_sees (put asks says looks : Nat) (h₁ : put < asks) (h₂ : says < looks) : says < asks ∨ put < looks := by omega

/-! ## A control: put in by shares, but those of one share in any order -/

example : ∃ (es by_shares : List (Nat × Nat)), by_shares.Perm es ∧
    ((by_shares.map fun e => puts e.1 e.2).foldl (Shares.does fun _ => 0) fun _ _ => none).get (fun _ => 0) 1 ≠
      ((es.map fun e => puts e.1 e.2).foldl (Shares.does fun _ => 0) fun _ _ => none).get (fun _ => 0) 1 :=
  ⟨[(1, 2), (1, 3)], [(1, 3), (1, 2)], .swap .., by decide⟩

#print axioms one_table
#print axioms found
#print axioms extend_is_one_by_one
#print axioms each_is_once
#print axioms a_pass_finds_what_stays
#print axioms one_of_them_sees

end TableInShares
