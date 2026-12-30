/-!
# A parser that's made once for all files of a build (`ports/slean-tables/src/parsers.rs`, spec 012 FR8)

For each `syntax` of its modules an import evaluates a constant, the parser's description, and makes a parser of it. A description is a tree: its leaves name an alias, a category, a symbol or
another parser's constant, and its nodes put parsers together. Lean's `compileParserDescr` goes through it once. It looks an alias up in a reference, asks whether there's a category of a name,
and calls functions that make a parser of parsers.

slean makes such a parser for the first file that needs it, and gives it to the others. What has to hold: **a file that's given a kept parser would have made the very same itself**
(`given_is_made`), whatever other files have kept before (`every_table`).

What it takes from the code:

* **The constant.** A parser is kept in one place for the constant, beside the code of its module that the files share which have the same of that module (spec 015 FR36), and nobody else comes
  there. All that computing the constant can run is that module's own code, and functions of others that this names (`others_named`). The first is the same for whoever has the same of the module.
  The second each file is asked for before it comes to the place: every one has to be Lean's own there, whose code is the process's whatever a file has. Then the constant has the same value
  (`ValueByModule.one_value_by_its_module`), as long as the process has the native code that it had then: that's compared. And it gives everyone the same: it reads no reference, no clock
  and nothing that an initializer sets (`Descr`, `slean_ir::fixed::is_everyones`, which `StatesHandedOn.lean` has as `Everyones`).
  A file that has another module's types alone, by an `import` that isn't `meta`, hasn't its private functions, and Lean ends its import with an error (`without_one_of_the_others`). Two forms of
  this had missed that on Dec 30, 2026: one went by the constant's code, the other one took it for granted of Lean's own functions (found by perf-jit).
* **The aliases.** Only one that's Lean's own object is ever used for a kept parser (`Own`), both in the file that makes it and in the one that's given it. So a program that puts something
  else under a name, or adds one, has its own parser made (`Controls.with_another_alias`).
* **The categories.** Whether there's one of a name is all that's asked (`Controls.without_the_category`: a file that has none of it gets Lean's error, not the parser). Which parsers it has is
  asked where something is parsed.
* **Another parser's constant** in a description: such a parser isn't kept at all (`names` is `none`), as that one's code would have to be compared, too.
* **Nothing else is asked, or done.** `compile` below is the whole of it: the function has no other argument. In the code nobody has spoiled the step in which it was made
  (`slean_base::step::spoiled`): no code of a program's ran, no reference was read, no task was made and nothing was printed, a panic's message neither, also not by the evaluation. What Lean's own aliases do as they're applied is slean's code.
  A thunk that they leave in a parser is one over plain data and such parsers: whoever asks first computes what each would.
* **It's marked before anybody else sees it**, and is never freed. Nobody writes into what's marked so. Of two files that make one at the same time, the first one's is kept, and each goes on
  with its own, which is the same.
* **Who has no place** makes it himself and keeps nothing: `compile` alone. That's a file for which one of these doesn't hold, and one that comes while another file finds out whether they do
  (`ParserOf::known`): nobody waits there.
* **Its strings lie in its module's file.** Whoever is given it has that module: he comes to the place by it. Once a program has freed any region, none is kept or given any more
  (`reading`), and a free waits for whoever is in the middle of looking.
* **Heartbeats.** A file that's given one counts what it took as it was made, as for whole states (`StatesHandedOn.lean`).

| here | in the code | as read |
|---|---|---|
| `imported`: which of the two a file does; that nothing else is done | `ports/slean-tables/src/parsers.rs` `once` | `346771b4` |
| `take` | `ports/slean-tables/src/parsers.rs` `Place::take` | `85a85ce5` |
| `keep` | `ports/slean-tables/src/parsers.rs` `Place::keep` | `a23681d8` |
| `Own` | `ports/slean-tables/src/parsers.rs` `Import::has` | `5617da04` |
| `names` | `ports/slean-tables/src/parsers.rs` `names_in` | `940d20e7` |
| `compile` | `ports/slean-lean/src/parser/safe/extension.rs` `compile_parser_descr` | `28b46868` |
| what a file has, and that `compile` makes both | `ports/slean-lean/src/parser/safe/extension.rs` `parser_of_constant` | `66e87c0f` |
| `there`: who comes to a constant's place; the numbers of a `Table` | `ports/slean-ir-capi/src/lib.rs` `place_of_its_parser` | `6aed1148` |
| the same: that what's found there is what was worked out, or nothing | `ports/slean-ir-capi/src/lib.rs` `ParserOf::known` | `25cbab02` |
| the same: what a file has of a module | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::codes_in` | `3726e16d` |
| the same: that this is one for all files which have the same | `ports/slean-ir-capi/src/lib.rs` `codes_of` | `314a48a3` |
| `ValueByModule.walk` | `engines/slean-ir/src/fixed.rs` `others_named` | `6e73b649` |
| `own`: what Lean registers itself, as it was before any file ran | `ports/slean-lean/src/env/parallel_import.rs` `keep_pristine` | `29efb1f8` |
| that nothing else is done | `engines/slean-base/src/step.rs` `spoiled` | `f2c62c45` |
-/

/-! ## A constant's value goes by what a file has of its module -/
namespace ValueByModule

variable {F B V : Type}

/-- What running code is: a body names functions, and what it gives goes by what these give. `none` is an error, or no end. -/
structure Machine (F B V : Type) where
  names : B → List F
  run : B → (F → Option V) → Option V
  only : ∀ b g h, (∀ f ∈ names b, g f = h f) → run b g = run b h

/-- The function `f` run in a file that has these bodies, `n` calls deep at the most. -/
def eval (m : Machine F B V) (gives : F → Option B) : Nat → F → Option V
  | 0, _ => none
  | n + 1, f => (gives f).bind fun b => m.run b (eval m gives n)

/-- **Theorem.** Two files that have the same bodies for all that a function comes to run it alike. -/
theorem the_same_bodies_the_same_value (m : Machine F B V) (gives gives' : F → Option B) (S : F → Prop)
    (closed : ∀ f, S f → ∀ b, gives f = some b → ∀ g ∈ m.names b, S g) (same : ∀ f, S f → gives f = gives' f) (n : Nat) :
    ∀ f, S f → eval m gives n f = eval m gives' n f := by
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    simp only [eval, ← same f hf]
    cases has : gives f with
    | none => rfl
    | some b => exact m.only b _ _ fun g hg => ih g (closed f hf b has g hg)

/-- `others_named`: `own` is the module's own code, `todo` still to look at, `met` was. What isn't the module's own goes to `others`. (It asks the module's code and nothing else: so every
file that has the same of the module gets the same answer, whichever asks first. In the code it gives up at a function of the module's own that isn't one with a body, and at a constant
that an initializer sets: then no parser is kept.) -/
def walk [DecidableEq F] (m : Machine F B V) (own : F → Option B) : Nat → List F → List F → List F → Option (List F × List F)
  | 0, _, _, _ => none
  | _ + 1, [], met, others => some (met, others)
  | n + 1, f :: todo, met, others =>
    if f ∈ met ∨ f ∈ others then walk m own n todo met others
    else match own f with
      | some b => walk m own n (m.names b ++ todo) (f :: met) others
      | none => walk m own n todo met (f :: others)

/-- What the walk has met is the module's own, and names nothing but what's met, others, or what's still to look at. -/
def Kept (m : Machine F B V) (own : F → Option B) (todo met others : List F) : Prop :=
  ∀ f ∈ met, ∃ b, own f = some b ∧ ∀ g ∈ m.names b, g ∈ met ∨ g ∈ others ∨ g ∈ todo

theorem walk_kept [DecidableEq F] (m : Machine F B V) (own : F → Option B) (n : Nat) (todo met others all rest : List F) (kept : Kept m own todo met others)
    (done : walk m own n todo met others = some (all, rest)) :
    Kept m own [] all rest ∧ (∀ f ∈ met, f ∈ all) ∧ (∀ f ∈ others, f ∈ rest) ∧ ∀ f ∈ todo, f ∈ all ∨ f ∈ rest := by
  induction n generalizing todo met others with
  | zero => cases done
  | succ n ih =>
    cases todo with
    | nil =>
      simp only [walk, Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      exact ⟨kept, fun _ h => h, fun _ h => h, by simp⟩
    | cons f todo =>
      simp only [walk] at done
      split at done
      · next seen =>
        have kept' : Kept m own todo met others := fun g hg => by
          obtain ⟨b, hb, names⟩ := kept g hg
          refine ⟨b, hb, fun h hh => ?_⟩
          rcases names h hh with k | k | k
          · exact .inl k
          · exact .inr (.inl k)
          · rcases List.mem_cons.mp k with rfl | k
            · exact seen.elim .inl fun l => .inr (.inl l)
            · exact .inr (.inr k)
        obtain ⟨a, b, c, d⟩ := ih todo met others kept' done
        refine ⟨a, b, c, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact seen.elim (fun h => .inl (b _ h)) fun h => .inr (c _ h)
        · exact d g hg
      · split at done
        · next b has =>
          have kept' : Kept m own (m.names b ++ todo) (f :: met) others := by
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact ⟨b, has, fun h hh => .inr (.inr (List.mem_append_left _ hh))⟩
            · obtain ⟨b', hb, names⟩ := kept g hg
              refine ⟨b', hb, fun h hh => ?_⟩
              rcases names h hh with k | k | k
              · exact .inl (List.mem_cons_of_mem _ k)
              · exact .inr (.inl k)
              · rcases List.mem_cons.mp k with rfl | k
                · exact .inl List.mem_cons_self
                · exact .inr (.inr (List.mem_append_right _ k))
          obtain ⟨a, b', c, d⟩ := ih _ _ _ kept' done
          refine ⟨a, fun g hg => b' g (List.mem_cons_of_mem _ hg), c, fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl (b' _ List.mem_cons_self)
          · exact d g (List.mem_append_right _ hg)
        · have kept' : Kept m own todo met (f :: others) := fun g hg => by
            obtain ⟨b, hb, names⟩ := kept g hg
            refine ⟨b, hb, fun h hh => ?_⟩
            rcases names h hh with k | k | k
            · exact .inl k
            · exact .inr (.inl (List.mem_cons_of_mem _ k))
            · rcases List.mem_cons.mp k with rfl | k
              · exact .inr (.inl List.mem_cons_self)
              · exact .inr (.inr k)
          obtain ⟨a, b, c, d⟩ := ih _ _ _ kept' done
          refine ⟨a, b, fun g hg => c g (List.mem_cons_of_mem _ hg), fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr (c _ List.mem_cons_self)
          · exact d g hg

/-- **Theorem.** Two files that have the same of a constant's module, and each function that this module's code names of others as Lean's own, give the constant the same value.
`has`, `has'`: both have the module's own code for the module's own names. `lib`: the names in Lean's own code, which are the library's whatever a file has (`same`), and lead to nothing else
(`closed`). `there`: what both have for one of the others is Lean's: one function, whose code is Lean's own. -/
theorem one_value_by_its_module [DecidableEq F] (m : Machine F B V) (own gives gives' : F → Option B) (n : Nat) (c : F) (met others : List F)
    (done : walk m own n [c] [] [] = some (met, others)) (has : ∀ f b, own f = some b → gives f = some b) (has' : ∀ f b, own f = some b → gives' f = some b)
    (lib : F → Prop) (closed : ∀ f, lib f → ∀ b, gives f = some b → ∀ g ∈ m.names b, lib g) (same : ∀ f, lib f → gives f = gives' f)
    (there : ∀ f ∈ others, gives f = gives' f ∧ ∀ b, gives f = some b → ∀ g ∈ m.names b, lib g) (k : Nat) : eval m gives k c = eval m gives' k c := by
  obtain ⟨kept, _, _, starts⟩ := walk_kept m own n [c] [] [] met others (fun f h => nomatch h) done
  refine the_same_bodies_the_same_value m gives gives' (fun f => f ∈ met ∨ f ∈ others ∨ lib f) ?_ ?_ k c ((starts c List.mem_cons_self).elim .inl fun h => .inr (.inl h))
  · rintro f (hf | hf | hf) b hb g hg
    · obtain ⟨b', own_, names⟩ := kept f hf
      obtain rfl := Option.some.inj ((has f b' own_).symm.trans hb)
      rcases names g hg with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · cases h
    · exact .inr (.inr ((there f hf).2 b hb g hg))
    · exact .inr (.inr (closed f hf b hb g hg))
  · rintro f (hf | hf | hf)
    · obtain ⟨b, own_, _⟩ := kept f hf
      rw [has f b own_, has' f b own_]
    · exact (there f hf).1
    · exact same f hf

/-- Control: a file that has the same of the module, but not one of the others, ends with an error where another file has a value. (`true` is the constant, which calls `false`.) -/
theorem without_one_of_the_others : ∃ (m : Machine Bool Bool Nat) (own gives gives' : Bool → Option Bool), walk m own 4 [true] [] [] = some ([true], [false]) ∧
    (∀ f b, own f = some b → gives f = some b ∧ gives' f = some b) ∧ eval m gives 2 true = some 1 ∧ eval m gives' 2 true = none :=
  ⟨⟨fun b => if b then [false] else [], fun b g => if b then g false else some 1, fun b g h e => by cases b <;> simp_all⟩, fun f => if f then some true else none, some,
    fun f => if f then some true else none, by decide, by decide, rfl, rfl⟩

#print axioms one_value_by_its_module
end ValueByModule

/-! ## The parsers -/
namespace ParsersOnce

variable {N P : Type}

/-- A description, but for what the leaves and nodes say besides: `n` numbers which node or symbol it is. -/
inductive Descr (N : Type) where
  | leaf (n : Nat)
  | alias (a : N)
  | unary (a : N) (d : Descr N)
  | binary (a : N) (d e : Descr N)
  | node (n : Nat) (d : Descr N)
  | sepBy (n : Nat) (d e : Descr N)
  | cat (c : N)
  | parser (c : N)

/-- What Lean's reference has under a name. -/
inductive Alias (P : Type) where
  | const (p : P)
  | unary (f : P → P)
  | binary (f : P → P → P)

/-- What's in a file as its import comes to a parser: the aliases, whether there's a category of a name, and what its other parsers' constants give. -/
structure File (N P : Type) where
  aliases : N → Option (Alias P)
  category : N → Bool
  parsers : N → Option P

/-- The functions of Lean's that make parsers, the same for every file. -/
structure Lean (P : Type) where
  leaf : Nat → P
  node : Nat → P → P
  sepBy : Nat → P → P → P
  cat : N → P

variable (lean : Lean (N := N) P)

/-- `compileParserDescr`: `none` is an error, which Lean's import ends with. -/
def compile (f : File N P) : Descr N → Option P
  | .leaf n => some (lean.leaf n)
  | .alias a => match f.aliases a with
    | some (.const p) => some p
    | _ => none
  | .unary a d => match f.aliases a, compile f d with
    | some (.unary g), some p => some (g p)
    | _, _ => none
  | .binary a d e => match f.aliases a, compile f d, compile f e with
    | some (.binary g), some p, some q => some (g p q)
    | _, _, _ => none
  | .node n d => (compile f d).map (lean.node n)
  | .sepBy n d e => match compile f d, compile f e with
    | some p, some q => some (lean.sepBy n p q)
    | _, _ => none
  | .cat c => if f.category c then some (lean.cat c) else none
  | .parser c => f.parsers c

/-- The aliases and the categories that a description names; none where it names another parser's constant. -/
def names : Descr N → Option (List N × List N)
  | .leaf _ => some ([], [])
  | .alias a => some ([a], [])
  | .unary a d => (names d).map fun (as, cs) => (a :: as, cs)
  | .binary a d e => match names d, names e with
    | some (as, cs), some (bs, ds) => some (a :: as ++ bs, cs ++ ds)
    | _, _ => none
  | .node _ d => names d
  | .sepBy _ d e => match names d, names e with
    | some (as, cs), some (bs, ds) => some (as ++ bs, cs ++ ds)
    | _, _ => none
  | .cat c => some ([], [c])
  | .parser _ => none

/-- **Theorem.** Two files that have the same under the aliases that a description names, and the same answer for each category, make the same of it. -/
theorem the_same_names_the_same_parser (f g : File N P) (d : Descr N) (as cs : List N) (named : names d = some (as, cs)) (al : ∀ a ∈ as, f.aliases a = g.aliases a)
    (ca : ∀ c ∈ cs, f.category c = g.category c) : compile lean f d = compile lean g d := by
  induction d generalizing as cs with
  | leaf n => rfl
  | «alias» a =>
    simp only [names, Option.some.injEq, Prod.mk.injEq] at named
    obtain ⟨rfl, rfl⟩ := named
    simp only [compile, al a (by simp)]
  | unary a d ih =>
    simp only [names, Option.map_eq_some_iff] at named
    obtain ⟨⟨bs, ds⟩, named, eq⟩ := named
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [compile, al a (by simp), ih bs ds named (fun b hb => al b (by simp [hb])) ca]
  | binary a d e ihd ihe =>
    simp only [names] at named
    split at named
    · next bs ds es fs hd he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at named
      obtain ⟨rfl, rfl⟩ := named
      simp only [compile, al a (by simp), ihd bs ds hd (fun b hb => al b (by simp [hb])) (fun c hc => ca c (by simp [hc])),
        ihe es fs he (fun b hb => al b (by simp [hb])) (fun c hc => ca c (by simp [hc]))]
    · cases named
  | node n d ih =>
    simp only [compile, ih as cs named al ca]
  | sepBy n d e ihd ihe =>
    simp only [names] at named
    split at named
    · next bs ds es fs hd he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at named
      obtain ⟨rfl, rfl⟩ := named
      simp only [compile, ihd bs ds hd (fun b hb => al b (by simp [hb])) (fun c hc => ca c (by simp [hc])),
        ihe es fs he (fun b hb => al b (by simp [hb])) (fun c hc => ca c (by simp [hc]))]
    · cases named
  | cat c =>
    simp only [names, Option.some.injEq, Prod.mk.injEq] at named
    obtain ⟨rfl, rfl⟩ := named
    simp only [compile, ca c (by simp)]
  | parser c => cases named

/-- **Theorem.** A description that a file made a parser of names only categories that this file has. -/
theorem made_with_its_categories (f : File N P) (d : Descr N) (as cs : List N) (named : names d = some (as, cs)) (p : P) (made : compile lean f d = some p) : ∀ c ∈ cs, f.category c = true := by
  induction d generalizing as cs p with
  | leaf n => simp only [names, Option.some.injEq, Prod.mk.injEq] at named; simp [← named.2]
  | «alias» a => simp only [names, Option.some.injEq, Prod.mk.injEq] at named; simp [← named.2]
  | unary a d ih =>
    simp only [names, Option.map_eq_some_iff] at named
    obtain ⟨⟨bs, ds⟩, named, eq⟩ := named
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [compile] at made
    split at made
    · next q _ hd => exact ih bs ds named _ hd
    · cases made
  | binary a d e ihd ihe =>
    simp only [names] at named
    split at named
    · next bs ds es fs hd he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at named
      obtain ⟨rfl, rfl⟩ := named
      simp only [compile] at made
      split at made
      · next p' q' _ h1 h2 =>
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact ihd bs ds hd _ h1 c h
        · exact ihe es fs he _ h2 c h
      · cases made
    · cases named
  | node n d ih =>
    simp only [compile, Option.map_eq_some_iff] at made
    obtain ⟨q, hq, _⟩ := made
    exact ih as cs named q hq
  | sepBy n d e ihd ihe =>
    simp only [names] at named
    split at named
    · next bs ds es fs hd he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at named
      obtain ⟨rfl, rfl⟩ := named
      simp only [compile] at made
      split at made
      · next p' q' h1 h2 =>
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact ihd bs ds hd _ h1 c h
        · exact ihe es fs he _ h2 c h
      · cases made
    · cases named
  | cat c =>
    simp only [names, Option.some.injEq, Prod.mk.injEq] at named
    obtain ⟨rfl, rfl⟩ := named
    simp only [compile] at made
    split at made
    · next h => simpa using h
    · cases made
  | parser c => cases named

/-- What's kept for a constant: the parser, and what it was made with. -/
structure Kept (N P : Type) where
  parser : P
  aliases : List N
  categories : List N

/-- The parsers that are kept, each in its constant's place: the places are numbered here. -/
abbrev Table (N P : Type) := Nat → Option (Kept N P)

variable (own : N → Option (Alias P))

/-- The file has under each of these names what Lean registers itself. (In the code: the very same object.) -/
def Own (f : File N P) (as : List N) : Prop := ∀ a ∈ as, f.aliases a = own a

/-- The parser that's kept in this place, where the file has what it was made with. -/
def take (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (code : Nat) : Option P :=
  match t code with
  | some k => if Own own f k.aliases ∧ k.categories.all f.category then some k.parser else none
  | none => none

/-- What's kept once a file has made `p` of the description `d` of the constant with this place. -/
def keep (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (code : Nat) (d : Descr N) (p : P) : Table N P :=
  match names d with
  | some (as, cs) => if Own own f as then fun i => if i = code then some ⟨p, as, cs⟩ else t i else t
  | none => t

/-- An import comes to the parser of the constant with this place, whose description is `d`: what it has for it, and what's kept then. -/
def imported (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (code : Nat) (d : Descr N) : Option P × Table N P :=
  match take own f t code with
  | some p => (some p, t)
  | none => match compile lean f d with
    | some p => (some p, keep own f t code d p)
    | none => (none, t)

variable (descr : Nat → Descr N)

/-- What's kept is what any file makes of it that has what it was made with. -/
def Right (t : Table N P) : Prop :=
  ∀ code k, t code = some k → names (descr code) = some (k.aliases, k.categories) ∧
    ∀ f : File N P, Own own f k.aliases → (∀ c ∈ k.categories, f.category c = true) → compile lean f (descr code) = some k.parser

/-- **Theorem.** A file that's given a kept parser would have made the very same itself. -/
theorem given_is_made (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (right : Right lean own descr t) (code : Nat) (p : P) (given : take own f t code = some p) :
    compile lean f (descr code) = some p := by
  simp only [take] at given
  split at given
  · next k has =>
    split at given
    · next h =>
      obtain rfl := Option.some.inj given
      exact (right code k has).2 f h.1 (by simpa [List.all_eq_true] using h.2)
    · cases given
  · cases given

theorem right_keep (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (right : Right lean own descr t) (code : Nat) (p : P) (made : compile lean f (descr code) = some p) :
    Right lean own descr (keep own f t code (descr code) p) := by
  simp only [keep]
  split
  · next as cs named =>
    split
    · next its =>
      intro i k has
      by_cases h : i = code
      · subst h
        simp only [ite_true, Option.some.injEq] at has
        subst has
        refine ⟨named, fun g owns cats => ?_⟩
        rw [← made]
        refine the_same_names_the_same_parser lean g f _ as cs named (fun a ha => (owns a ha).trans (its a ha).symm) fun c hc => ?_
        rw [cats c hc, made_with_its_categories lean f _ as cs named p made c hc]
      · simp only [h, ite_false] at has
        exact right i k has
    · exact right
  · exact right

/-- **Theorem.** An import has for each parser what it would have made itself, an error where it would have had one, and leaves a right table to the others. -/
theorem an_import_has_its_own (f : File N P) [DecidablePred (Own own f)] (t : Table N P) (right : Right lean own descr t) (code : Nat) :
    (imported lean own f t code (descr code)).1 = compile lean f (descr code) ∧ Right lean own descr (imported lean own f t code (descr code)).2 := by
  simp only [imported]
  split
  · next p given => exact ⟨(given_is_made lean own descr f t right code p given).symm, right⟩
  · split
    · next p made => exact ⟨made.symm, right_keep lean own descr f t right code p made⟩
    · next made => exact ⟨made.symm, right⟩

/-- One file after the other, each at some of its parsers, in whichever order: what each of them has. -/
def run [∀ f : File N P, DecidablePred (Own own f)] : Table N P → List (File N P × Nat) → List (Option P)
  | _, [] => []
  | t, (f, code) :: more => (imported lean own f t code (descr code)).1 :: run (imported lean own f t code (descr code)).2 more

/-- **Theorem.** Whatever files ran before, and with whatever aliases and categories: each file has the parsers that it would have made alone. -/
theorem every_table [∀ f : File N P, DecidablePred (Own own f)] (all : List (File N P × Nat)) (t : Table N P) (right : Right lean own descr t) :
    run lean own descr t all = all.map fun (f, code) => compile lean f (descr code) := by
  induction all generalizing t with
  | nil => rfl
  | cons one more ih =>
    obtain ⟨its, right⟩ := an_import_has_its_own lean own descr one.1 t right one.2
    simp only [run, List.map_cons, its, ih _ right]

theorem right_empty : Right lean own descr (fun _ => none) := by
  intro _ _ has
  cases has

/-! ## Controls: a table that leaves one of the conditions out gives a file another parser than its own -/
namespace Controls

/-- A table that gives what it has for a constant, and asks nothing. -/
def takeAny (t : Table Nat Nat) (code : Nat) : Option Nat := (t code).map (·.parser)

def lean₀ : Lean (N := Nat) Nat := ⟨id, fun n p => n + p, fun n p q => n + p * q, id⟩
/-- Lean's own alias 0, and what a file has that put another one there. -/
def ownAlias : Nat → Option (Alias Nat) := fun _ => some (.const 7)
def usual : File Nat Nat := ⟨ownAlias, fun _ => true, fun _ => none⟩
def swapped : File Nat Nat := ⟨fun _ => some (.const 8), fun _ => true, fun _ => none⟩
def without : File Nat Nat := ⟨ownAlias, fun _ => false, fun _ => none⟩

/-- Another alias under the name: the kept parser isn't what this file makes. -/
theorem with_another_alias : takeAny (fun _ => some ⟨7, [0], []⟩) 0 = compile lean₀ usual (.alias 0) ∧ takeAny (fun _ => some ⟨7, [0], []⟩) 0 ≠ compile lean₀ swapped (.alias 0) := by decide

/-- No such category: this file has Lean's error. -/
theorem without_the_category : takeAny (fun _ => some ⟨3, [], [3]⟩) 0 = compile lean₀ usual (.cat 3) ∧ takeAny (fun _ => some ⟨3, [], [3]⟩) 0 ≠ compile lean₀ without (.cat 3) := by decide

/-- Another parser's constant, which is another one in the other file: two files with the same aliases and categories make different parsers. That's why nothing is kept of a description that names one. -/
theorem another_constant : compile lean₀ { usual with parsers := fun _ => some 1 } (.parser 0) ≠ compile lean₀ { usual with parsers := fun _ => some 2 } (.parser 0) := by decide

/-- One that was made by a file with another alias, and is kept all the same: a file with Lean's own is given it. -/
theorem kept_of_a_swapped_one : compile lean₀ swapped (.alias 0) = some 8 ∧ compile lean₀ usual (.alias 0) ≠ some 8 := by decide

end Controls

#print axioms the_same_names_the_same_parser
#print axioms given_is_made
#print axioms an_import_has_its_own
#print axioms every_table

end ParsersOnce
