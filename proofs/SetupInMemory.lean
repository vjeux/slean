import Lean.Setup
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-!
# A setup in memory is the one that its text says (spec 017 FR102)

What a module's `lean` is given besides its source is Lake's setup of it: its name, its package, its libraries, its options, and the files of every module below it. Stock Lake prints that as
JSON into a file, and `lean` parses the file again. slean's Lake runs most modules in its own process, and gives each of those the setup itself.

**What is to be shown:** the setup that `lean` would have read from the text is the one that it's given.

* `text_is_setup`: of a setup of which Lake has asked `Plain`, and of any text that says it, what `lean` reads has the same name, package, libraries and plugins, and the two maps in it, of
  the files and of the options, say the same of every name. Any text: whatever white space stands between two entries, whichever entry comes first, with slean's number in front
  (`signed_says`) or without it.
* `same_answers`: so a run that's given the setup gets the same answers as one that has read it. The trees of the two maps can lie otherwise in memory; but a run looks a module's files up by its
  name, and goes through the options in their order.
* `Plain` asks of each name whether Lean reads it from its own text as it is. It doesn't of some: it refuses a name with a `»`, and to Lake a module `Odd/a.b/_inaccessible.lean` has a name of
  three parts, and to the `lean` that reads its setup one of four (the controls at the end). A setup with such a name goes as text, and `lean` refuses or renames the module as ever.

These are Lean's own functions here, not copies: `toJson` and `fromJson?` of a `ModuleSetup` and all that's in it, `NameMap`'s among them, `Name.toString` and `String.toName`. Lean's printer and
parser of JSON are `partial`, so that nothing can be proved of them; what slean has in their place is modelled (`Says`, `value`).

**Taken as given:**
* slean's `toJson` and `fromJson?` of these types are Lean's (spec 016).
* Every string of a setup is a text. Lake asks that, too: `unsafe` code can make one that is none, which is written as some text (spec 002 FR45).
* Up to v4.35.0 Lean's parser takes an object that has a key twice, of which the last counts, and a larger exponent. `key` refuses the second one here, and `number` any exponent: a text that says a setup has neither.
* Who goes through the objects themselves sees the trees as they lie. That's the key by which an import is kept (`import_key`): another tree is another key, and the import is made once more.

| here | in the code | as read |
|---|---|---|
| `Plain`, but for the modules below | `ports/slean-lake/src/build/module_imports.rs` `setup_reads_back` | `e6125a25` |
| the same: asked of each setup that Lake makes, which gives no `imports?` and no plugin an `initFn?` | `ports/slean-lake/src/build/module_imports.rs` `module_setup` | `24ba96d0` |
| the same | `ports/slean-lake/src/build/module_imports.rs` `setup_of` | `273ad30e` |
| `Plain.below`: of each module's name, once in a build | `ports/slean-lake/src/build/below.rs` `reads_back` | `6e7bab49` |
| the same: of a module below, where its files are noted | `ports/slean-lake/src/build/below.rs` `visit_below` | `c279b72b` |
| the same: and of all that's put into the map | `ports/slean-lake/src/build/below.rs` `trans_import_arts` | `47ba3a9e` |
| `ReadsBack`, `reads_back` | `ports/slean-lake/src/build/below.rs` `name_reads_back` | `19ce71f4` |
| `Name.fromJson?` | `ports/slean-lean/src/data/data/json_from_to.rs` `name_from_json_q` | `9a14d3ba` |
| who is given the setup itself: nobody where it isn't `Plain` | `ports/slean-lake/src/build/setup.rs` `Setup::in_memory` | `8ff4bf11` |
| the same: the setup and its text, side by side | `ports/slean-lake/src/build/actions.rs` `setup_called` | `a7abad43` |
| the same: such a module runs in another process | `engines/slean-driver/src/lake_worker.rs` `run_in_process` | `489988fd` |
| the same: the run has it where it would have read the file | `ports/slean-lean/src/env/setup.rs` `module_setup_load_as_read` | `a8d05516` |
| `same_answers`: what a run does with it | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_setup` | `b94b77c4` |
| the same: a module's files | `ports/slean-lean/src/env/import_walk.rs` `named_for` | `53f55205` |
| `Says`, of Lake's text | `ports/slean-lake/src/build/actions.rs` `setup_text` | `d45d9068` |
| `signed` | `engines/slean-base/src/made.rs` `signed` | `a31099d8` |
| `Says` | `ports/slean-lean/src/data/data/json.rs` `Doc::json` | `20557b20` |
| `Between`: the commas | `ports/slean-lean/src/data/data/json.rs` `Doc::bracket` | `d0e4eab4` |
| the same: the white space behind them, and behind a colon | `ports/slean-lean/src/data/data/json.rs` `Doc::pretty` | `446687d1` |
| `quoted` | `engines/slean-base/src/json.rs` `string` | `058203e6` |
| `escaped` | `engines/slean-base/src/json.rs` `escape` | `4a498923` |
| `parse` | `ports/slean-lean/src/data/data/json_parse.rs` `parse` | `afe8a0a3` |
| `value`, `elements`, `entries`, `inserted` | `ports/slean-lean/src/data/data/json_parse.rs` `value` | `701e89fe` |
| `value`: by the first character | `engines/slean-base/src/json.rs` `P::value` | `2a72df62` |
| `another` | `engines/slean-base/src/json.rs` `P::another` | `b2af302d` |
| the same: in an array | `engines/slean-base/src/json.rs` `Arr::next` | `c6ca1176` |
| the same: in an object | `engines/slean-base/src/json.rs` `Obj::next_key` | `885a813f` |
| `key` | `engines/slean-base/src/json.rs` `Obj::key` | `17027d98` |
| `stringIn`, `string` | `engines/slean-base/src/json.rs` `P::text` | `91dd4942` |
| `unescaped` | `engines/slean-base/src/json.rs` `P::escaped_char` | `84825740` |
| `hex` | `engines/slean-base/src/json.rs` `P::hex_char` | `8d0e5668` |
| `number`: its digits | `engines/slean-base/src/json.rs` `P::decimal` | `4dc094d7` |
| the same: that no exponent follows | `engines/slean-base/src/json.rs` `P::exponent` | `bbdf90bc` |
| the same: the number of these digits | `ports/slean-lean/src/data/data/json_parse.rs` `decimals` | `a295d8d2` |
| `word` | `engines/slean-base/src/json.rs` `P::word` | `016c9e2f` |
-/

namespace SetupInMemory
open Lean Std

/-! ## Lean's order of names, by which a `NameMap` is kept, is one -/

theorem aux_num (p q : Name) (m n : Nat) : Name.quickCmpAux (.num p m) (.num q n) = (compare m n).then (Name.quickCmpAux p q) := by
  simp only [Name.quickCmpAux]; cases compare m n <;> rfl
theorem aux_str (p q : Name) (s t : String) : Name.quickCmpAux (.str p s) (.str q t) = (compare s t).then (Name.quickCmpAux p q) := by
  simp only [Name.quickCmpAux]; cases compare s t <;> rfl

theorem aux_eq {a b : Name} : Name.quickCmpAux a b = .eq ↔ a = b := by
  induction a generalizing b with
  | anonymous => cases b <;> simp [Name.quickCmpAux]
  | str p s ih =>
    cases b with
    | str q t => rw [aux_str, Ordering.then_eq_eq, ih, LawfulEqCmp.compare_eq_iff_eq]; simp [and_comm]
    | _ => simp [Name.quickCmpAux]
  | num p n ih =>
    cases b with
    | num q m => rw [aux_num, Ordering.then_eq_eq, ih, LawfulEqCmp.compare_eq_iff_eq]; simp [and_comm]
    | _ => simp [Name.quickCmpAux]

theorem aux_swap (a b : Name) : Name.quickCmpAux a b = (Name.quickCmpAux b a).swap := by
  induction a generalizing b with
  | anonymous => cases b <;> simp [Name.quickCmpAux]
  | str p s ih =>
    cases b with
    | str q t => rw [aux_str, aux_str, Ordering.swap_then, ← ih, ← OrientedCmp.eq_swap]
    | _ => simp [Name.quickCmpAux]
  | num p n ih =>
    cases b with
    | num q m => rw [aux_num, aux_num, Ordering.swap_then, ← ih, ← OrientedCmp.eq_swap]
    | _ => simp [Name.quickCmpAux]

/-- Of two orders, one where the other says that two are the same, is an order. -/
theorem then_trans {α β : Type} {f : α → α → Ordering} {g : β → β → Ordering} [TransCmp f] {a b c : α} {x y z : β}
    (second : (g x y).isLE → (g y z).isLE → (g x z).isLE) (h : ((f a b).then (g x y)).isLE) (h' : ((f b c).then (g y z)).isLE) :
    ((f a c).then (g x z)).isLE := by
  rw [Ordering.isLE_then_iff_or] at *
  rcases h with h | ⟨h, k⟩
  · left
    rcases h' with h' | ⟨h', _⟩
    · exact TransCmp.lt_trans h h'
    · exact TransCmp.lt_of_lt_of_eq h h'
  · rcases h' with h' | ⟨h', k'⟩
    · exact .inl (TransCmp.lt_of_eq_of_lt h h')
    · exact .inr ⟨TransCmp.eq_trans h h', second k k'⟩

theorem aux_trans {a b c : Name} : (Name.quickCmpAux a b).isLE → (Name.quickCmpAux b c).isLE → (Name.quickCmpAux a c).isLE := by
  induction a generalizing b c with
  | anonymous => cases c <;> simp [Name.quickCmpAux]
  | str p s ih =>
    cases b <;> cases c <;> (try simp only [aux_str]) <;> (try (simp [Name.quickCmpAux]; done))
    exact fun h h' => then_trans (f := compare) (g := Name.quickCmpAux) ih h h'
  | num p n ih =>
    cases b <;> cases c <;> (try simp only [aux_num]) <;> (try (simp [Name.quickCmpAux]; done))
    exact fun h h' => then_trans (f := compare) (g := Name.quickCmpAux) ih h h'

theorem quick_is (a b : Name) : a.quickCmp b = (compare a.hash b.hash).then (Name.quickCmpAux a b) := by
  simp only [Name.quickCmp]; cases compare a.hash b.hash <;> rfl

instance : TransCmp Name.quickCmp where
  eq_swap {a b} := by rw [quick_is, quick_is, Ordering.swap_then, ← aux_swap, ← OrientedCmp.eq_swap]
  isLE_trans {a b c} h h' := by
    rw [quick_is] at *
    exact then_trans (f := compare) (g := Name.quickCmpAux) aux_trans h h'

instance : LawfulEqCmp Name.quickCmp where
  compare_self {a} := by rw [quick_is, Ordering.then_eq_eq]; exact ⟨ReflCmp.compare_self, aux_eq.2 rfl⟩
  eq_of_compare {a b} h := by rw [quick_is, Ordering.then_eq_eq] at h; exact aux_eq.1 h.2

/-! ## A map, written into an object and read again -/

/-- What `Name.fromJson?` and `NameMap.fromJson?` make of the text that `toString` gives of `n`: `n` itself. -/
def ReadsBack (n : Name) : Prop :=
  if n.toString = "[anonymous]" then n = .anonymous else n.toString.toName = n

/-- What's read there, as both functions say it. -/
theorem ReadsBack.cases {n : Name} (h : ReadsBack n) :
    (n.toString = "[anonymous]" ∧ n = .anonymous) ∨ (n.toString ≠ "[anonymous]" ∧ n.toString.toName = n) := by
  unfold ReadsBack at h; split at h <;> simp_all

/-- Two names that read back have two texts. -/
theorem text_tells {a b : Name} (ha : ReadsBack a) (hb : ReadsBack b) (e : a.toString = b.toString) : a = b := by
  rcases ha.cases with ⟨x, rfl⟩ | ⟨x, y⟩ <;> rcases hb.cases with ⟨x', rfl⟩ | ⟨x', y'⟩
  · rfl
  · exact absurd (e ▸ x) x'
  · exact absurd (e ▸ x') x
  · rw [← y, ← y', e]

/-- The name that reads back isn't the anonymous one, but where its text says so. -/
theorem ReadsBack.not_anonymous {n : Name} (h : ReadsBack n) (x : n.toString ≠ "[anonymous]") : n.isAnonymous = false := by
  rcases h.cases with ⟨y, _⟩ | ⟨_, y⟩
  · exact absurd y x
  · cases n with
    | anonymous => exact absurd rfl x
    | _ => rfl

variable {α : Type}

/-- The pairs `l` written under their names' texts, one after the other. -/
def written [ToJson α] (l : List (Name × α)) (into : Std.TreeMap.Raw String Json) : Std.TreeMap.Raw String Json :=
  l.foldl (fun n kv => n.insert kv.1.toString (toJson kv.2)) into

theorem written_wf [ToJson α] (l : List (Name × α)) : ∀ {t}, t.WF → (written l t).WF := by
  induction l with
  | nil => exact id
  | cons kv l ih => exact fun h => ih (h.insert)

/-- What stands under the text `s` there: the value of the name whose text it is, or what stood there before. -/
theorem written_get [ToJson α] (l : List (Name × α)) (apart : l.Pairwise fun a b => a.1 ≠ b.1) (back : ∀ kv ∈ l, ReadsBack kv.1) (s : String) :
    ∀ {t}, t.WF → ∀ (j : Json), (written l t)[s]? = some j ↔ (∃ kv ∈ l, kv.1.toString = s ∧ toJson kv.2 = j) ∨ ((∀ kv ∈ l, kv.1.toString ≠ s) ∧ t[s]? = some j) := by
  induction l with
  | nil => intro t _ j; simp [written]
  | cons kv l ih =>
    intro t wf j
    rw [List.pairwise_cons] at apart
    have step := ih apart.2 (fun kv h => back kv (List.mem_cons_of_mem _ h)) (t := t.insert kv.1.toString (toJson kv.2)) wf.insert j
    rw [show written (kv :: l) t = written l (t.insert kv.1.toString (toJson kv.2)) from rfl, step, Std.TreeMap.Raw.getElem?_insert wf]
    have other : ∀ kv' ∈ l, kv'.1.toString ≠ kv.1.toString := fun kv' h e =>
      apart.1 kv' h (text_tells (back kv (by simp)) (back kv' (List.mem_cons_of_mem _ h)) e.symm)
    by_cases e : kv.1.toString = s
    · subst e
      simp only [LawfulEqCmp.compare_eq_iff_eq, ite_true, Option.some.injEq, List.mem_cons, forall_eq_or_imp, ne_eq, not_true, false_and, or_false]
      constructor
      · rintro (⟨kv', h, x, y⟩ | ⟨_, x⟩)
        · exact absurd x (other kv' h)
        · exact ⟨kv, .inl rfl, rfl, x⟩
      · rintro ⟨kv', rfl | h, x, y⟩
        · exact .inr ⟨other, y⟩
        · exact absurd x (other kv' h)
    · simp only [LawfulEqCmp.compare_eq_iff_eq, e, ite_false, List.mem_cons, forall_eq_or_imp, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro (⟨kv', h, x⟩ | x)
        · exact .inl ⟨kv', .inr h, x⟩
        · exact .inr x
      · rintro (⟨kv', rfl | h, x⟩ | x)
        · exact absurd x.1 e
        · exact .inl ⟨kv', h, x⟩
        · exact .inr x

/-- A `NameMap`, as what it is. -/
abbrev Map (α : Type) := TreeMap Name α Name.quickCmp

/-- What `NameMap.fromJson?` does with one entry. -/
def reads [FromJson α] (m : Map α) (k : String) (v : Json) : Except String (Map α) := do
  if k == "[anonymous]" then
    return m.insert .anonymous (← fromJson? v)
  else
    let n := k.toName
    if n.isAnonymous then
      throw s!"expected a `Name`, got '{k}'"
    else
      return m.insert n (← fromJson? v)

/-- An entry whose name reads back, with a value that's read as `v`, is put there under that name. -/
theorem reads_one [FromJson α] {n : Name} {v : α} {j : Json} (h : ReadsBack n) (value : fromJson? j = Except.ok v) (m : Map α) :
    reads m n.toString j = .ok (m.insert n v) := by
  unfold reads
  rcases h.cases with ⟨x, rfl⟩ | ⟨x, y⟩
  · simp [x, value, bind, Except.bind, pure, Except.pure]
  · simp [x, y, h.not_anonymous x, value, bind, Except.bind, pure, Except.pure]

/-! ## The setup -/

theorem value_back (v : LeanOptionValue) : fromJson? (toJson v) = Except.ok v := by
  cases v <;> rfl

/-- What's under `k` in the object made of `l`, whose keys are apart. -/
theorem under (l : List (String × Json)) (k : String) (j : Json) (apart : l.Pairwise fun a b => ¬ compare a.1 b.1 = .eq) (h : (k, j) ∈ l) :
    (Json.mkObj l).getObjValD k = j := by
  have : (TreeMap.Raw.ofList l compare)[k]? = some j := TreeMap.Raw.getElem?_ofList_of_mem ReflCmp.compare_self apart h
  show ((match (TreeMap.Raw.ofList l compare).get? k with | some v => pure v | none => throw _ : Except String Json)).toOption.getD .null = j
  rw [show (TreeMap.Raw.ofList l compare).get? k = some j from this]; rfl

/-- What's under `k` where the object has nothing there. -/
theorem under_none (l : List (String × Json)) (k : String) (h : (l.map (·.1)).contains k = false) : (Json.mkObj l).getObjValD k = .null := by
  have : (TreeMap.Raw.ofList l compare)[k]? = none := TreeMap.Raw.getElem?_ofList_of_contains_eq_false h
  show ((match (TreeMap.Raw.ofList l compare).get? k with | some v => pure v | none => throw _ : Except String Json)).toOption.getD .null = .null
  rw [show (TreeMap.Raw.ofList l compare).get? k = none from this]; rfl

/-- What Lake asks of a setup before a run gets it in memory (`setup_reads_back`, `below::reads_back`). -/
structure Plain (s : ModuleSetup) : Prop where
  name : ReadsBack s.name
  imports : s.imports? = none
  below : ∀ (n : Name) (arts : ImportArtifacts), (show Map ImportArtifacts from s.importArts)[n]? = some arts → ReadsBack n
  plugins : ∀ p ∈ s.plugins, p.initFn? = none
  options : ∀ (n : Name) (v : LeanOptionValue), (show Map LeanOptionValue from s.options.values)[n]? = some v → ReadsBack n

/-- The same setup, but for how the two maps lie in memory, which hold the same. -/
structure Same (a b : ModuleSetup) : Prop where
  name : a.name = b.name
  package : a.package? = b.package?
  isModule : a.isModule = b.isModule
  imports : a.imports? = b.imports?
  below : TreeMap.Equiv (show Map ImportArtifacts from a.importArts) b.importArts
  dynlibs : a.dynlibs = b.dynlibs
  plugins : a.plugins = b.plugins
  options : TreeMap.Equiv (show Map LeanOptionValue from a.options.values) b.options.values

/-! ## A string's text -/

/-- `json::escape` of one character. -/
def escaped (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if c.toNat < 0x20 then ['\\', 'u', '0', '0', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] else [c]

/-- `json::string`. -/
def quoted (s : String) : List Char := '"' :: (s.toList.flatMap escaped ++ ['"'])

/-- `P::hex_char`. -/
def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- `P::escaped_char`, of what's written behind a `\`. (What nobody writes there is refused here.) -/
def unescaped : List Char → Option (Char × List Char)
  | '\\' :: r => some ('\\', r)
  | '"' :: r => some ('"', r)
  | 'n' :: r => some ('\n', r)
  | 'r' :: r => some ('\r', r)
  | 'u' :: a :: b :: c :: d :: r =>
    match hex a, hex b, hex c, hex d with
    | some a, some b, some c, some d =>
      let v := ((a * 16 + b) * 16 + c) * 16 + d
      if v < 0xd800 then some (Char.ofNat v, r) else none
    | _, _, _, _ => none
  | _ => none

/-- `P::text`: a string's text, after its opening quote and past its closing one, in at most `n` steps. `read`: what it has by now. -/
def stringIn : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | _, _, [] => none
  | n + 1, read, c :: r =>
    if c = '"' then some (read, r)
    else if c = '\\' then
      match unescaped r with
      | some (c, r') => stringIn n (read ++ [c]) r'
      | none => none
    else if c.toNat < 0x20 then none
    else stringIn n (read ++ [c]) r

/-- The digits of the 32 characters that are written by their numbers. -/
theorem hex_digit : ∀ n : Fin 32, hex (Nat.digitChar (n.val / 16)) = some (n.val / 16) ∧ hex (Nat.digitChar (n.val % 16)) = some (n.val % 16) := by
  decide

theorem by_number (c : Char) (h : c.toNat < 0x20) (r : List Char) :
    unescaped ('u' :: '0' :: '0' :: Nat.digitChar (c.toNat / 16) :: Nat.digitChar (c.toNat % 16) :: r) = some (c, r) := by
  obtain ⟨a, b⟩ := hex_digit ⟨c.toNat, h⟩
  have z : hex '0' = some 0 := by decide
  have v : ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
  simp only at a b
  simp only [unescaped, z, a, b, v, show c.toNat < 0xd800 by omega, ite_true, Char.ofNat_toNat]

theorem string_escape {n : Nat} {read r r' : List Char} {c : Char} (h : unescaped r = some (c, r')) :
    stringIn (n + 1) read ('\\' :: r) = stringIn n (read ++ [c]) r' := by
  simp only [stringIn, show ('\\' : Char) ≠ '"' by decide, ite_false, ite_true, h]

theorem string_char (n : Nat) (read : List Char) (c : Char) (r : List Char) : stringIn (n + 1) read (escaped c ++ r) = stringIn n (read ++ [c]) r := by
  unfold escaped
  split
  · subst_vars; exact string_escape rfl
  split
  · subst_vars; exact string_escape rfl
  split
  · subst_vars; exact string_escape rfl
  split
  · subst_vars; exact string_escape rfl
  split
  · rename_i h; exact string_escape (by_number c h r)
  · rename_i a b _ _ h; simp only [List.singleton_append, stringIn, a, b, h, ite_false]

theorem string_read (s : List Char) : ∀ (n : Nat) (read r : List Char), s.length < n → stringIn n read (s.flatMap escaped ++ '"' :: r) = some (read ++ s, r) := by
  induction s with
  | nil => intro n read r h; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h); simp [stringIn]
  | cons c s ih =>
    intro n read r h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [List.flatMap_cons, List.append_assoc, string_char, ih _ _ _ (by simpa using h)]; simp

/-- Each character is written by one at least. -/
theorem escaped_longer (c : Char) : 1 ≤ (escaped c).length := by
  unfold escaped; repeat' split
  all_goals simp

theorem text_longer (s : List Char) : s.length ≤ (s.flatMap escaped).length := by
  induction s with
  | nil => simp
  | cons c s ih => have := escaped_longer c; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- `P::text`, with as many steps as the text is long. -/
def string (t : List Char) : Option (String × List Char) := (stringIn (t.length + 1) [] t).map fun (read, r) => (String.ofList read, r)

/-- **A string is read as it was written.** -/
theorem quoted_read (s : String) (r : List Char) : string (s.toList.flatMap escaped ++ '"' :: r) = some (s, r) := by
  have := text_longer s.toList
  rw [string, string_read _ _ _ _ (by simp only [List.length_append, List.length_cons]; omega)]
  simp

/-! ## A value's text -/

def isSpace (c : Char) : Bool := c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r'

/-- `l`, each of it as `says` has it, with a comma and any white space between two. -/
inductive Between {α : Type} (says : α → List Char → Prop) : List α → List Char → Prop where
  | none : Between says [] []
  | one {a t} : says a t → Between says [a] t
  | more {a b l t w u} : says a t → (∀ c ∈ w, isSpace c) → Between says (b :: l) u → Between says (a :: b :: l) (t ++ ',' :: (w ++ u))

/-- One of an object's entries: its key, a colon, any white space, and its value as `says` has it. -/
def Entry (says : Json → List Char → Prop) (kj : String × Json) (t : List Char) : Prop :=
  ∃ w u, (∀ c ∈ w, isSpace c) ∧ says kj.2 u ∧ t = quoted kj.1 ++ ':' :: (w ++ u)

/-- `Doc::json`, `Doc::pretty`: `t` says `j`, whatever the layout puts behind each `,` and `:`. `d`: how deep it is at most. Of numbers only the natural ones, which is what an option has. -/
def Says : Nat → Json → List Char → Prop
  | 0, _, _ => False
  | _ + 1, .null, t => t = ['n', 'u', 'l', 'l']
  | _ + 1, .bool true, t => t = ['t', 'r', 'u', 'e']
  | _ + 1, .bool false, t => t = ['f', 'a', 'l', 's', 'e']
  | _ + 1, .num n, t => ∃ k : Nat, n = ⟨k, 0⟩ ∧ t = Nat.toDigits 10 k
  | _ + 1, .str s, t => t = quoted s
  | d + 1, .arr a, t => ∃ u, Between (Says d) a.toList u ∧ t = '[' :: (u ++ [']'])
  | d + 1, .obj m, t => m.WF ∧ ∃ l u, l.Perm m.toList ∧ Between (Entry (Says d)) l u ∧ t = '{' :: (u ++ ['}'])

/-! ## Who reads it -/

/-- `P::ws`. -/
def ws (t : List Char) : List Char := t.dropWhile isSpace

/-- `P::another`: whether another entry follows in the array or object that `close` closes, and the text from there on. -/
def another (first : Bool) (close : Char) (t : List Char) : Option (Bool × List Char) :=
  match ws t with
  | [] => none
  | c :: r =>
    if c = close then some (false, r)
    else if first then some (true, c :: r)
    else if c = ',' then some (true, ws r)
    else none

/-- `Obj::key`: a key that none of `read` has, and the `:` behind it. -/
def key (read : List String) : List Char → Option (String × List Char)
  | [] => none
  | c :: r =>
    if c = '"' then
      match string r with
      | none => none
      | some (k, r) =>
        if k ∈ read then none else
        match ws r with
        | [] => none
        | c :: r => if c = ':' then some (k, r) else none
    else none

/-- `P::num`, `decimal`: a number without a sign, a point and an exponent. (What nobody writes there is refused here.) -/
def number (c : Char) (r : List Char) : Option (Json × List Char) :=
  let (n, r) := if c = '0' then (0, r) else (Nat.ofDigitChars 10 ((c :: r).takeWhile Char.isDigit) 0, (c :: r).dropWhile Char.isDigit)
  match r with
  | [] => some (.num ⟨n, 0⟩, [])
  | c :: r => if c = '.' ∨ c = 'e' ∨ c = 'E' then none else some (.num ⟨n, 0⟩, c :: r)

/-- `P::word`. -/
def word : List Char → List Char → Option (List Char)
  | [], r => some r
  | _ :: _, [] => none
  | c :: w, d :: r => if c = d then word w r else none

/-- An object of these entries, each put into it as it's read. -/
def inserted (l : List (String × Json)) : Std.TreeMap.Raw String Json := l.foldl (fun m kj => m.insert kj.1 kj.2) ∅

mutual
/-- `json_parse::value` with `P::value`: the next value, in at most `n` steps. -/
def value : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, t =>
    match ws t with
    | [] => none
    | c :: r =>
      if c = '[' then (elements n true r).map fun (l, r) => (.arr l.toArray, r)
      else if c = '{' then (entries n true [] r).map fun (l, r) => (.obj (inserted l), r)
      else if c = '"' then (string r).map fun (s, r) => (.str s, r)
      else if c = 't' then (word ['r', 'u', 'e'] r).map fun r => (.bool true, r)
      else if c = 'f' then (word ['a', 'l', 's', 'e'] r).map fun r => (.bool false, r)
      else if c = 'n' then (word ['u', 'l', 'l'] r).map fun r => (.null, r)
      else if c.isDigit then number c r
      else none
/-- The same: an array's elements. -/
def elements : Nat → Bool → List Char → Option (List Json × List Char)
  | 0, _, _ => none
  | n + 1, first, t =>
    match another first ']' t with
    | none => none
    | some (false, r) => some ([], r)
    | some (true, r) =>
      match value n r with
      | none => none
      | some (j, r) => (elements n false r).map fun (l, r) => (j :: l, r)
/-- The same: an object's entries, `read` the ones before. -/
def entries : Nat → Bool → List (String × Json) → List Char → Option (List (String × Json) × List Char)
  | 0, _, _, _ => none
  | n + 1, first, read, t =>
    match another first '}' t with
    | none => none
    | some (false, r) => some (read, r)
    | some (true, r) =>
      match key (read.map (·.1)) r with
      | none => none
      | some (k, r) =>
        match value n r with
        | none => none
        | some (j, r) => entries n false (read ++ [(k, j)]) r
end

/-- `json_parse::parse`. -/
def parse (t : List Char) : Option Json :=
  match value (2 * t.length + 1) t with
  | some (j, r) => if ws r = [] then some j else none
  | none => none

/-! ## It reads what was written -/

/-- Two lists as long as one another, whose elements are each so. -/
inductive Each {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Each r [] []
  | cons {a b l m} : r a b → Each r l m → Each r (a :: l) (b :: m)

/-- Two values that say the same: an object's tree may be another. -/
def Alike : Nat → Json → Json → Prop
  | 0, _, _ => False
  | d + 1, .arr a, j => ∃ b, j = .arr b ∧ Each (Alike d) a.toList b.toList
  | d + 1, .obj m, j => ∃ m', j = .obj m' ∧ m'.WF ∧ ∀ k : String, (m[k]? = none ∧ m'[k]? = none) ∨ ∃ a b, m[k]? = some a ∧ m'[k]? = some b ∧ Alike d a b
  | _ + 1, j, j' => j' = j

theorem ws_space {w t : List Char} (h : ∀ c ∈ w, isSpace c) : ws (w ++ t) = ws t := by
  unfold ws; induction w with
  | nil => rfl
  | cons c w ih => rw [List.cons_append, List.dropWhile_cons_of_pos (h c (by simp))]; exact ih fun c m => h c (by simp [m])

theorem ws_here {c : Char} {t : List Char} (h : isSpace c = false) : ws (c :: t) = c :: t := by
  unfold ws; rw [List.dropWhile_cons_of_neg (by simp [h])]

/-- What a value begins with. -/
def Begins (t : List Char) : Prop := ∃ c u, t = c :: u ∧ isSpace c = false ∧ c ≠ ']' ∧ c ≠ '}'

theorem digit_head (n : Nat) : ∃ c u, Nat.toDigits 10 n = c :: u ∧ c.isDigit ∧ (c = '0' → n = 0) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · rw [Nat.toDigits_of_lt_base h]; exact ⟨_, [], rfl, by simpa using h, fun e => by simpa using e⟩
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
      obtain ⟨c, u, e, a, b⟩ := ih (n / 10) (by omega)
      exact ⟨c, u ++ [(n % 10).digitChar], by rw [e]; rfl, a, fun z => by have := b z; omega⟩

theorem digit_plain {c : Char} (h : c.isDigit) : isSpace c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ '"' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ 'n' := by
  refine ⟨?_, ?_⟩
  · cases e : isSpace c with
    | false => rfl
    | true => simp [isSpace] at e; rcases e with rfl | rfl | rfl | rfl <;> simp at h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

theorem says_begins {d : Nat} {j : Json} {t : List Char} (h : Says d j t) : Begins t := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    cases j with
    | null => subst h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
    | bool b => cases b <;> (subst h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩)
    | num n =>
      obtain ⟨k, _, rfl⟩ := h
      obtain ⟨c, u, e, a, _⟩ := digit_head k
      exact ⟨c, u, e, (digit_plain a).1, (digit_plain a).2.1, (digit_plain a).2.2.1⟩
    | str s => subst h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
    | arr a => obtain ⟨u, _, rfl⟩ := h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
    | obj m => obtain ⟨_, _, u, _, _, rfl⟩ := h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩

/-- What stands behind a value: nothing, or what goes on with or ends that around it. -/
def Follows (r : List Char) : Prop := r = [] ∨ ∃ c u, r = c :: u ∧ (c = ',' ∨ c = ']' ∨ c = '}')

theorem number_read (k : Nat) (r : List Char) (h : Follows r) : ∃ c u, Nat.toDigits 10 k ++ r = c :: u ∧ c.isDigit ∧ number c u = some (.num ⟨k, 0⟩, r) := by
  obtain ⟨c, u, e, digit, zero⟩ := digit_head k
  refine ⟨c, u ++ r, by rw [e]; rfl, digit, ?_⟩
  have stop : ∀ c u, r = c :: u → c.isDigit = false ∧ ¬ (c = '.' ∨ c = 'e' ∨ c = 'E') := by
    rintro c u rfl
    rcases h with h | ⟨_, _, h, h'⟩
    · cases h
    · cases h; rcases h' with rfl | rfl | rfl <;> decide
  have digits : ∀ c ∈ Nat.toDigits 10 k, c.isDigit := fun c m => Nat.isDigit_of_mem_toDigits (by decide) (by decide) m
  have ends : ∀ n : Nat, (match r with | [] => some (Json.num ⟨n, 0⟩, []) | c :: r => if c = '.' ∨ c = 'e' ∨ c = 'E' then none else some (.num ⟨n, 0⟩, c :: r)) = some (.num ⟨n, 0⟩, r) := by
    intro n; cases r with
    | nil => rfl
    | cons c u => simp only [(stop c u rfl).2, ite_false]
  unfold number
  by_cases z : c = '0'
  · have := zero z; subst this
    rw [Nat.toDigits_zero] at e; cases e
    simp only [ite_true, List.nil_append]; exact ends 0
  · have t : (c :: (u ++ r)).takeWhile Char.isDigit = Nat.toDigits 10 k ∧ (c :: (u ++ r)).dropWhile Char.isDigit = r := by
      rw [← List.cons_append, ← e]
      cases r with
      | nil =>
        have a := List.takeWhile_append_of_pos (l₂ := []) digits
        have b := List.dropWhile_append_of_pos (l₂ := []) digits
        simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at a b ⊢; exact ⟨a, b⟩
      | cons c' u' =>
        have := (stop c' u' rfl).1
        rw [List.takeWhile_append_of_pos digits, List.dropWhile_append_of_pos digits, List.takeWhile_cons_of_neg (by simp [this]), List.dropWhile_cons_of_neg (by simp [this])]
        simp
    simp only [z, ite_false, t, Nat.ofDigitChars_ten_toDigits]; exact ends k

/-- A value `t` is read wherever it stands, in a text of which each character gives two steps. -/
def Reads (d : Nat) : Prop := ∀ (j : Json) (t : List Char), Says d j t → ∀ (r : List Char), Follows r → ∀ n, 2 * (t ++ r).length < n →
  ∃ j', value n (t ++ r) = some (j', r) ∧ Alike d j j'

theorem begins_ws {t : List Char} (h : Begins t) (r : List Char) : ws (t ++ r) = t ++ r := by
  obtain ⟨c, u, rfl, s, _⟩ := h; exact ws_here s

theorem elements_read {d : Nat} (each : Reads d) {l : List Json} {u : List Char} (h : Between (Says d) l u) : ∀ (r : List Char) (n : Nat) (first : Bool) (t : List Char),
    (another first ']' t = match l with | [] => some (false, r) | _ => some (true, u ++ ']' :: r)) → 2 * (u ++ ']' :: r).length + 1 < n →
      ∃ l', elements n first t = some (l', r) ∧ Each (Alike d) l l' := by
  induction h with
  | none =>
    intro r n first t at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨[], by simp only [elements, at_], .nil⟩
  | @one a v says =>
    intro r n first t at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨a', e, like⟩ := each a v says (']' :: r) (.inr ⟨_, _, rfl, by simp⟩) (n + 1) (by omega)
    refine ⟨[a'], ?_, .cons like .nil⟩
    rw [elements, at_]; simp only [e]
    rw [elements]; simp [another, ws_here (show isSpace ']' = false by decide)]
  | @more a b l v w u says space rest ih =>
    intro r n first t at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have same : v ++ ',' :: (w ++ u) ++ ']' :: r = v ++ ',' :: (w ++ (u ++ ']' :: r)) := by simp
    rw [same] at at_ fuel
    simp only [List.length_append, List.length_cons] at fuel
    obtain ⟨a', e, like⟩ := each a v says (',' :: (w ++ (u ++ ']' :: r))) (.inr ⟨_, _, rfl, by simp⟩) n (by simp only [List.length_append, List.length_cons]; omega)
    have starts : Begins u := by cases rest with
      | one h => exact says_begins h
      | more h => obtain ⟨c, x, rfl, y⟩ := says_begins h; exact ⟨c, _, rfl, y⟩
    obtain ⟨l', e', likes⟩ := ih r n false (',' :: (w ++ (u ++ ']' :: r)))
      (by simp [another, ws_here (show isSpace ',' = false by decide), ws_space space, begins_ws starts]) (by simp only [List.length_append, List.length_cons]; omega)
    exact ⟨a' :: l', by rw [elements, at_]; simp only [e, e', Option.map_some], .cons like likes⟩

/-- `l'` has the keys of `l` in the same order, each with a value that says the same. -/
def Keyed (d : Nat) : List (String × Json) → List (String × Json) → Prop := Each fun a b => a.1 = b.1 ∧ Alike d a.2 b.2

theorem entry_begins {d : Nat} {a : String × Json} {t : List Char} (h : Entry (Says d) a t) : Begins t := by
  obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩

theorem entry_read {d : Nat} (each : Reads d) {a : String × Json} {v : List Char} (h : Entry (Says d) a v) (read : List (String × Json)) (new : a.1 ∉ read.map (·.1))
    (r : List Char) (after : Follows r) (n : Nat) (fuel : 2 * (v ++ r).length < n) :
    ∃ u a', key (read.map (·.1)) (v ++ r) = some (a.1, u) ∧ value n u = some (a', r) ∧ Alike d a.2 a' := by
  obtain ⟨w, u, space, says, rfl⟩ := h
  obtain ⟨a', e, like⟩ := each a.2 u says r after n (by simp only [quoted, List.length_append, List.length_cons] at fuel ⊢; omega)
  refine ⟨w ++ u ++ r, a', ?_, ?_, like⟩
  · have := quoted_read a.1 (':' :: (w ++ u) ++ r)
    simp only [quoted, List.cons_append, List.append_assoc, List.nil_append] at this ⊢
    simp only [key, ite_true, this, new, ite_false, ws_here (show isSpace ':' = false by decide)]
  · cases n with
    | zero => simp [value] at e
    | succ n =>
      have : ws (w ++ u ++ r) = ws (u ++ r) := by rw [List.append_assoc]; exact ws_space space
      rw [value, this]; rw [value] at e; exact e

theorem entries_read {d : Nat} (each : Reads d) {l : List (String × Json)} {u : List Char} (h : Between (Entry (Says d)) l u) :
    ∀ (r : List Char) (n : Nat) (first : Bool) (t : List Char) (read : List (String × Json)), l.Pairwise (fun a b => a.1 ≠ b.1) → (∀ a ∈ l, a.1 ∉ read.map (·.1)) →
      (another first '}' t = match l with | [] => some (false, r) | _ => some (true, u ++ '}' :: r)) → 2 * (u ++ '}' :: r).length + 1 < n →
        ∃ l', entries n first read t = some (read ++ l', r) ∧ Keyed d l l' := by
  induction h with
  | none =>
    intro r n first t read _ _ at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨[], by simp only [entries, at_, List.append_nil], .nil⟩
  | @one a v says =>
    intro r n first t read _ new at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨u, a', k, e, like⟩ := entry_read each says read (new a (by simp)) ('}' :: r) (.inr ⟨_, _, rfl, by simp⟩) (n + 1) (by omega)
    refine ⟨[(a.1, a')], ?_, .cons ⟨rfl, like⟩ .nil⟩
    rw [entries, at_]; simp only [k, e]
    rw [entries]; simp [another, ws_here (show isSpace '}' = false by decide)]
  | @more a b l v w u says space rest ih =>
    intro r n first t read apart new at_ fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have same : v ++ ',' :: (w ++ u) ++ '}' :: r = v ++ ',' :: (w ++ (u ++ '}' :: r)) := by simp
    rw [same] at at_ fuel
    simp only [List.length_append, List.length_cons] at fuel
    obtain ⟨x, a', k, e, like⟩ := entry_read each says read (new a (by simp)) (',' :: (w ++ (u ++ '}' :: r))) (.inr ⟨_, _, rfl, by simp⟩) n
      (by simp only [List.length_append, List.length_cons]; omega)
    have starts : Begins u := by cases rest with
      | one h => exact entry_begins h
      | more h => obtain ⟨c, x, rfl, y⟩ := entry_begins h; exact ⟨c, _, rfl, y⟩
    rw [List.pairwise_cons] at apart
    obtain ⟨l', e', likes⟩ := ih r n false (',' :: (w ++ (u ++ '}' :: r))) (read ++ [(a.1, a')]) apart.2
      (fun c m => by
        have one := apart.1 c m; have two := new c (by simp [m])
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]; exact ⟨two, fun e => one e.symm⟩)
      (by simp [another, ws_here (show isSpace ',' = false by decide), ws_space space, begins_ws starts]) (by simp only [List.length_append, List.length_cons]; omega)
    exact ⟨(a.1, a') :: l', by rw [entries, at_]; simp only [k, e, e', List.append_assoc, List.singleton_append], .cons ⟨rfl, like⟩ likes⟩

theorem inserted_wf (l : List (String × Json)) : (inserted l).WF := by
  have : ∀ (l : List (String × Json)) (t : TreeMap.Raw String Json), t.WF → (l.foldl (fun m kj => m.insert kj.1 kj.2) t).WF := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun t h => ih _ h.insert
  exact this l ∅ .emptyc

/-- What's put in under keys that are apart stands there. -/
theorem inserted_get (k : String) (l : List (String × Json)) : ∀ (t : TreeMap.Raw String Json), t.WF → l.Pairwise (fun a b => a.1 ≠ b.1) →
    (l.foldl (fun m kj => m.insert kj.1 kj.2) t)[k]? = match l.find? (·.1 = k) with | some a => some a.2 | none => t[k]? := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro t wf apart
    rw [List.pairwise_cons] at apart
    rw [List.foldl_cons, ih _ wf.insert apart.2, TreeMap.Raw.getElem?_insert wf]
    simp only [LawfulEqCmp.compare_eq_iff_eq, List.find?_cons]
    by_cases e : a.1 = k
    · have : l.find? (·.1 = k) = none := List.find?_eq_none.2 fun b m => by have := apart.1 b m; simp; rintro rfl; exact this e
      simp [this, e]
    · simp [e]

theorem keyed_find {d : Nat} {l l' : List (String × Json)} (h : Keyed d l l') (k : String) :
    (l.find? (·.1 = k) = none ∧ l'.find? (·.1 = k) = none) ∨ ∃ a b, l.find? (·.1 = k) = some a ∧ l'.find? (·.1 = k) = some b ∧ Alike d a.2 b.2 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b l m one _ ih =>
    by_cases e : a.1 = k
    · exact .inr ⟨a, b, by simp [e], by simp [← one.1, e], one.2⟩
    · have : ¬ b.1 = k := one.1 ▸ e
      simpa [e, this] using ih

theorem keyed_apart {d : Nat} {l l' : List (String × Json)} (h : Keyed d l l') (apart : l.Pairwise fun a b => a.1 ≠ b.1) : l'.Pairwise fun a b => a.1 ≠ b.1 := by
  induction h with
  | nil => exact .nil
  | @cons a b l m one rest ih =>
    rw [List.pairwise_cons] at apart ⊢
    refine ⟨fun c mem => ?_, ih apart.2⟩
    have : ∃ c' ∈ l, c'.1 = c.1 := by
      clear ih apart one
      induction rest with
      | nil => cases mem
      | cons one _ ih => rcases List.mem_cons.1 mem with rfl | mem
                         · exact ⟨_, by simp, one.1⟩
                         · obtain ⟨x, y, z⟩ := ih mem; exact ⟨x, by simp [y], z⟩
    obtain ⟨c', mem', e⟩ := this
    rw [← one.1, ← e]; exact apart.1 c' mem'

/-- What stands under `k` in an object, by its entries in whatever order. -/
theorem entry_found {m : TreeMap.Raw String Json} (wf : m.WF) {l : List (String × Json)} (its : l.Perm m.toList) (k : String) :
    m[k]? = (l.find? (·.1 = k)).map (·.2) := by
  cases f : l.find? (·.1 = k) with
  | some a =>
    have e : a.1 = k := by simpa using List.find?_some f
    have : (k, a.2) ∈ m.toList := by rw [← e]; exact its.mem_iff.1 (List.mem_of_find?_eq_some f)
    exact (TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf).1 this
  | none =>
    cases g : m[k]? with
    | none => rfl
    | some j =>
      have := (TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf).2 g
      have := List.find?_eq_none.1 f (k, j) (its.mem_iff.2 this)
      simp at this

/-- **Every value is read as it was written,** whatever its layout. -/
theorem value_read : ∀ d, Reads d
  | 0 => fun _ _ h => h.elim
  | d + 1 => by
    have each := value_read d
    intro j t says r after n fuel
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have here := begins_ws (says_begins says) r
    rw [value, here]
    cases j with
    | null => subst says; exact ⟨.null, by simp [word], rfl⟩
    | bool b =>
      cases b with
      | true => subst says; exact ⟨.bool true, by simp [word], rfl⟩
      | false => subst says; exact ⟨.bool false, by simp [word], rfl⟩
    | num k =>
      obtain ⟨k, rfl, rfl⟩ := says
      obtain ⟨c, u, e, digit, reads⟩ := number_read k r after
      obtain ⟨_, _, _, a, b, c1, c2, c3, c4⟩ := digit_plain digit
      exact ⟨_, by rw [e]; simp only [a, b, c1, c2, c3, c4, digit, ite_false, ite_true, reads], rfl⟩
    | str s =>
      subst says
      have := quoted_read s r
      refine ⟨.str s, ?_, rfl⟩
      simp only [quoted, List.cons_append, List.append_assoc, List.nil_append]
      simp [this]
    | arr a =>
      obtain ⟨u, between, rfl⟩ := says
      have fuel : 2 * (u ++ ']' :: r).length + 1 < n := by simp only [List.cons_append, List.append_assoc, List.length_cons, List.nil_append] at fuel ⊢; omega
      obtain ⟨l', e, like⟩ := elements_read each between r n true (u ++ ']' :: r)
        (by generalize a.toList = l at between
            cases between with
            | none => simp [another, ws_here (show isSpace ']' = false by decide)]
            | one h => obtain ⟨c, x, rfl, s, o, _⟩ := says_begins h; simp [another, ws_here s, o]
            | more h _ _ => obtain ⟨c, x, rfl, s, o, _⟩ := says_begins h; simp [another, ws_here s, o]) fuel
      refine ⟨.arr l'.toArray, ?_, ⟨l'.toArray, rfl, by simpa using like⟩⟩
      simp only [List.cons_append, List.append_assoc, List.nil_append, ite_true, e, Option.map_some]
    | obj m =>
      obtain ⟨wf, l, u, its, between, rfl⟩ := says
      have fuel : 2 * (u ++ '}' :: r).length + 1 < n := by simp only [List.cons_append, List.append_assoc, List.length_cons, List.nil_append] at fuel ⊢; omega
      have apart : l.Pairwise fun a b => a.1 ≠ b.1 :=
        its.symm.pairwise ((TreeMap.Raw.distinct_keys_toList wf).imp fun h e => h (LawfulEqCmp.compare_eq_iff_eq.2 e)) fun h e => h e.symm
      obtain ⟨l', e, like⟩ := entries_read each between r n true (u ++ '}' :: r) [] apart (by simp)
        (by cases between with
            | none => simp [another, ws_here (show isSpace '}' = false by decide)]
            | one h => obtain ⟨c, x, rfl, s, _, o⟩ := entry_begins h; simp [another, ws_here s, o]
            | more h _ _ => obtain ⟨c, x, rfl, s, _, o⟩ := entry_begins h; simp [another, ws_here s, o]) fuel
      refine ⟨.obj (inserted l'), ?_, ⟨inserted l', rfl, inserted_wf l', fun k => ?_⟩⟩
      · have : ('{' : Char) ≠ '[' := by decide
        simp only [List.cons_append, List.append_assoc, List.nil_append, this, ite_true, ite_false, e, Option.map_some]
      · rw [entry_found wf its, show (inserted l')[k]? = _ from inserted_get k l' ∅ .emptyc (keyed_apart like apart)]
        rcases keyed_find like k with ⟨a, b⟩ | ⟨a, b, x, y, z⟩
        · rw [a, b]; exact .inl ⟨rfl, by simp⟩
        · rw [x, y]; exact .inr ⟨_, _, rfl, rfl, z⟩

/-- **A text is read as what it was written of.** -/
theorem parse_read {d : Nat} {j : Json} {t : List Char} (h : Says d j t) : ∃ j', parse t = some j' ∧ Alike d j j' := by
  obtain ⟨j', e, like⟩ := value_read d j t h [] (.inl rfl) (2 * t.length + 1) (by simp)
  exact ⟨j', by rw [List.append_nil] at e; simp [parse, e, ws], like⟩

/-! ## Both together: the setup itself stands for its text -/

/-- What `of` finds under `k` is alike. -/
theorem alike_under {d : Nat} {m m' : TreeMap.Raw String Json}
    (h : ∀ k : String, (m[k]? = none ∧ m'[k]? = none) ∨ ∃ a b, m[k]? = some a ∧ m'[k]? = some b ∧ Alike d a b) (k : String) :
    ((Json.obj m).getObjValD k = .null ∧ (Json.obj m').getObjValD k = .null) ∨ Alike d ((Json.obj m).getObjValD k) ((Json.obj m').getObjValD k) := by
  have is : ∀ m : TreeMap.Raw String Json, (Json.obj m).getObjValD k = (m[k]?).getD .null := by
    intro m
    show ((match m.get? k with | some v => pure v | none => throw _ : Except String Json)).toOption.getD .null = _
    rw [show m.get? k = m[k]? from rfl]; cases m[k]? <;> rfl
  rw [is, is]
  rcases h k with ⟨a, b⟩ | ⟨_, _, a, b, c⟩
  · exact .inl ⟨by rw [a]; rfl, by rw [b]; rfl⟩
  · exact .inr (by rw [a, b]; exact c)

/-- Alike values, of which no object is asked for its tree, are one. -/
theorem alike_flat : ∀ {d : Nat} {j j' : Json}, Alike d j j' → (∀ m, j ≠ .obj m) → (∀ a, j ≠ .arr a) → j' = j
  | 0, _, _, h, _, _ => h.elim
  | _ + 1, .null, _, h, _, _ => h
  | _ + 1, .bool _, _, h, _, _ => h
  | _ + 1, .num _, _, h, _, _ => h
  | _ + 1, .str _, _, h, _, _ => h
  | _ + 1, .arr a, _, _, _, x => absurd rfl (x a)
  | _ + 1, .obj m, _, _, x, _ => absurd rfl (x m)

/-- An array is read by what each of its elements is read as. -/
theorem alike_array {α : Type} [ToJson α] [FromJson α] {d : Nat} {a : Array α} {j : Json}
    (each : ∀ (d : Nat) (x : α) (j : Json), x ∈ a → Alike d (toJson x) j → fromJson? j = Except.ok x) (h : Alike d (toJson a) j) : fromJson? j = Except.ok a := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    obtain ⟨b, rfl, likes⟩ := h
    show b.mapM fromJson? = _
    rw [Array.mapM_eq_mapM_toList]
    have : ∀ (l : List α) (m : List Json), (∀ x ∈ l, x ∈ a) → Each (Alike d) (l.map toJson) m → m.mapM (fromJson? (α := α)) = Except.ok l := by
      intro l
      induction l with
      | nil => intro m _ h; cases h; rfl
      | cons x l ih =>
        intro m mem h
        cases h with
        | cons one rest => rw [List.mapM_cons, each d x _ (mem x (by simp)) one, ih _ (fun y h => mem y (by simp [h])) rest]; rfl
    rw [this a.toList b.toList (by simp) (by simpa [Array.toList_map] using likes)]
    rfl

theorem alike_path {d : Nat} {p : System.FilePath} {j : Json} (h : Alike d (toJson p) j) : fromJson? j = Except.ok p := by
  have : j = .str p.toString := alike_flat h (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
  rw [this]; rfl

theorem alike_artifacts {d : Nat} {arts : ImportArtifacts} {j : Json} (h : Alike d (toJson arts) j) : fromJson? j = Except.ok arts := by
  show ImportArtifacts.ofArrays <$> fromJson? j = _
  rw [alike_array (a := arts.toArrays) (fun _ _ _ _ h => alike_array (fun _ _ _ _ h => alike_path h) h) h]; rfl

theorem alike_value {d : Nat} {v : LeanOptionValue} {j : Json} (h : Alike d (toJson v) j) : fromJson? j = Except.ok v := by
  have : j = toJson v := by cases v <;> exact alike_flat h (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
  rw [this, value_back]

/-- [`reads_all`], of entries that are alike: each is one of a name of `of`, with a value that's read as that one's. -/
theorem reads_alike {α : Type} [FromJson α] (of : Map α) (back : ∀ (n : Name) (v : α), of[n]? = some v → ReadsBack n) :
    ∀ (l : List (String × Json)), (∀ kj ∈ l, ∃ (n : Name) (v : α), of[n]? = some v ∧ kj.1 = n.toString ∧ fromJson? kj.2 = Except.ok v) → ∀ (m : Map α),
      ∃ m', l.foldlM (fun m kj => reads m kj.1 kj.2) m = Except.ok m' ∧
        ∀ n : Name, ((∃ j, (n.toString, j) ∈ l) → of[n]? ≠ none → m'[n]? = of[n]?) ∧ ((∀ j, (n.toString, j) ∉ l) ∨ of[n]? = none → m'[n]? = m[n]?) := by
  intro l
  induction l with
  | nil => intro _ m; exact ⟨m, rfl, fun n => by simp⟩
  | cons kj l ih =>
    intro its m
    obtain ⟨n, v, there, name, value⟩ := its kj (by simp)
    obtain ⟨k, j⟩ := kj
    simp only at name value
    subst name
    obtain ⟨m', e, get⟩ := ih (fun kj h => its kj (List.mem_cons_of_mem _ h)) (m.insert n v)
    refine ⟨m', by simp [List.foldlM, reads_one (back n v there) value, e, bind, Except.bind], fun n' => ?_⟩
    have put : (m.insert n v)[n']? = if n = n' then some v else m[n']? := by
      rw [TreeMap.getElem?_insert]; simp only [LawfulEqCmp.compare_eq_iff_eq]
    have one : of[n']? ≠ none → n'.toString = n.toString → n = n' := fun c e => by
      obtain ⟨v', h'⟩ := Option.ne_none_iff_exists'.1 c
      exact text_tells (back n v there) (back n' v' h') e.symm
    constructor
    · rintro ⟨j', mem⟩ c
      by_cases again : ∃ j, (n'.toString, j) ∈ l
      · exact (get n').1 again c
      · rcases List.mem_cons.1 mem with e | mem
        · have same := one c (Prod.mk.inj e).1
          rw [(get n').2 (.inl fun j h => again ⟨j, h⟩), put]; simp only [same, ite_true]; rw [← same, there]
        · exact absurd ⟨j', mem⟩ again
    · intro c
      have other : n ≠ n' := by
        rintro rfl
        rcases c with c | c
        · exact c _ (List.mem_cons_self ..)
        · simp [there] at c
      rw [(get n').2 (c.imp_left fun c j h => c j (List.mem_cons_of_mem _ h)), put]; simp only [other, ite_false]

/-- **Theorem.** A map whose names read back, and whose values do, says the same of every name once its text was read. -/
theorem alike_map {α : Type} [ToJson α] [FromJson α] {d : Nat} (m : Map α) {j : Json}
    (back : ∀ (n : Name) (v : α), m[n]? = some v → ReadsBack n ∧ ∀ (d : Nat) (j : Json), Alike d (toJson v) j → fromJson? j = Except.ok v)
    (h : Alike d (NameMap.toJson m) j) : ∃ m' : Map α, NameMap.fromJson? j = Except.ok m' ∧ TreeMap.Equiv m' m := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    have wrote : NameMap.toJson m = Json.obj (written m.toList ∅) := by
      show Json.obj (TreeMap.foldl (fun n k v => n.insert k.toString (toJson v)) ∅ (m : Map α)) = _
      rw [TreeMap.foldl_eq_foldl_toList]; rfl
    rw [wrote] at h
    obtain ⟨o, rfl, wf', same⟩ := h
    have wf : (written (α := α) m.toList ∅).WF := written_wf _ .emptyc
    have names : ∀ kv ∈ m.toList, ReadsBack kv.1 := fun kv h => (back kv.1 kv.2 (TreeMap.mem_toList_iff_getElem?_eq_some.1 h)).1
    have apart : m.toList.Pairwise fun a b => a.1 ≠ b.1 :=
      TreeMap.distinct_keys_toList.imp fun h e => h (LawfulEqCmp.compare_eq_iff_eq.2 e)
    have entry : ∀ (k : String) (j : Json), (written (α := α) m.toList ∅)[k]? = some j ↔ ∃ (n : Name) (v : α), m[n]? = some v ∧ n.toString = k ∧ toJson v = j := by
      intro k j
      rw [written_get _ apart names k .emptyc]
      simp only [TreeMap.Raw.getElem?_emptyc, reduceCtorEq, and_false, or_false]
      constructor
      · rintro ⟨⟨n, v⟩, h, a, b⟩; exact ⟨n, v, TreeMap.mem_toList_iff_getElem?_eq_some.1 h, a, b⟩
      · rintro ⟨n, v, h, a, b⟩; exact ⟨(n, v), TreeMap.mem_toList_iff_getElem?_eq_some.2 h, a, b⟩
    have its : ∀ kj ∈ o.toList, ∃ (n : Name) (v : α), m[n]? = some v ∧ kj.1 = n.toString ∧ fromJson? kj.2 = Except.ok v := by
      intro kj mem
      have there := (TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf').1 mem
      rcases same kj.1 with ⟨_, none⟩ | ⟨a, b, x, y, z⟩
      · rw [there] at none; cases none
      · rw [there] at y; cases y
        obtain ⟨n, v, h, name, e⟩ := (entry _ _).1 x
        exact ⟨n, v, h, name.symm, (back n v h).2 d kj.2 (e ▸ z)⟩
    obtain ⟨m', e, get⟩ := reads_alike m (fun n v h => (back n v h).1) o.toList its ∅
    refine ⟨m', ?_, TreeMap.Equiv.of_forall_constGet?_eq fun n => ?_⟩
    · show TreeMap.Raw.foldlM (fun m k v => reads m k v) ∅ o = _
      rw [TreeMap.Raw.foldlM_eq_foldlM_toList]; exact e
    · show m'[n]? = m[n]?
      cases c : m[n]? with
      | none => rw [(get n).2 (.inr c)]; simp
      | some v =>
        have there := (entry n.toString (toJson v)).2 ⟨n, v, c, rfl, rfl⟩
        rcases same n.toString with ⟨none, _⟩ | ⟨a, b, _, y, _⟩
        · rw [there] at none; cases none
        · rw [(get n).1 ⟨b, (TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf').2 y⟩ (by simp [c]), c]

theorem alike_name {d : Nat} {n : Name} {j : Json} (back : ReadsBack n) (h : Alike d (toJson n) j) : fromJson? j = Except.ok n := by
  have : j = .str n.toString := alike_flat h (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
  rw [this]
  show Name.fromJson? _ = _
  unfold Name.fromJson?
  rcases back.cases with ⟨x, rfl⟩ | ⟨x, y⟩
  · simp [Json.getStr?, x, bind, Except.bind, pure, Except.pure]
  · simp [Json.getStr?, x, y, back.not_anonymous x, bind, Except.bind, pure, Except.pure]

theorem alike_null {d : Nat} {j : Json} (h : Alike d .null j) : j = .null := alike_flat h (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)

/-- A plugin of which only the file is given, as each of Lake's. -/
theorem alike_plugin {d : Nat} {p : Plugin} {j : Json} (only : p.initFn? = none) (h : Alike d (toJson p) j) : fromJson? j = Except.ok p := by
  obtain ⟨path, init⟩ := p
  subst only
  have e : toJson (⟨path, none⟩ : Plugin) = Json.mkObj [("path", toJson path)] := rfl
  rw [e] at h
  cases d with
  | zero => exact h.elim
  | succ d =>
    obtain ⟨m, rfl, _, same⟩ := h
    have is : (Json.obj (TreeMap.Raw.ofList [("path", toJson path)] compare)).getObjValD "path" = toJson path := under [("path", toJson path)] _ _ (by simp) (by simp)
    have a : fromJson? ((Json.obj m).getObjValD "path") = Except.ok path := by
      rcases alike_under same "path" with ⟨x, _⟩ | x
      · rw [is] at x; cases x
      · rw [is] at x; exact alike_path x
    have b : (Json.obj m).getObjValD "initFn" = .null := by
      have none : (Json.obj (TreeMap.Raw.ofList [("path", toJson path)] compare)).getObjValD "initFn" = .null := under_none _ _ (by simp)
      rcases alike_under same "initFn" with ⟨_, x⟩ | x
      · exact x
      · rw [none] at x; exact alike_null x
    show Plugin.fromJson? _ = _
    unfold Plugin.fromJson?
    simp only [Json.getObjValAs?, a, b]
    rfl

/-- The number of the slean that wrote a file, as the file's first property. -/
def numbered : Option String → List (String × Json)
  | none => []
  | some number => [("slean", .str number)]

/-- The fields of a setup in a file: that number, if it's there, and then as `instToJsonModuleSetup` has them. -/
def fields (number : Option String) (s : ModuleSetup) : List (String × Json) :=
  numbered number ++ [[("name", toJson s.name)], Json.opt "package" s.package?, [("isModule", toJson s.isModule)], Json.opt "imports" s.imports?,
    [("importArts", toJson s.importArts)], [("dynlibs", toJson s.dynlibs)], [("plugins", toJson s.plugins)], [("options", toJson s.options)]].flatten

/-- Without the number that's Lean's own object of the setup. -/
theorem fields_are (s : ModuleSetup) : toJson s = Json.mkObj (fields none s) := rfl

/-- `made::signed` of a text that begins with `{`, and has no number yet: slean's as the first property. -/
def signed (number : String) (rest : List Char) : List Char :=
  '{' :: (quoted "slean" ++ ':' :: ' ' :: quoted number ++ ',' :: '\n' :: ' ' :: rest)

/-- One entry more, under a key that none of `l` has: the object has that, and those of `l` as they were. -/
theorem one_more (a : String × Json) (l : List (String × Json)) (apart : (a :: l).Pairwise fun a b => ¬ compare a.1 b.1 = .eq) :
    (a :: (TreeMap.Raw.ofList l compare).toList).Perm (TreeMap.Raw.ofList (a :: l) compare).toList := by
  have wf : ∀ l : List (String × Json), (TreeMap.Raw.ofList l compare).WF := fun _ => .ofList
  have nodup : ∀ l : List (String × Json), (TreeMap.Raw.ofList l compare).toList.Nodup := fun l =>
    (TreeMap.Raw.distinct_keys_toList (wf l)).imp fun h e => h (by rw [e]; exact ReflCmp.compare_self)
  have mem : ∀ (l : List (String × Json)), (l.Pairwise fun a b => ¬ compare a.1 b.1 = .eq) → ∀ x, x ∈ (TreeMap.Raw.ofList l compare).toList ↔ x ∈ l := by
    intro l apart ⟨k, j⟩
    rw [TreeMap.Raw.mem_toList_iff_getElem?_eq_some (wf l)]
    constructor
    · intro h
      cases c : (l.map (·.1)).contains k with
      | false => rw [TreeMap.Raw.getElem?_ofList_of_contains_eq_false c] at h; cases h
      | true =>
        obtain ⟨⟨k', j'⟩, m, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 c)
        simp only at e; subst e
        rw [TreeMap.Raw.getElem?_ofList_of_mem ReflCmp.compare_self apart m] at h
        cases h; exact m
    · exact TreeMap.Raw.getElem?_ofList_of_mem ReflCmp.compare_self apart
  have new : a ∉ (TreeMap.Raw.ofList l compare).toList := fun h =>
    (List.pairwise_cons.1 apart).1 a ((mem l (List.pairwise_cons.1 apart).2 a).1 h) ReflCmp.compare_self
  refine (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨new, nodup l⟩) (nodup _)).2 fun x => ?_
  rw [List.mem_cons, mem l (List.pairwise_cons.1 apart).2, mem _ apart, List.mem_cons]

theorem fields_apart (number : Option String) (s : ModuleSetup) : (fields number s).Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
  obtain ⟨name, package, isModule, imports, below, dynlibs, plugins, options⟩ := s
  simp only [LawfulEqCmp.compare_eq_iff_eq]
  cases number <;> cases package <;> cases imports <;> simp [fields, numbered, Json.opt]

/-- The text that `lean` finds in a file, slean's number with it, says the setup's fields and the number. -/
theorem signed_says {d : Nat} {number : String} {s : ModuleSetup} {rest : List Char} (says : Says (d + 1) (toJson s) ('{' :: rest)) (d_pos : 0 < d) :
    Says (d + 1) (.mkObj (fields (some number) s)) (signed number rest) := by
  rw [fields_are s] at says
  obtain ⟨_, l, u, its, between, e⟩ := says
  cases e
  have is : fields (some number) s = ("slean", .str number) :: fields none s := rfl
  refine ⟨.ofList, ("slean", .str number) :: l, (quoted "slean" ++ ':' :: ' ' :: quoted number) ++ ',' :: (['\n', ' '] ++ u), ?_, ?_, by simp [signed]⟩
  · rw [is]; exact (its.cons _).trans (one_more _ _ (is ▸ fields_apart _ s))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt d_pos)
    have first : Entry (Says (d + 1)) ("slean", .str number) (quoted "slean" ++ ':' :: ' ' :: quoted number) := ⟨[' '], _, by simp [isSpace], rfl, rfl⟩
    cases l with
    | nil => have := its.symm.subset (show ("name", toJson s.name) ∈ _ from ?_); · cases this
             rw [TreeMap.Raw.mem_toList_iff_getElem?_eq_some .ofList]
             exact TreeMap.Raw.getElem?_ofList_of_mem ReflCmp.compare_self (fields_apart none s) (by simp [fields, numbered])
    | cons b l => exact .more first (by simp [isSpace]) between

/-- **Theorem.** A setup of which Lake has asked that ([`Plain`]) is what `lean` reads from any text that says it, with the number of a slean or without one: every field is the same, and each of
the two maps says the same of every name. -/
theorem text_is_setup {d : Nat} {number : Option String} {s : ModuleSetup} {t : List Char} (plain : Plain s) (says : Says d (.mkObj (fields number s)) t) :
    ∃ (j : Json) (s' : ModuleSetup), parse t = some j ∧ fromJson? j = Except.ok s' ∧ Same s' s := by
  obtain ⟨j, e, like⟩ := parse_read says
  obtain ⟨name, package, isModule, imports, below, dynlibs, plugins, ⟨options⟩⟩ := s
  obtain ⟨hn, hi, hb, hp, ho⟩ := plain
  simp only at hn hi hb hp ho
  subst hi
  let all : List (String × Json) := numbered number ++ [[("name", toJson name)], Json.opt "package" package, [("isModule", toJson isModule)],
    [("importArts", NameMap.toJson below)], [("dynlibs", toJson dynlibs)], [("plugins", toJson plugins)], [("options", NameMap.toJson options)]].flatten
  have apart : all.Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
    simp only [LawfulEqCmp.compare_eq_iff_eq]
    cases number <;> cases package <;> simp [all, numbered, Json.opt]
  cases d with
  | zero => exact like.elim
  | succ d =>
    have like : Alike (d + 1) (Json.obj (TreeMap.Raw.ofList all compare)) j := like
    obtain ⟨m, rfl, _, same⟩ := like
    have same : ∀ k : String, ((TreeMap.Raw.ofList all compare)[k]? = none ∧ m[k]? = none) ∨
      ∃ a b, (TreeMap.Raw.ofList all compare)[k]? = some a ∧ m[k]? = some b ∧ Alike d a b := same
    -- what stands under a key that's there, and under one that isn't
    have at_ : ∀ k v, (k, v) ∈ all → v ≠ .null → Alike d v ((Json.obj m).getObjValD k) := fun k v mem some => by
      have is : (Json.obj (TreeMap.Raw.ofList all compare)).getObjValD k = v := under all k v apart mem
      rcases alike_under same k with ⟨x, _⟩ | x
      · exact absurd (is ▸ x) some
      · rw [is] at x; exact x
    have not_there : ∀ k, (all.map (·.1)).contains k = false → (Json.obj m).getObjValD k = .null := fun k no => by
      have is : (Json.obj (TreeMap.Raw.ofList all compare)).getObjValD k = .null := under_none all k no
      rcases alike_under same k with ⟨_, x⟩ | x
      · exact x
      · rw [is] at x; exact alike_null x
    have g1 : fromJson? ((Json.obj m).getObjValD "name") = Except.ok name := alike_name hn (at_ "name" _ (by simp [all]) (by rintro ⟨⟩))
    have g2 : (fromJson? ((Json.obj m).getObjValD "package") : Except String (Option PkgId)) = Except.ok package := by
      cases package with
      | none => rw [not_there "package" (by cases number <;> simp [all, numbered, Json.opt])]; rfl
      | some p =>
        have : (Json.obj m).getObjValD "package" = .str p := alike_flat (at_ "package" (toJson p) (by simp [all, Json.opt]) (by rintro ⟨⟩)) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
        rw [this]; rfl
    have g3 : fromJson? ((Json.obj m).getObjValD "isModule") = Except.ok isModule := by
      have : (Json.obj m).getObjValD "isModule" = .bool isModule := alike_flat (at_ "isModule" (toJson isModule) (by simp [all]) (by rintro ⟨⟩)) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
      rw [this]; rfl
    have g4 : (fromJson? ((Json.obj m).getObjValD "imports") : Except String (Option (Array Import))) = Except.ok none := by
      rw [not_there "imports" (by cases number <;> cases package <;> simp [all, numbered, Json.opt])]; rfl
    obtain ⟨below', eb, sb⟩ := alike_map (α := ImportArtifacts) below (fun n v c => ⟨hb n v c, fun _ _ h => alike_artifacts h⟩)
      (at_ "importArts" (NameMap.toJson below) (by simp [all]) (by rintro ⟨⟩))
    obtain ⟨options', eo, so⟩ := alike_map (α := LeanOptionValue) options (fun n v c => ⟨ho n v c, fun _ _ h => alike_value h⟩)
      (at_ "options" (NameMap.toJson options) (by simp [all]) (by rintro ⟨⟩))
    have g5 : (fromJson? ((Json.obj m).getObjValD "importArts") : Except String (NameMap ImportArtifacts)) = Except.ok below' := eb
    have g6 : fromJson? ((Json.obj m).getObjValD "dynlibs") = Except.ok dynlibs :=
      alike_array (fun _ _ _ _ h => alike_path h) (at_ "dynlibs" _ (by simp [all]) (by rintro ⟨⟩))
    have g7 : fromJson? ((Json.obj m).getObjValD "plugins") = Except.ok plugins :=
      alike_array (fun _ p _ mem h => alike_plugin (hp p mem) h) (at_ "plugins" _ (by simp [all]) (by rintro ⟨⟩))
    have g8 : (fromJson? ((Json.obj m).getObjValD "options") : Except String LeanOptions) = Except.ok ⟨options'⟩ := by
      show LeanOptions.mk <$> NameMap.fromJson? _ = _
      rw [eo]; rfl
    refine ⟨_, ⟨name, package, isModule, none, below', dynlibs, plugins, ⟨options'⟩⟩, e, ?_, ⟨rfl, rfl, rfl, rfl, sb, rfl, rfl, so⟩⟩
    show instFromJsonModuleSetup.fromJson _ = _
    unfold instFromJsonModuleSetup.fromJson
    simp only [Json.getObjValAs?, g1, g2, g3, g4, g5, g6, g7, g8]
    rfl

/-- What a run asks of the two maps: what stands under a name, and all of it in its order. So the two setups are one to it. -/
theorem same_answers {a b : ModuleSetup} (h : Same a b) :
    (∀ n : Name, (show Map ImportArtifacts from a.importArts)[n]? = (show Map ImportArtifacts from b.importArts)[n]?) ∧
    a.options.toOptions = b.options.toOptions := by
  constructor
  · intro n; exact h.below.getElem?_eq
  · unfold LeanOptions.toOptions
    exact congrArg (fun x : Id Options => x.run) (TreeMap.Equiv.forIn_eq (m := Id) h.options)

/-! ## Controls: names of which the text says another one, or none -/

/-- Whether Lean reads the name `n` from its text as it is. -/
def reads_back (n : Name) : Bool := if n.toString == "[anonymous]" then n == .anonymous else n.toString.toName == n

-- two modules of the workspace's that are one in the text: a setup with the second one is read as one with the first
#guard !reads_back (.str (.str .anonymous "a.b") "_inaccessible") && Name.toString (.str (.str .anonymous "a.b") "_inaccessible") == Name.toString `a.b._inaccessible
-- names that `lean` refuses
#guard !reads_back (.str `Odd "a»b") && !reads_back (.str .anonymous "#a")
-- and those that it reads
#guard [`Mathlib.Order.Basic, .anonymous, .str `A "a b", .str `A "b.c", .str `A "", .num `a 3, .str .anonymous "[anonymous]"].all reads_back

end SetupInMemory

#print axioms SetupInMemory.text_is_setup
#print axioms SetupInMemory.same_answers
#print axioms SetupInMemory.signed_says
