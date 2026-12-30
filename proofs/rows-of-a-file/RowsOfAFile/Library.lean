import RowsOfAFile.Renumbered

/-!
# In which order the rows are numbered

`of_library` of `order.rs`: which rows it begins with, one after the other, and where a group ends. What's proved goes by two things alone: which groups there are, and that each row is among these that a constant, an official file or a module names.
-/

namespace RowsOfAFile

open Out

/-- `order.number(rows, At(table, row))?`, or `order.end(group)`. -/
inductive Does where
  | number (s : Spot)
  | ends (group : Nat)

/-- One after the other, with `fuel` rounds at the most for each row that's begun with. -/
def follow (p : Raw) (fuel : Nat) : Order → List Ending → List Does → Option (Out (Order × List Ending))
  | o, es, [] => some (ok (o, es))
  | o, es, .number s :: l => match visitLoop p fuel o [(false, s)] with
    | some (ok o) => follow p fuel o es l
    | some no => some no
    | some panics => some panics
    | none => none
  | o, es, .ends g :: l => follow p fuel o (es ++ [⟨g, fun t => (o.old t).length⟩]) l

/-- Which groups end. -/
def groupsOf (l : List Does) : List Nat := l.filterMap fun
  | .ends g => some g
  | .number _ => none

theorem follow_enough {p : Raw} {n m : Nat} (h : n ≤ m) {o : Order} {es : List Ending} {l : List Does} {x : Out (Order × List Ending)} (e : follow p n o es l = some x) : follow p m o es l = some x := by
  induction l generalizing o es with
  | nil => exact e
  | cons a l ih =>
    cases a with
    | ends g => exact ih e
    | number s =>
      rw [follow] at e ⊢
      cases h1 : visitLoop p n o [(false, s)] with
      | none => rw [h1] at e; cases e
      | some y =>
        have h2 := visitLoop_enough h1 (m - n)
        rw [Nat.add_sub_cancel' h] at h2
        rw [h2]
        rw [h1] at e
        cases y with
        | ok o' => exact ih e
        | no => exact e
        | panics => exact e

/-- What an ending says is how many rows each table had then: no fewer than before (`o`), no more than now (`o'`). -/
structure Between (o o' : Order) (l : List Ending) : Prop where
  up : l.Pairwise fun a b => ∀ t, a.ends t ≤ b.ends t
  low : ∀ e ∈ l, ∀ t, (o.old t).length ≤ e.ends t
  high : ∀ e ∈ l, ∀ t, e.ends t ≤ (o'.old t).length

theorem Order.Before.length {o o' : Order} (h : o.Before o') (t : Nat) : (o.old t).length ≤ (o'.old t).length := (h t).length_le

/-- **Whatever the order is, that comes to an end, and never panics:** with an error where some row can't be read, or else with a number for each row that's begun with, and with the groups in their order. -/
theorem follow_ok {p : Raw} (h : p.Checked) (l : List Does) (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) (o : Order) (es : List Ending) (g : o.Good p) :
    ∃ n x, follow p n o es l = some x ∧ (x = no ∨ ∃ o' more, x = ok (o', es ++ more) ∧ o'.Good p ∧ o.Before o' ∧ (∀ s, .number s ∈ l → (o'.new s).isSome) ∧ more.map Ending.group = groupsOf l ∧ Between o o' more ∧
      ∀ g, l.getLast? = some (.ends g) → ∃ e, more.getLast? = some e ∧ ∀ t, e.ends t = (o'.old t).length) := by
  induction l generalizing o es with
  | nil => exact ⟨0, _, rfl, .inr ⟨o, [], by simp, g, .refl o, by simp, rfl, ⟨.nil, by simp, by simp⟩, by simp⟩⟩
  | cons a l ih =>
    cases a with
    | number s =>
      obtain ⟨n, x, e, k⟩ := number_ok h (there s (List.mem_cons_self ..)) g
      rcases k with rfl | ⟨o1, rfl, g1, b1, k1⟩
      · exact ⟨n, no, by rw [follow, e], .inl rfl⟩
      · obtain ⟨m, x, e2, k2⟩ := ih (fun s hs => there s (List.mem_cons_of_mem _ hs)) o1 es g1
        refine ⟨n + m, x, ?_, ?_⟩
        · rw [follow, visitLoop_enough e m]
          exact follow_enough (by omega) e2
        · rcases k2 with rfl | ⟨o2, more, rfl, g2, b2, k2, gr, bt, last⟩
          · exact .inl rfl
          · refine .inr ⟨o2, more, rfl, g2, b1.trans b2, fun q hq => ?_, gr, ⟨bt.up, fun e he t => Nat.le_trans (b1.length t) (bt.low e he t), bt.high⟩, fun g hg => ?_⟩
            · rcases List.mem_cons.mp hq with c | c
              · cases c
                obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp k1
                rw [b2.keeps g1 g2 hi]; rfl
              · exact k2 q c
            · cases l with
              | nil => simp at hg
              | cons => exact last g (by rw [List.getLast?_cons_cons] at hg; exact hg)
    | ends gr' =>
      obtain ⟨m, x, e2, k2⟩ := ih (fun s hs => there s (List.mem_cons_of_mem _ hs)) o (es ++ [⟨gr', fun t => (o.old t).length⟩]) g
      refine ⟨m, x, e2, ?_⟩
      rcases k2 with rfl | ⟨o2, more, rfl, g2, b2, k2, gr, bt, last⟩
      · exact .inl rfl
      · refine .inr ⟨o2, ⟨gr', fun t => (o.old t).length⟩ :: more, by simp, g2, b2, fun q hq => ?_, by simp [groupsOf, gr], ⟨.cons (fun e he t => bt.low e he t) bt.up, fun e he t => ?_, fun e he t => ?_⟩, fun g hg => ?_⟩
        · rcases List.mem_cons.mp hq with c | c
          · cases c
          · exact k2 q c
        · rcases List.mem_cons.mp he with c | c
          · subst c; exact Nat.le_refl _
          · exact bt.low e c t
        · rcases List.mem_cons.mp he with c | c
          · subst c; exact b2.length t
          · exact bt.high e c t
        · cases l with
          | nil =>
            rcases k : more with _ | ⟨e, l'⟩
            · refine ⟨_, rfl, fun t => ?_⟩
              -- (nothing was done behind it)
              have : follow p m o (es ++ [⟨gr', fun t => (o.old t).length⟩]) [] = some (ok (o, es ++ [⟨gr', fun t => (o.old t).length⟩])) := by rw [follow]
              rw [this] at e2
              simp only [Option.some.injEq, Out.ok.injEq, Prod.mk.injEq] at e2
              rw [e2.1]; rfl
            · rw [k] at gr; simp [groupsOf] at gr
          | cons a l =>
            obtain ⟨e, h1, h2⟩ := last g (by rw [List.getLast?_cons_cons] at hg; exact hg)
            cases more with
            | nil => simp at h1
            | cons b more => exact ⟨e, by rw [List.getLast?_cons_cons]; exact h1, h2⟩

/-! ### What each group has -/

/-- What `Order::number` comes to, with as many rounds as it took. -/
theorem number_comes_to {p : Raw} (h : p.Checked) {n : Nat} {o o' : Order} {s : Spot} (there : s.2 < p.count s.1) (g : o.Good p) (e : visitLoop p n o [(false, s)] = some (ok o')) : o'.Good p ∧ o.Before o' ∧ (o'.new s).isSome := by
  obtain ⟨m, x, e', k⟩ := number_ok h there g
  have h1 := visitLoop_enough e m
  have h2 := visitLoop_enough e' n
  rw [Nat.add_comm, h1] at h2
  cases h2
  rcases k with k | ⟨_, k, r⟩ <;> cases k
  exact r

theorem follow_append {p : Raw} {n : Nat} {a b : List Does} {o o' : Order} {es es' : List Ending} (h : follow p n o es (a ++ b) = some (ok (o', es'))) : ∃ m ms, follow p n o es a = some (ok (m, ms)) ∧ follow p n m ms b = some (ok (o', es')) := by
  induction a generalizing o es with
  | nil => exact ⟨o, es, rfl, h⟩
  | cons x a ih =>
    cases x with
    | ends g => exact ih h
    | number s =>
      rw [List.cons_append, follow] at h
      rw [follow]
      cases k : visitLoop p n o [(false, s)] with
      | none => rw [k] at h; cases h
      | some y =>
        rw [k] at h
        cases y with
        | ok o1 => exact ih h
        | no => cases h
        | panics => cases h

/-- What it all comes to, as in `follow_ok`, where so many rounds were enough. -/
theorem follow_is {p : Raw} (h : p.Checked) {n : Nat} {l : List Does} (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) {o o' : Order} {es es' : List Ending} (g : o.Good p) (e : follow p n o es l = some (ok (o', es'))) :
    o'.Good p ∧ o.Before o' ∧ (∀ s, .number s ∈ l → (o'.new s).isSome) ∧ ∃ more, es' = es ++ more := by
  obtain ⟨m, x, e', k⟩ := follow_ok h l there o es g
  have h1 := follow_enough (Nat.le_max_left n m) e
  have h2 := follow_enough (Nat.le_max_right n m) e'
  rw [h1] at h2; cases h2
  rcases k with k | ⟨_, more, k, g', b, all, -⟩ <;> cases k
  exact ⟨g', b, all, more, rfl⟩

/-- **A group ends with all that was begun before its end,** and with all that hangs from that. -/
theorem group_has {p : Raw} (h : p.Checked) {n g : Nat} {a b : List Does} (there : ∀ s, .number s ∈ a ++ .ends g :: b → s.2 < p.count s.1) {o : Order} {ends : List Ending} (e : follow p n .none_ [] (a ++ .ends g :: b) = some (ok (o, ends))) :
    ∃ x ∈ ends, x.group = g ∧ ∀ s, .number s ∈ a → ∃ i, o.new s = some i ∧ i < x.ends s.1 := by
  obtain ⟨m, ms, e1, e2⟩ := follow_append e
  obtain ⟨g1, -, all, -⟩ := follow_is h (fun s hs => there s (List.mem_append_left _ hs)) (Order.none_good p) e1
  rw [follow] at e2
  obtain ⟨g2, b2, -, more, rfl⟩ := follow_is h (fun s hs => there s (List.mem_append_right _ (List.mem_cons_of_mem _ hs))) g1 e2
  refine ⟨⟨g, fun t => (m.old t).length⟩, by simp, rfl, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (all s hs)
  exact ⟨i, b2.keeps g1 g2 hi, (List.getElem?_eq_some_iff.mp ((g1.fit _ _ _).mp hi)).1⟩

/-- Each ending is what there was at a moment. -/
theorem follow_ends {p : Raw} (h : p.Checked) {n : Nat} {l : List Does} (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) {o o' : Order} {es es' : List Ending} (g : o.Good p) (e : follow p n o es l = some (ok (o', es'))) :
    ∀ x ∈ es', x ∈ es ∨ ∃ m : Order, m.Good p ∧ m.Before o' ∧ ∀ t, x.ends t = (m.old t).length := by
  induction l generalizing o es with
  | nil => cases e; exact fun x hx => .inl hx
  | cons a l ih =>
    have there' : ∀ s, .number s ∈ l → s.2 < p.count s.1 := fun s hs => there s (List.mem_cons_of_mem _ hs)
    cases a with
    | ends g' =>
      rw [follow] at e
      obtain ⟨-, b, -⟩ := follow_is h there' g e
      intro x hx
      rcases ih there' g e x hx with k | k
      · rcases List.mem_append.mp k with k | k
        · exact .inl k
        · rw [List.mem_singleton] at k; subst k
          exact .inr ⟨o, g, b, fun _ => rfl⟩
      · exact .inr k
    | number s =>
      rw [follow] at e
      cases k : visitLoop p n o [(false, s)] with
      | none => rw [k] at e; cases e
      | some y =>
        rw [k] at e
        cases y with
        | ok o1 => exact ih there' (number_comes_to h (there s (List.mem_cons_self ..)) g k).1 e
        | no => cases e
        | panics => cases e

/-- **What a row refers to is in its group, or in one before it:** of each ending, whatever a row before it names is before it, too. -/
theorem each_group_is_whole {p : Raw} (h : p.Checked) {n : Nat} {l : List Does} (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) {o : Order} {ends : List Ending} (e : follow p n .none_ [] l = some (ok (o, ends))) :
    ∀ x ∈ ends, ∀ (t i : Nat) (y : RawRow), (p.renumbered o).row t i = ok y → i < x.ends t → ∀ q ∈ y.refers, q.2 < x.ends q.1 := by
  intro x hx t i y hy hi q hq
  obtain ⟨g, -⟩ := follow_is h there (Order.none_good p) e
  rcases follow_ends h there (Order.none_good p) e x hx with k | ⟨m, gm, bm, len⟩
  · cases k
  · rw [len] at hi ⊢
    obtain ⟨r, z, e1, e2, rfl⟩ := renumbered_from g hy
    -- it had that number then
    have was : m.new (t, r) = some i := by
      rw [gm.fit]
      have at_ := (g.fit t r i).mp e1
      obtain ⟨l', hl⟩ := bm t
      rwa [← hl, List.getElem?_append_left hi] at at_
    obtain ⟨z', e3, parts⟩ := gm.row t r i was
    rw [e2] at e3; cases e3
    rw [refers_renumber] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨k, hk, -⟩ := parts q' hq'
    show o.at_ q' < (m.old q'.1).length
    rw [Order.at_is (bm.keeps gm g hk)]
    exact (List.getElem?_eq_some_iff.mp ((gm.fit _ _ _).mp hk)).1

/-! ## The order -/

/-- What a module's official file says of itself, as far as the order goes by it: the rows of its imports, its entries and its extra names, and of the pairs in its entries (`Rows::entries`) each extension's name and the row of each pair that an import goes through (`!is_by_name`). -/
structure Head where
  level : Nat
  imports : Nat
  entries : Nat
  extra : Nat
  exts : List Nat
  pairs : List Nat

/-- `ModuleRow`, without its constants: `arrays` are its `entries` and its `ir`, those that it has (`!= NONE`). -/
structure Module where
  name : Nat
  imports : Nat
  extra : Nat
  arrays : List Nat
  package : Nat

/-- What `of_library` goes by: the constants, the most used first; the official files' heads; the modules; the entries that are asked for by name, those of the statements' files and those of the code, each in some order; and of the functions that an import comes to (`by_imports`) those that it runs, those that it only makes a closure
of, with their bodies, and the constants of both. -/
structure Lib where
  consts : List Const
  heads : List Head
  modules : List Module
  byName : List Nat
  code : List Nat
  run : List Nat
  named : List Nat
  bodies : List Nat
  asked : List Const

/-- `const_kind::THM`. -/
def THM : Nat := 2

/-- `Order::statement`. -/
def statement (c : Const) : List Does := [.number (0, c.name), .number (9, c.params), .number (4, c.type)] ++ if c.extra = NONE then [] else [.number (8, c.extra)]
/-- `if c.value != NONE { order.number(rows, At(Table::Expr, c.value))? }`. -/
def valueOf (c : Const) : List Does := if c.value = NONE then [] else [.number (4, c.value)]
/-- The same where it's no theorem's. -/
def definitionOf (c : Const) : List Does := if c.kind = THM then [] else valueOf c

/-- `Order::new`: `counts` is how many rows there are. -/
def firstOfAll (count : Nat → Nat) : List Does := ([0, 1, 2, 3].filter fun t => count t > 0).map fun t => .number (t, 0)

/-- What only a module's row names. -/
def ofAModule (m : Module) : List Does := [.number (0, m.name), .number (0, m.package), .number (8, m.imports), .number (9, m.extra)] ++ m.arrays.map fun v => .number (8, v)

/-- **`of_library`.** -/
def ofLibrary (count : Nat → Nat) (l : Lib) : List Does :=
  firstOfAll count ++ (l.heads.flatMap fun h => h.exts.map fun e => .number (0, e)) ++
  ([(0, 0), (1, 2)].flatMap fun g => ((l.heads.filter fun h => h.level = g.2).flatMap fun h => .number (8, h.imports) :: h.pairs.map fun p => .number (8, p)) ++ (if g.2 = 2 then l.run.map (fun e => .number (8, e)) else []) ++ [.ends g.1]) ++
  l.asked.flatMap statement ++ l.consts.flatMap statement ++ [.ends 2] ++
  l.consts.flatMap definitionOf ++ [.ends 3] ++
  l.bodies.map (fun e => .number (8, e)) ++ l.named.map (fun e => .number (8, e)) ++ l.byName.map (fun e => .number (8, e)) ++ ((l.heads.filter fun h => h.level ≤ 2).flatMap fun h => [.number (8, h.imports), .number (9, h.extra)]) ++ [.ends 4] ++
  l.code.map (fun e => .number (8, e)) ++ ((l.heads.filter fun h => ¬h.level ≤ 2).flatMap fun h => [.number (8, h.imports), .number (9, h.extra), .number (8, h.entries)]) ++ [.ends 5] ++
  l.consts.flatMap valueOf ++ [.ends 6] ++
  (l.heads.map fun h => .number (8, h.entries)) ++ (l.modules.flatMap ofAModule) ++ [.ends 7]

/-! ### Which groups there are -/

theorem groupsOf_append (a b : List Does) : groupsOf (a ++ b) = groupsOf a ++ groupsOf b := by simp [groupsOf]
theorem groupsOf_number (s : Spot) (l : List Does) : groupsOf (.number s :: l) = groupsOf l := rfl
theorem groupsOf_ends (g : Nat) (l : List Does) : groupsOf (.ends g :: l) = g :: groupsOf l := rfl
theorem groupsOf_nil : groupsOf [] = [] := rfl
theorem groupsOf_map {α : Type} (l : List α) (f : α → Spot) : groupsOf (l.map fun a => .number (f a)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih
theorem groupsOf_flatMap {α : Type} {l : List α} {f : α → List Does} (h : ∀ a, groupsOf (f a) = []) : groupsOf (l.flatMap f) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, groupsOf_append, h a, ih]; rfl

theorem groupsOf_statement (c : Const) : groupsOf (statement c) = [] := by unfold statement; split <;> rfl
theorem groupsOf_valueOf (c : Const) : groupsOf (valueOf c) = [] := by unfold valueOf; split <;> rfl
theorem groupsOf_definitionOf (c : Const) : groupsOf (definitionOf c) = [] := by unfold definitionOf; split; rfl; exact groupsOf_valueOf c

theorem ofLibrary_groups (count : Nat → Nat) (l : Lib) : groupsOf (ofLibrary count l) = [0, 1, 2, 3, 4, 5, 6, 7] ∧ (ofLibrary count l).getLast? = some (.ends 7) := by
  constructor
  · unfold ofLibrary firstOfAll
    simp only [groupsOf_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, show (0 : Nat) = 2 ↔ False by decide, ↓reduceIte, groupsOf_map, groupsOf_flatMap groupsOf_statement, groupsOf_flatMap groupsOf_definitionOf, groupsOf_flatMap groupsOf_valueOf, groupsOf_ends, groupsOf_nil]
    rw [groupsOf_flatMap fun _ => groupsOf_map _ _, groupsOf_flatMap fun _ => by rw [groupsOf_number, groupsOf_map], groupsOf_flatMap fun _ => by rw [groupsOf_number, groupsOf_map], groupsOf_flatMap fun _ => rfl, groupsOf_flatMap fun _ => rfl, groupsOf_flatMap fun m => by rw [ofAModule, groupsOf_append, groupsOf_map]; rfl]
    rfl
  · exact List.getLast?_concat ..

/-! ### Each row is among them that somebody names -/

/-- What a constant's row names (`Renumbered::constant`). -/
def Const.names (c : Const) : List Spot := [(0, c.name), (9, c.params), (4, c.type)] ++ (if c.value = NONE then [] else [(4, c.value)]) ++ if c.extra = NONE then [] else [(8, c.extra)]

/-- What an official file's head names (`Renumbered::part`). -/
def Head.names (h : Head) : List Spot := [(8, h.imports), (8, h.entries), (9, h.extra)]

/-- What a module's row names (`Renumbered::module`). -/
def Module.names (m : Module) : List Spot := [(0, m.name), (0, m.package), (8, m.imports), (9, m.extra)] ++ m.arrays.map fun v => (8, v)

theorem const_begun {c : Const} : ∀ s ∈ c.names, .number s ∈ statement c ++ valueOf c := by
  intro s hs
  unfold Const.names at hs
  unfold statement valueOf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ((h | h | h) | h) | h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · split at h
    · simp at h
    · next c => simp at h; subst h; simp [c]
  · split at h
    · simp at h
    · next c => simp at h; subst h; simp [c]

theorem ofLibrary_begins {count : Nat → Nat} {l : Lib} : (∀ c ∈ l.consts, ∀ s ∈ c.names, .number s ∈ ofLibrary count l) ∧ (∀ h ∈ l.heads, ∀ s ∈ h.names, .number s ∈ ofLibrary count l) ∧ ∀ m ∈ l.modules, ∀ s ∈ m.names, .number s ∈ ofLibrary count l := by
  refine ⟨fun c hc s hs => ?_, fun h hh s hs => ?_, fun m hm s hs => ?_⟩
  · have := const_begun s hs
    unfold ofLibrary
    rcases List.mem_append.mp this with k | k
    · have := List.mem_flatMap.mpr ⟨c, hc, k⟩
      simp only [List.mem_append]
      simp [this]
    · have := List.mem_flatMap.mpr ⟨c, hc, k⟩
      simp only [List.mem_append]
      simp [this]
  · unfold Head.names at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have sorted : ∀ x ∈ [Does.number (8, h.imports), .number (9, h.extra)], x ∈ ((l.heads.filter fun h => h.level ≤ 2).flatMap fun h => [Does.number (8, h.imports), .number (9, h.extra)]) ∨
        x ∈ ((l.heads.filter fun h => ¬h.level ≤ 2).flatMap fun h => [Does.number (8, h.imports), .number (9, h.extra), .number (8, h.entries)]) := fun x hx => by
      by_cases c : h.level ≤ 2
      · exact .inl (List.mem_flatMap.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simp [c]⟩, hx⟩)
      · refine .inr (List.mem_flatMap.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simp only [c, not_false_eq_true, decide_true]⟩, ?_⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx <;> simp [hx]
    unfold ofLibrary
    simp only [List.mem_append]
    rcases hs with k | k | k
    · subst k
      rcases sorted (.number (8, h.imports)) (by simp) with c | c <;> simp only [c, or_true, true_or]
    · subst k
      have : Does.number (8, h.entries) ∈ l.heads.map fun h => Does.number (8, h.entries) := List.mem_map.mpr ⟨h, hh, rfl⟩
      simp only [this, or_true, true_or]
    · subst k
      rcases sorted (.number (9, h.extra)) (by simp) with c | c <;> simp only [c, or_true, true_or]
  · have : Does.number s ∈ l.modules.flatMap ofAModule := List.mem_flatMap.mpr ⟨m, hm, by
      unfold Module.names at hs
      unfold ofAModule
      rcases List.mem_append.mp hs with k | k
      · refine List.mem_append_left _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at k ⊢
        rcases k with k | k | k | k <;> simp [k]
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp k
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩
    unfold ofLibrary
    simp only [List.mem_append]
    simp only [this, or_true, true_or]

/-- **A constant's name, its parameters' names, its type and what else it has are in the group of the statements, or in one before it** (2); its value, if it's no theorem's, in that of the definitions (3), and if it is, in that of the proofs (6), or before. (`Group`, in `layout.rs`: each constant's row is in the
group of the statements, so its value is the one thing that a row names behind its own group.) -/
theorem constant_in_its_groups {p : Raw} (h : p.Checked) {n : Nat} {l : Lib} (there : ∀ s, .number s ∈ ofLibrary p.count l → s.2 < p.count s.1) {o : Order} {ends : List Ending} (e : follow p n .none_ [] (ofLibrary p.count l) = some (ok (o, ends))) {c : Const} (hc : c ∈ l.consts) :
    (∃ x ∈ ends, x.group = 2 ∧ ∀ s, .number s ∈ statement c → ∃ i, o.new s = some i ∧ i < x.ends s.1) ∧
      ∃ x ∈ ends, x.group = (if c.kind = THM then 6 else 3) ∧ (c.value ≠ NONE → ∃ i, o.new (4, c.value) = some i ∧ i < x.ends 4) := by
  have mem : ∀ {f : Const → List Does} {d : Does}, d ∈ f c → d ∈ l.consts.flatMap f := fun hd => List.mem_flatMap.mpr ⟨c, hc, hd⟩
  -- which ending that is, whatever is begun before it
  have ending : ∀ g, g ∈ [2, 3, 6] → ∃ a b, ofLibrary p.count l = a ++ .ends g :: b ∧ (g = 2 → ∀ d ∈ l.consts.flatMap statement, d ∈ a) ∧ (g = 3 → ∀ d ∈ l.consts.flatMap definitionOf, d ∈ a) ∧ (g = 6 → ∀ d ∈ l.consts.flatMap valueOf, d ∈ a) := by
    intro g hg
    unfold ofLibrary
    generalize firstOfAll p.count = x1
    generalize (l.heads.flatMap fun h => h.exts.map fun e => Does.number (0, e)) = x2
    generalize ([(0, 0), (1, 2)].flatMap fun g => ((l.heads.filter fun h => h.level = g.2).flatMap fun h => Does.number (8, h.imports) :: h.pairs.map fun p => Does.number (8, p)) ++ (if g.2 = 2 then l.run.map (fun e => Does.number (8, e)) else []) ++ [Does.ends g.1]) = x3
    generalize l.asked.flatMap statement = x4
    generalize l.consts.flatMap statement = x5
    generalize l.consts.flatMap definitionOf = x6
    generalize l.bodies.map (fun e => Does.number (8, e)) = x7
    generalize l.named.map (fun e => Does.number (8, e)) = x8
    generalize l.byName.map (fun e => Does.number (8, e)) = x9
    generalize ((l.heads.filter fun h => h.level ≤ 2).flatMap fun h => [Does.number (8, h.imports), .number (9, h.extra)]) = x10
    generalize l.code.map (fun e => Does.number (8, e)) = x11
    generalize ((l.heads.filter fun h => ¬h.level ≤ 2).flatMap fun h => [Does.number (8, h.imports), .number (9, h.extra), .number (8, h.entries)]) = x12
    generalize l.consts.flatMap valueOf = x13
    generalize (l.heads.map fun h => Does.number (8, h.entries)) = x14
    generalize l.modules.flatMap ofAModule = x15
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨x1 ++ x2 ++ x3 ++ x4 ++ x5, x6 ++ [.ends 3] ++ x7 ++ x8 ++ x9 ++ x10 ++ [.ends 4] ++ x11 ++ x12 ++ [.ends 5] ++ x13 ++ [.ends 6] ++ x14 ++ x15 ++ [.ends 7], by simp, fun _ d hd => List.mem_append_right _ hd, by simp, by simp⟩
    · exact ⟨x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ [.ends 2] ++ x6, x7 ++ x8 ++ x9 ++ x10 ++ [.ends 4] ++ x11 ++ x12 ++ [.ends 5] ++ x13 ++ [.ends 6] ++ x14 ++ x15 ++ [.ends 7], by simp, by simp, fun _ d hd => List.mem_append_right _ hd, by simp⟩
    · exact ⟨x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ [.ends 2] ++ x6 ++ [.ends 3] ++ x7 ++ x8 ++ x9 ++ x10 ++ [.ends 4] ++ x11 ++ x12 ++ [.ends 5] ++ x13, x14 ++ x15 ++ [.ends 7], by simp, by simp, by simp, fun _ d hd => List.mem_append_right _ hd⟩
  have its : ∀ g, g ∈ [2, 3, 6] → ∃ x ∈ ends, x.group = g ∧ ∃ a : List Does, (∀ s, Does.number s ∈ a → ∃ i, o.new s = some i ∧ i < x.ends s.1) ∧ (g = 2 → ∀ d ∈ l.consts.flatMap statement, d ∈ a) ∧ (g = 3 → ∀ d ∈ l.consts.flatMap definitionOf, d ∈ a) ∧ (g = 6 → ∀ d ∈ l.consts.flatMap valueOf, d ∈ a) := fun g hg => by
    obtain ⟨a, b, eq, k⟩ := ending g hg
    rw [eq] at e there
    obtain ⟨x, h1, h2, h3⟩ := group_has h there e
    exact ⟨x, h1, h2, a, h3, k⟩
  constructor
  · obtain ⟨x, h1, h2, a, h3, h4, -⟩ := its 2 (by simp)
    exact ⟨x, h1, h2, fun s hs => h3 s (h4 rfl _ (mem hs))⟩
  · by_cases k : c.kind = THM
    · rw [ite_eq_left k]
      obtain ⟨x, h1, h2, a, h3, -, -, h4⟩ := its 6 (by simp)
      exact ⟨x, h1, h2, fun v => h3 (4, c.value) (h4 rfl _ (mem (by unfold valueOf; rw [ite_eq_right v]; exact List.mem_singleton_self _)))⟩
    · rw [ite_eq_right k]
      obtain ⟨x, h1, h2, a, h3, -, h4, -⟩ := its 3 (by simp)
      exact ⟨x, h1, h2, fun v => h3 (4, c.value) (h4 rfl _ (mem (by unfold definitionOf valueOf; rw [ite_eq_right k, ite_eq_right v]; exact List.mem_singleton_self _)))⟩

end RowsOfAFile
