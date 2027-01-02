/-!
# An overlay's cold fields are those that came (spec 014 FR55, DEC-20)

A binder has a name, a `let` a name and a body, a projection a structure: an expression's cold fields, which few expressions have. An overlay's expressions come one by one, and eight of them are a page,
which takes room for their fields only once one of them has any: until then there's a 0 for it, and from then on where its fields are, and one more.

`get_is_what_came`: after any expressions with any fields, each one's fields are those it came with. `no_room_without_need`: there's room for no more pages than there are expressions with fields.
One control: with a page's place and not one more, the first page would be taken for one without room (`Controls.its_place_alone`).

Not here: that the numbers fit. An overlay has fewer than 2^31 expressions (`Local::push`), so fewer pages than a `u32` counts.

| here | in the code | as read |
|---|---|---|
| `push` | `engines/slean-term/src/cold.rs` `GrowingColds::push` | `c6405363` |
| `get` | `engines/slean-term/src/cold.rs` `GrowingColds::get` | `fd672f9c` |
| `{}` | `engines/slean-term/src/cold.rs` `GrowingColds::clear` | `5f214649` |
-/

namespace ColdFields

variable {α : Type} [DecidableEq α]

/-- Of each page where its fields are in `held`, and one more; and how many expressions there are. -/
structure Table (α : Type) where
  pages : List Nat := []
  held : List (List α) := []
  len : Nat := 0

/-- `none_` is what an expression without cold fields has (`Cold::default`). -/
def push (none_ : α) (t : Table α) (c : α) : Table α :=
  let i := t.len
  let pages := if i % 8 = 0 then t.pages ++ [0] else t.pages
  if c = none_ then { t with pages, len := i + 1 }
  else
    let held := if pages[i / 8]? = some 0 then t.held ++ [List.replicate 8 none_] else t.held
    let pages := if pages[i / 8]? = some 0 then pages.set (i / 8) held.length else pages
    { pages, held := held.modify (pages[i / 8]?.getD 0 - 1) (·.set (i % 8) c), len := i + 1 }

/-- `none`: the code would look where nothing is. -/
def get (none_ : α) (t : Table α) (i : Nat) : Option α :=
  match t.pages[i / 8]? with
  | none => none
  | some 0 => some none_
  | some (at_ + 1) => t.held[at_]?.bind (·[i % 8]?)

def all (none_ : α) (cs : List α) : Table α := cs.foldl (push none_) {}

/-- What's true after the expressions `cs`. (Past the last one a page has nothing yet.) -/
structure Fits (none_ : α) (cs : List α) (t : Table α) : Prop where
  len : t.len = cs.length
  pages : t.pages.length = (cs.length + 7) / 8
  /-- A page is at most one's, each there is somebody's, and one has the room that it says. -/
  room : ∀ p a : Nat, t.pages[p]? = some (a + 1) → a < t.held.length
  apart : ∀ p q a : Nat, t.pages[p]? = some (a + 1) → t.pages[q]? = some (a + 1) → p = q
  eight : ∀ b ∈ t.held, b.length = 8
  each : ∀ p : Nat, p < t.pages.length → ∀ j < 8, get none_ t (8 * p + j) = some ((cs[8 * p + j]?).getD none_)
  few : t.held.length ≤ cs.countP (· ≠ none_)

omit [DecidableEq α] in
theorem get_at (none_ : α) (t : Table α) (p j : Nat) (hj : j < 8) :
    get none_ t (8 * p + j) = match t.pages[p]? with
      | none => none
      | some 0 => some none_
      | some (a + 1) => t.held[a]?.bind (·[j]?) := by
  have h1 : (8 * p + j) / 8 = p := by omega
  have h2 : (8 * p + j) % 8 = j := by omega
  rw [get, h1, h2]

/-- A new page, with nothing. -/
theorem fits_page (none_ : α) (cs : List α) (t : Table α) (h : Fits none_ cs t) :
    let pages := if t.len % 8 = 0 then t.pages ++ [0] else t.pages
    pages.length = cs.length / 8 + 1 ∧
      (∀ p a : Nat, pages[p]? = some (a + 1) → t.pages[p]? = some (a + 1)) ∧
      ∀ p : Nat, p < pages.length → ∀ j < 8, get none_ { t with pages } (8 * p + j) = some ((cs[8 * p + j]?).getD none_) := by
  obtain ⟨hl, hp, _, _, _, each, _⟩ := h
  by_cases hm : t.len % 8 = 0
  · simp only [hm, ite_true]
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
    · intro p a hpa
      rcases Nat.lt_or_ge p t.pages.length with hlt | hge
      · rwa [List.getElem?_append_left hlt] at hpa
      · rw [List.getElem?_append_right hge] at hpa
        rcases Nat.lt_or_ge (p - t.pages.length) 1 with h0 | h0
        · have : p - t.pages.length = 0 := by omega
          simp [this] at hpa
        · rw [List.getElem?_eq_none (by simpa using h0)] at hpa; cases hpa
    · intro p hlt j hj
      simp only [List.length_append, List.length_singleton] at hlt
      rw [get_at none_ _ p j hj]
      rcases Nat.lt_or_ge p t.pages.length with h1 | h1
      · have := each p h1 j hj
        rw [get_at none_ _ p j hj] at this
        rw [List.getElem?_append_left h1]; exact this
      · have hpe : p = t.pages.length := by omega
        rw [List.getElem?_append_right h1, hpe]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [List.getElem?_eq_none (by omega)]; rfl
  · simp only [hm, ite_false]
    exact ⟨by omega, fun _ _ h => h, each⟩

omit [DecidableEq α] in
theorem getD_append (none_ c : α) (cs : List α) (i : Nat) :
    ((cs ++ [c])[i]?).getD none_ = if i = cs.length then c else (cs[i]?).getD none_ := by
  rcases Nat.lt_trichotomy i cs.length with h | h | h
  · rw [List.getElem?_append_left h, ite_eq_right (Nat.ne_of_lt h)]
  · subst h; simp
  · rw [ite_eq_right (Nat.ne_of_gt h), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- One more: what it was, and the new one. -/
theorem fits_push (none_ c : α) (cs : List α) (t : Table α) (h : Fits none_ cs t) :
    Fits none_ (cs ++ [c]) (push none_ t c) := by
  obtain ⟨hn, hsame, hget⟩ := fits_page none_ cs t h
  obtain ⟨hl, _, room, apart, eight, _, few⟩ := h
  generalize hps : (if t.len % 8 = 0 then t.pages ++ [0] else t.pages) = pages at hn hsame hget
  have hlen : (cs ++ [c]).length = cs.length + 1 := by simp
  have room' : ∀ p a, pages[p]? = some (a + 1) → a < t.held.length := fun p a hpa => room p a (hsame p a hpa)
  have apart' : ∀ p q a, pages[p]? = some (a + 1) → pages[q]? = some (a + 1) → p = q :=
    fun p q a hpa hqa => apart p q a (hsame p a hpa) (hsame q a hqa)
  by_cases hc : c = none_
  · have hpush : push none_ t c = { t with pages, len := t.len + 1 } := by simp [push, hc, hps]
    rw [hpush]
    refine ⟨by simp [hl], by simp only [hn, hlen]; omega, room', apart', eight, ?_, by simp [hc]; simpa using few⟩
    intro p hp j hj
    have was := hget p hp j hj
    have same : get none_ { t with pages, len := t.len + 1 } (8 * p + j) = get none_ { t with pages } (8 * p + j) := rfl
    rw [same, was, getD_append]
    by_cases heq : 8 * p + j = cs.length
    · rw [ite_eq_left heq, heq, List.getElem?_eq_none (Nat.le_refl _), hc]; rfl
    · rw [ite_eq_right heq]
  · -- the page of the new one, with room
    let q := cs.length / 8
    have hq : q < pages.length := by omega
    obtain ⟨v, hv⟩ : ∃ v, pages[q]? = some v := ⟨pages[q], List.getElem?_eq_getElem hq⟩
    let held := if v = 0 then t.held ++ [List.replicate 8 none_] else t.held
    let ps := if v = 0 then pages.set q held.length else pages
    let at_ := ps[q]?.getD 0 - 1
    have hpush : push none_ t c = { pages := ps, held := held.modify at_ (·.set (cs.length % 8) c), len := t.len + 1 } := by
      have h1 : t.len / 8 = q := by rw [hl]
      have h2 : t.len % 8 = cs.length % 8 := by rw [hl]
      simp only [push]
      rw [hps, h1, ite_eq_right hc, hv]
      simp only [Option.some.injEq, h2, ps, held, at_]
    have hpsl : ps.length = pages.length := by simp only [ps]; split <;> simp
    have hat : ps[q]? = some (at_ + 1) := by
      simp only [at_, ps]
      by_cases h0 : v = 0
      · simp only [h0, ite_true]
        rw [List.getElem?_set_self hq]
        simp [held, h0]
      · simp only [h0, ite_false, hv, Option.getD_some, Option.some.injEq]; omega
    have hatl : at_ < held.length := by
      by_cases h0 : v = 0
      · have : ps[q]? = some held.length := by simp only [ps, h0, ite_true]; exact List.getElem?_set_self hq
        rw [this] at hat
        have hpos : 0 < held.length := by simp [held, h0]
        have := Option.some.inj hat; omega
      · have h1 : ps = pages := by simp [ps, h0]
        have h2 : held = t.held := by simp [held, h0]
        rw [h1] at hat; rw [h2]; exact room' q at_ hat
    have hother : ∀ p, p ≠ q → ps[p]? = pages[p]? := by
      intro p hp
      simp only [ps]; split
      · exact List.getElem?_set_ne (Ne.symm hp)
      · rfl
    have hold : ∀ a, a < t.held.length → held[a]? = t.held[a]? := by
      intro a ha; simp only [held]; split
      · exact List.getElem?_append_left ha
      · rfl
    -- no other page is at `at_`
    have hnew : ∀ p a, p ≠ q → ps[p]? = some (a + 1) → a < t.held.length ∧ a ≠ at_ := by
      intro p a hp hpa
      rw [hother p hp] at hpa
      refine ⟨room' p a hpa, fun hab => ?_⟩
      subst hab
      by_cases h0 : v = 0
      · have h1 : ps[q]? = some held.length := by simp only [ps, h0, ite_true]; exact List.getElem?_set_self hq
        rw [h1] at hat
        have h2 := Option.some.inj hat
        have h3 : held.length = t.held.length + 1 := by simp [held, h0]
        have := room' p _ hpa; omega
      · have h1 : ps = pages := by simp [ps, h0]
        rw [h1] at hat; exact hp (apart' p q _ hpa hat)
    have hheld8 : ∀ b ∈ held, b.length = 8 := by
      intro b hb; simp only [held] at hb; split at hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact eight b hb
        · simp at hb; simp [hb]
      · exact eight b hb
    rw [hpush]
    refine ⟨by simp [hl], by simp only [hpsl, hn, hlen]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro p a hpa
      simp only [List.length_modify]
      by_cases hp : p = q
      · subst hp; rw [hat] at hpa; have := Option.some.inj hpa; omega
      · have h1 := (hnew p a hp hpa).1
        have : t.held.length ≤ held.length := by simp only [held]; split <;> simp
        omega
    · intro p r a hpa hra
      by_cases hp : p = q <;> by_cases hr : r = q
      · rw [hp, hr]
      · subst hp; rw [hat] at hpa; have := Option.some.inj hpa
        exact absurd (by omega) (hnew r a hr hra).2
      · subst hr; rw [hat] at hra; have := Option.some.inj hra
        exact absurd (by omega) (hnew p a hp hpa).2
      · rw [hother p hp] at hpa; rw [hother r hr] at hra; exact apart' p r a hpa hra
    · intro b hb
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hb
      rw [List.getElem?_modify] at hk
      cases hkk : held[k]? with
      | none => rw [hkk] at hk; simp at hk
      | some b0 =>
        rw [hkk] at hk
        have h8 := hheld8 b0 (List.mem_of_getElem? hkk)
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hk
        rw [← hk]; split <;> simp [h8]
    · intro p hp j hj
      have hp' : p < pages.length := by rw [← hpsl]; exact hp
      have was := hget p hp' j hj
      rw [get_at none_ _ p j hj] at was ⊢
      simp only at was ⊢
      rw [getD_append]
      by_cases hpq : p = q
      · subst hpq
        rw [hat]
        simp only [List.getElem?_modify, ite_true]
        obtain ⟨b, hb⟩ : ∃ b, held[at_]? = some b := ⟨held[at_], List.getElem?_eq_getElem hatl⟩
        have hb8 := hheld8 b (List.mem_of_getElem? hb)
        -- what was there before the new one came
        have hbj : b[j]? = some ((cs[8 * q + j]?).getD none_) := by
          by_cases h0 : v = 0
          · have h1 : ps[q]? = some held.length := by simp only [ps, h0, ite_true]; exact List.getElem?_set_self hq
            rw [h1] at hat
            have h2 := Option.some.inj hat
            have h3 : held = t.held ++ [List.replicate 8 none_] := by simp [held, h0]
            have h4 : at_ = t.held.length := by rw [h3, List.length_append, List.length_singleton] at h2; omega
            rw [h3, h4, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hb
            rw [hv, h0] at was
            simp only at was
            rw [← was, ← Option.some.inj hb, List.getElem?_replicate, ite_eq_left hj]
          · have h1 : ps = pages := by simp [ps, h0]
            have h2 : held = t.held := by simp [held, h0]
            rw [h1] at hat; rw [h2] at hb
            rw [hat] at was
            simpa [hb] using was
        rw [hb]
        simp only [Option.map_eq_map, Option.map_some, Option.bind_some]
        by_cases hjn : 8 * q + j = cs.length
        · have h5 : j = cs.length % 8 := by omega
          rw [ite_eq_left hjn, ← h5, List.getElem?_set_self (by omega)]
        · have h5 : cs.length % 8 ≠ j := by omega
          rw [ite_eq_right hjn, List.getElem?_set_ne h5, hbj]
      · rw [hother p hpq, ite_eq_right (by omega)]
        cases hpv : pages[p]? with
        | none => rw [hpv] at was; exact was
        | some v' =>
          cases v' with
          | zero => rw [hpv] at was; exact was
          | succ a =>
            have hps' : ps[p]? = some (a + 1) := by rw [hother p hpq, hpv]
            obtain ⟨h6, h7⟩ := hnew p a hpq hps'
            rw [hpv] at was
            simp only [List.getElem?_modify, ite_eq_right (Ne.symm h7), hold a h6]
            simpa using was
    · have h1 : held.length ≤ t.held.length + 1 := by simp only [held]; split <;> simp
      have h2 : (cs ++ [c]).countP (· ≠ none_) = cs.countP (· ≠ none_) + 1 := by simp [hc]
      simp only [List.length_modify]; omega

theorem fits_all (none_ : α) (cs : List α) : Fits none_ cs (all none_ cs) := by
  have : ∀ (rest before : List α) (t : Table α), Fits none_ before t → Fits none_ (before ++ rest) (rest.foldl (push none_) t) := by
    intro rest
    induction rest with
    | nil => intro before t h; simpa using h
    | cons c rest ih =>
      intro before t h
      have := ih (before ++ [c]) _ (fits_push none_ c before t h)
      simpa using this
  have := this cs [] {} ⟨rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
  simpa [all] using this

/-- Each expression has the fields that it came with. -/
theorem get_is_what_came (none_ : α) (cs : List α) (i : Nat) (h : i < cs.length) : get none_ (all none_ cs) i = some cs[i] := by
  obtain ⟨_, hp, _, _, _, each, _⟩ := fits_all none_ cs
  have := each (i / 8) (by omega) (i % 8) (by omega)
  rw [Nat.div_add_mod i 8, List.getElem?_eq_getElem h] at this
  simpa using this

/-- Room for no more pages than there are expressions with fields. -/
theorem no_room_without_need (none_ : α) (cs : List α) : (all none_ cs).held.length ≤ cs.countP (· ≠ none_) :=
  (fits_all none_ cs).few

namespace Controls

/-- With a page's place alone, and not one more, the first page would be one without room. -/
theorem its_place_alone : let t := all 0 [5]; get 0 { t with pages := t.pages.map (· - 1) } 0 = some 0 ∧ get 0 t 0 = some 5 := by decide

end Controls

end ColdFields

#print axioms ColdFields.get_is_what_came
#print axioms ColdFields.no_room_without_need
