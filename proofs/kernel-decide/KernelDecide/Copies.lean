import KernelDecide.Waiting
/-! # The copied heap, and the whole run -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-- The new heap: where the objects go is found by a walk in the machine's own order (`plan`, of which nothing has to be known), and then it's looked at whether everything is as the proof
asks. `to`: the places of the old objects; `from`: the old ones of the new places. -/
def Mem.moved (m : Mem) (to from_ : HashMap Nat Nat) (next : Nat) : Err Mem := do
  let stack ← get (goesAll m.heap to m.stack.toList) "a word on the stack isn't there any more"
  let waits ← get (m.waits.mapM (goesWait m.heap to)) "an object that waits isn't there any more"
  -- (each old object goes to one place, and comes from there)
  Rules.need (to.toList.all fun (a, b) => from_[b]? == some a) "two objects at one place"
  let news ← from_.toList.mapM fun (b, a) => do
    let o ← get m.heap[a]? "no object goes there"
    let o' ← get (goesObj m.heap to o) "an object with one that isn't there any more"
    Rules.need (to[a]? == some b) "an object that goes elsewhere"
    .ok (b, o')
  let heap := news.foldl (fun h (b, o) => h.insert b o) (∅ : HashMap Nat (Obj Nat))
  Rules.need (from_.toList.all fun (b, _) => heap.contains b) "a place without an object"
  let looked := m.looked.toList.foldl (fun l (k, w) => match goes m.heap to far w with
    | some w' => l.insert k w'
    | none => l) (∅ : HashMap Nat Word)
  .ok { heap, next, kept := m.kept.toList.foldl (goesKept m.heap to) ∅, looked, stack := stack.toArray, waits }

/-- What's in a table that's filled from a list was there before, or is of the list. -/
theorem fold_insert {β : Type} : ∀ {l : List (Nat × β)} {h : HashMap Nat β} {b : Nat} {o : β}, (l.foldl (fun h (b, o) => h.insert b o) h)[b]? = some o → (b, o) ∈ l ∨ h[b]? = some o
  | [], _, _, _, e => .inr e
  | (b', o') :: l, h, b, o, e => by
    rcases fold_insert (l := l) e with m | e1
    · exact .inl (List.mem_cons_of_mem _ m)
    · clear e
      simp only [HashMap.getElem?_insert] at e1
      split at e1
      · rename_i k; have := eq_of_beq k; subst this; cases e1; exact .inl (List.mem_cons_self ..)
      · exact .inr e1

theorem mapM_err {α β : Type} {f : α → Err β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ b ∈ r, ∃ a ∈ l, f a = .ok b := by
  intro l
  induction l with
  | nil => intro r e b m; simp [pure, Except.pure] at e; subst e; simp at m
  | cons a l ih =>
    intro r e b m
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, e⟩ := bind_ok e
    obtain ⟨ys, h2, e⟩ := bind_ok e
    cases e
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨a', ha, hb⟩ := ih h2 b m; exact ⟨a', List.mem_cons_of_mem _ ha, hb⟩

theorem looked_fold {h : HashMap Nat (Obj Nat)} {to : HashMap Nat Nat} {old : HashMap Nat Word} : ∀ {l : List (Nat × Word)} {t : HashMap Nat Word}, (∀ x ∈ l, old[x.1]? = some x.2) →
    (∀ (k : Nat) (w' : Word), t[k]? = some w' → ∃ w, old[k]? = some w ∧ Goes (fun a => h[a]?) (fun a => to[a]?) w w') →
    ∀ (k : Nat) (w' : Word), (l.foldl (fun l (k, w) => match goes h to far w with | some w' => l.insert k w' | none => l) t)[k]? = some w' → ∃ w, old[k]? = some w ∧ Goes (fun a => h[a]?) (fun a => to[a]?) w w'
  | [], _, _, q => q
  | (k0, w0) :: l, t, hl, q => by
    refine looked_fold (l := l) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) fun k w' e => ?_
    dsimp only at e
    split at e
    · rename_i w1 hg
      simp only [HashMap.getElem?_insert] at e
      split at e
      · rename_i kk; have := eq_of_beq kk; subst this; cases e
        exact ⟨w0, hl _ (List.mem_cons_self ..), goes_ok hg⟩
      · exact q k w' e
    · exact q k w' e

theorem Mem.moved_ok {m m' : Mem} {to from_ : HashMap Nat Nat} {next : Nat} (h : m.moved to from_ next = .ok m') (pc base : Nat) : Step P (m.abs, .code pc base) (m'.abs, .code pc base) := by
  obtain ⟨stack, h1, h⟩ := bind_ok h
  obtain ⟨waits, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨news, h4, h⟩ := bind_ok h
  obtain ⟨_, h5, h⟩ := bind_ok h
  cases h
  have back : ∀ (a b : Nat), to[a]? = some b → from_[b]? = some a := by
    intro a b e
    have := List.all_eq_true.1 (need_ok h3) (a, b) (HashMap.mem_toList_iff_getElem?_eq_some.2 e)
    simpa using this
  refine .copy (r := fun a => to[a]?) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a a' b e e'
    have := (back a b e).symm.trans (back a' b e')
    exact Option.some.inj this
  · intro b o' e
    rcases fold_insert e with m1 | e
    · obtain ⟨⟨b', a⟩, _, hf⟩ := mapM_err h4 _ m1
      obtain ⟨o, g1, hf⟩ := bind_ok hf
      obtain ⟨o2, g2, hf⟩ := bind_ok hf
      obtain ⟨_, g3, hf⟩ := bind_ok hf
      cases hf
      exact ⟨a, o, by simpa using need_ok g3, Rules.get_ok g1, goesObj_ok (Rules.get_ok g2)⟩
    · simp at e
  · intro a b e
    have := List.all_eq_true.1 (need_ok h5) (b, a) (HashMap.mem_toList_iff_getElem?_eq_some.2 (back a b e))
    intro hn
    dsimp only at this
    rw [HashMap.contains_eq_isSome_getElem?] at this
    have hn : (news.foldl (fun h (b, o) => h.insert b o) (∅ : HashMap Nat (Obj Nat)))[b]? = none := hn
    rw [hn] at this; cases this
  · have := goesAll_ok (Rules.get_ok h1)
    simpa [Mem.abs] using this
  · intro k w' e
    exact looked_fold (old := m.looked) (fun x hx => HashMap.mem_toList_iff_getElem?_eq_some.1 hx) (fun k w' e => by simp at e) k w' e
  · exact mapM_ok (f := goesWait m.heap to) (fun {a b} e => goesWait_ok e) (Rules.get_ok h2)
  · intro f as' w' e
    exact goesKepts_ok (m := m) (fun k hk => HashMap.mem_toList_iff_getElem?_eq_some.1 hk) (fun f as w ⟨l, e, _⟩ => by simp at e) f as' w' e

/-! ## The whole run -/

/-- What the machine wrote down: what it did next. -/
inductive Say where
  /-- An instruction, and whether its call was found. -/
  | ins (told : Told)
  /-- Whoever waits got the value. -/
  | got
  /-- The heap was copied: where its objects went. -/
  | copied (to from_ : HashMap Nat Nat) (next : Nat)

/-- The state after one of these. -/
def after (P : Program Nat O) (texts : Nat → Bool) : Mem × Mode → Say → Err (Mem × Mode)
  | (m, .code pc base), .ins told => m.step P pc base told
  | (m, .gives w), .got => m.gives P texts w
  | (m, .code pc base), .copied to from_ next => do
    let m' ← m.moved to from_ next
    .ok (m', .code pc base)
  | _, _ => .error "not now"

theorem after_ok {m m' : Mem} {texts : Nat → Bool} {md md' : Mode} {s : Say} (h : after P texts (m, md) s = .ok (m', md')) : Steps P (m.abs, md) (m'.abs, md') := by
  cases md with
  | code pc base =>
    cases s with
    | ins told => exact Mem.step_ok h
    | got => cases h
    | copied to from_ next =>
      obtain ⟨m1, h1, h⟩ := bind_ok h
      cases h
      exact .one (Mem.moved_ok h1 pc base)
  | gives w =>
    cases s with
    | got => exact .one (Mem.gives_ok h)
    | ins => cases h
    | copied => cases h

/-- The machine as it begins. -/
def Mem.empty : Mem := { heap := ∅, next := 2, kept := ∅, looked := ∅, stack := #[], waits := [] }

theorem Mem.empty_abs : Mem.empty.abs = { heap := fun _ => none, kept := fun _ _ _ => False, looked := fun _ => none, stack := [], waits := [] } := by
  simp only [Mem.empty, Mem.abs, HashMap.getElem?_empty]
  congr
  funext f as w
  simp

end Rules
