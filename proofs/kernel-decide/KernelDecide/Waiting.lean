import KernelDecide.InstructionRight
/-! # Whoever waits, copies of the heap, and the whole run -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-! ## Whoever waits gets the value -/

/-- One that waits gets `w`: what the machine is at then. -/
def Mem.gives (m : Mem) (P : Program Nat O) (texts : Nat → Bool) (w : Word) : Err (Mem × Mode) := match m.waits with
  | [] => .error "nobody waits"
  | .later (.ref a) :: rest => do
    let o ← get m.heap[a]? "no object waits"
    let m' := match o with
      | .later f as _ => m.keep f as w
      | _ => m
    .ok ({ m' with heap := m'.heap.insert a (.was w), waits := rest }, .gives w)
  | .later _ :: _ => .error "no object waits"
  | .term k :: rest => if texts k then match w with
      -- (a text's constructor goes into an object of its own: `text_of`)
      | .ref b => match m.heap[b]? with
        | some (.con i its) => do
          let (m', a) ← m.new (.con i its) its.length
          .ok ({ m' with looked := m'.looked.insert k (.ref a), waits := rest }, .gives (.ref a))
        | _ => .ok ({ m with looked := m.looked.insert k w, waits := rest }, .gives w)
      | _ => .ok ({ m with looked := m.looked.insert k w, waits := rest }, .gives w)
    else .ok ({ m with looked := m.looked.insert k w, waits := rest }, .gives w)
  | .kept f xs base :: rest => do
    let ws ← m.args base xs
    .ok ({ m.keep f ws w with waits := rest }, .gives w)
  | .call pc base x :: rest => .ok ({ m.set base x w with waits := rest }, .code pc base)
  | .again pc base :: rest => .ok ({ m with waits := rest }, .code pc base)
  | .more low :: rest => ({ m with waits := rest } : Mem).apply P w low

theorem Mem.gives_ok {m m' : Mem} {texts : Nat → Bool} {w : Word} {md : Mode} (h : m.gives P texts w = .ok (m', md)) : Step P (m.abs, .gives w) (m'.abs, md) := by
  unfold Mem.gives at h
  split at h
  · cases h
  · rename_i a rest q
    obtain ⟨o, h1, h⟩ := bind_ok h
    have there := Rules.get_ok h1
    cases h
    cases o with
    | later f as b =>
      obtain ⟨k, kh, kl, ks, kw, _⟩ := m.keep_ok f as w
      have := Step.got_later (P := P) (S := m.abs) (c' := (m.keep f as w).abs.kept) q there (.inr ⟨f, as, b, rfl, k⟩)
      simpa [Mem.abs, insert_put, kh, kl, ks, kw] using this
    | _ =>
      have := Step.got_later (P := P) (S := m.abs) (w := w) (c' := m.abs.kept) q there (.inl fun _ _ _ h => h)
      simpa [Mem.abs, insert_put] using this
  · cases h
  · rename_i k rest q
    have plain : (Except.ok ({ m with looked := m.looked.insert k w, waits := rest }, Mode.gives w) : Err (Mem × Mode)) = .ok (m', md) → Step P (m.abs, .gives w) (m'.abs, md) := fun h => by
      cases h
      have := Step.got_term (P := P) (S := m.abs) (w := w) q
      simpa [Mem.abs, insert_upd] using this
    split at h
    · split at h
      · rename_i b
        split at h
        · rename_i i its there
          obtain ⟨⟨m1, a⟩, h1, h⟩ := bind_ok h
          cases h
          obtain ⟨free, ab, lo, kp, st, _⟩ := Mem.new_ok h1
          have := Step.got_text (P := P) (S := m.abs) q rfl there free
          have e : ({ m1 with looked := m1.looked.insert k (.ref a), waits := rest } : Mem).abs =
              { m.abs with heap := put m.abs.heap a (.con i its), looked := upd m.abs.looked k (some (.ref a)), waits := rest } := by
            have r : ∀ x : Mem, ({ x with looked := x.looked.insert k (.ref a), waits := rest } : Mem).abs =
                ({ x.abs with looked := upd x.abs.looked k (some (.ref a)), waits := rest } : State Nat) := fun x => by simp only [Mem.abs, insert_upd]
            rw [r m1, ab]
          rw [e]; exact this
        · exact plain h
      · exact plain h
    · exact plain h
  · rename_i f xs base rest q
    obtain ⟨ws, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨k, kh, kl, ks, kw, _⟩ := m.keep_ok f ws w
    have := Step.got_kept (P := P) (S := m.abs) (c' := (m.keep f ws w).abs.kept) q (Mem.args_ok h1) k
    simpa [Mem.abs, kh, kl, ks, kw] using this
  · rename_i pc base x rest q
    cases h
    have := Step.got_call (P := P) (S := m.abs) (w := w) q
    simpa [Mem.abs, Mem.set] using this
  · rename_i pc base rest q
    cases h
    exact Step.got_again (P := P) (S := m.abs) q
  · rename_i low rest q
    exact Step.got_more (P := P) (S := m.abs) q (Mem.apply_ok h)

/-! ## The heap is copied -/

/-- A word in the new heap. -/
def goes (h : HashMap Nat (Obj Nat)) (to : HashMap Nat Nat) : Nat → Word → Option Word
  | n + 1, .ref a => match h[a]? with
    | some (.was x) => goes h to n x
    | some _ => (to[a]?).map .ref
    | none => none
  | 0, .ref _ => none
  | _, w => some w

theorem goes_ok {h : HashMap Nat (Obj Nat)} {to : HashMap Nat Nat} : ∀ {n : Nat} {w w' : Word}, goes h to n w = some w' → Goes (fun a => h[a]?) (fun a => to[a]?) w w' := by
  intro n
  induction n with
  | zero =>
    intro w w' e
    cases w with
    | ref a => cases e
    | _ => cases e; exact .small (fun a h => by cases h)
  | succ n ih =>
    intro w w' e
    cases w with
    | ref a =>
      simp only [goes] at e
      split at e
      · rename_i x hx; exact .was hx (ih e)
      · rename_i o nw ho
        cases ht : to[a]? with
        | none => rw [ht] at e; cases e
        | some b => rw [ht] at e; cases e; exact .object ho nw ht
      · cases e
    | _ => cases e; exact .small (fun a h => by cases h)

def goesAll (h : HashMap Nat (Obj Nat)) (to : HashMap Nat Nat) (ws : List Word) : Option (List Word) := ws.mapM (goes h to far)

theorem goesAll_ok {h : HashMap Nat (Obj Nat)} {to : HashMap Nat Nat} : ∀ {ws ws' : List Word}, goesAll h to ws = some ws' → All (Goes (fun a => h[a]?) (fun a => to[a]?)) ws ws' := by
  intro ws
  induction ws with
  | nil => intro ws' e; simp [goesAll] at e; subst e; exact .nil
  | cons w ws ih =>
    intro ws' e
    simp only [goesAll, List.mapM_cons, bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, h1, ys, h2, e⟩ := e
    cases e
    exact .cons (goes_ok h1) (ih h2)

/-- An object in the new heap. -/
def goesObj (h : HashMap Nat (Obj Nat)) (to : HashMap Nat Nat) : Obj Nat → Option (Obj Nat)
  | .con c ws => (goesAll h to ws).map (.con c)
  | .closure f ws => (goesAll h to ws).map (.closure f)
  | .later f ws b => (goesAll h to ws).map (.later f · b)
  | .was _ => none
  | .number n => some (.number n)
  | .term k b => some (.term k b)

theorem goesObj_ok {h : HashMap Nat (Obj Nat)} {to : HashMap Nat Nat} {o o' : Obj Nat} (e : goesObj h to o = some o') : ObjGoes (fun a => h[a]?) (fun a => to[a]?) o o' := by
  cases o with
  | con c ws => obtain ⟨ws', h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact .con (goesAll_ok h1)
  | closure f ws => obtain ⟨ws', h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact .closure (goesAll_ok h1)
  | later f ws b => obtain ⟨ws', h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact .later (goesAll_ok h1)
  | was x => cases e
  | number n => cases e; exact .number
  | term k b => cases e; exact .term

def goesWait (h : HashMap Nat (Obj Nat)) (to : HashMap Nat Nat) : Wait Nat → Option (Wait Nat)
  | .later w => (goes h to far w).map .later
  | w => some w

theorem goesWait_ok {h : HashMap Nat (Obj Nat)} {to : HashMap Nat Nat} {w w' : Wait Nat} (e : goesWait h to w = some w') : WaitGoes (fun a => h[a]?) (fun a => to[a]?) w w' := by
  cases w with
  | later x => obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact .later (goes_ok h1)
  | _ => cases e; exact .other (fun x h => by cases h)

theorem mapM_ok {α β : Type} {f : α → Option β} {R : α → β → Prop} (hf : ∀ {a b}, f a = some b → R a b) : ∀ {as : List α} {bs : List β}, as.mapM f = some bs → All R as bs := by
  intro as
  induction as with
  | nil => intro bs e; simp at e; subst e; exact .nil
  | cons a as ih =>
    intro bs e
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, h1, ys, h2, e⟩ := e
    cases e
    exact .cons (hf h1) (ih h2)

/-- What calls gave, in the new heap: those whose words are all there, and no hole. -/
def goesKept (h : HashMap Nat (Obj Nat)) (to : HashMap Nat Nat) (c : HashMap (Nat × List Word) (List Word)) (k : (Nat × List Word) × List Word) : HashMap (Nat × List Word) (List Word) :=
  match goesAll h to k.1.2 with
  | some as => if as.contains .hole then c else match k.2.filterMap (goes h to far) with
    | [] => c
    | l => c.insert (k.1.1, as) (l ++ (c[(k.1.1, as)]?).getD [])
  | none => c

/-- What every kept call in the new heap comes from. -/
def FromOld (m : Mem) (to : HashMap Nat Nat) (c : HashMap (Nat × List Word) (List Word)) : Prop := ∀ f as' w', (∃ l, c[(f, as')]? = some l ∧ w' ∈ l) →
  .hole ∉ as' ∧ ∃ as w, m.abs.kept f as w ∧ All (Goes m.abs.heap fun a => to[a]?) as as' ∧ Goes m.abs.heap (fun a => to[a]?) w w'

theorem goesKept_ok {m : Mem} {to : HashMap Nat Nat} {c : HashMap (Nat × List Word) (List Word)} {k : (Nat × List Word) × List Word} (hk : m.kept[k.1]? = some k.2)
    (q : FromOld m to c) : FromOld m to (goesKept m.heap to c k) := by
  unfold goesKept
  split
  case h_2 => exact q
  rename_i as' h1
  split
  · exact q
  · rename_i nh
    split
    · exact q
    · rename_i l _
      intro f as w hw
      obtain ⟨l', e, hw⟩ := hw
      simp only [HashMap.getElem?_insert] at e
      split at e
      · rename_i kk
        have kk := eq_of_beq kk
        cases kk; cases e
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨w0, hw0, hg⟩ := List.mem_filterMap.1 hw
          exact ⟨by simpa [List.contains_iff_mem] using nh, k.1.2, w0, ⟨k.2, hk, hw0⟩, goesAll_ok h1, goes_ok hg⟩
        · cases hc : c[(k.1.1, as')]? with
          | none => rw [hc] at hw; simp at hw
          | some l2 => rw [hc] at hw; exact q _ _ _ ⟨l2, hc, hw⟩
      · exact q _ _ _ ⟨l', e, hw⟩

theorem goesKepts_ok {m : Mem} {to : HashMap Nat Nat} : ∀ {ks : List ((Nat × List Word) × List Word)} {c : HashMap (Nat × List Word) (List Word)}, (∀ k ∈ ks, m.kept[k.1]? = some k.2) →
    FromOld m to c → FromOld m to (ks.foldl (goesKept m.heap to) c)
  | [], _, _, q => q
  | k :: ks, _, h, q => goesKepts_ok (ks := ks) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (goesKept_ok (h k (List.mem_cons_self ..)) q)

end Rules
