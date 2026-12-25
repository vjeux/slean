import KernelSaid.Write
import KernelSaid.Bytes

/-!
A constant's text as it's kept: what was written (`Write.lean`), in bytes (`Bytes.lean`), each kind of entry with the fields that it has in
`Writer` and `Back`, and the walk over it (`Walk.lean`) with the turns that the code gives. `said_iff` is what the kernel relies on: objects
for which `Text::is_said` says yes are the very terms that the kernel read, and it says yes for them, whatever is shared on either side.

The objects are one function here, `heap`: they stay as they are while they're compared. A module's bytes do. Lean's objects in memory needn't:
of these a yes says what each of them was when it was looked at, as a reading of them would (spec 014 FR99 goes by the bytes).
-/

namespace KernelSaid

/-! ### The fields of each kind -/

/-- The fields of a name's entry, as they're read. -/
def nameFormat : Format
  | 1 => some [.one 4, .one 8, .many 1 8]
  | 2 => some [.one 4, .one 8, .one 8]
  | 3 => some [.one 4, .one 8, .many 8 8]
  | _ => none

def levelFormat : Format
  | 1 | 4 | 5 => some [.one 4]
  | 2 | 3 => some [.one 4, .one 4]
  | _ => none

def termFormat : Format
  | 1 | 3 | 4 | 13 => some [.one 4]
  | 5 => some [.one 4, .many 4 4]
  | 6 => some [.one 4, .one 4]
  | 7 | 8 => some [.one 1, .one 4, .one 4, .one 4]
  | 9 => some [.one 1, .one 4, .one 4, .one 4, .one 4]
  | 10 => some [.one 8]
  | 11 => some [.many 8 8]
  | 12 => some [.many 1 8]
  | 14 => some [.one 4, .one 4, .one 4]
  | _ => none

def format : Kind → Format
  | .name => nameFormat
  | .level => levelFormat
  | .term => termFormat

/-- An entry in the fields of its kind. (Lists stand here as they're read, the last one first.) -/
def raw : Kind → Entry → Option Raw
  | .name, ⟨.str s h, [(.name, p)]⟩ => some ⟨1, [[p], [h], s.reverse]⟩
  | .name, ⟨.num (.small n) h, [(.name, p)]⟩ => some ⟨2, [[p], [h], [n]]⟩
  | .name, ⟨.num (.big n) h, [(.name, p)]⟩ => some ⟨3, [[p], [h], n.reverse]⟩
  | .level, ⟨.succ, [(.level, a)]⟩ => some ⟨1, [[a]]⟩
  | .level, ⟨.max, [(.level, a), (.level, b)]⟩ => some ⟨2, [[b], [a]]⟩
  | .level, ⟨.imax, [(.level, a), (.level, b)]⟩ => some ⟨3, [[b], [a]]⟩
  | .level, ⟨.param, [(.name, n)]⟩ => some ⟨4, [[n]]⟩
  | .level, ⟨.levelMVar, [(.name, n)]⟩ => some ⟨5, [[n]]⟩
  | .term, ⟨.bvar i, []⟩ => some ⟨1, [[i]]⟩
  | .term, ⟨.mvar, [(.name, n)]⟩ => some ⟨3, [[n]]⟩
  | .term, ⟨.sort, [(.level, l)]⟩ => some ⟨4, [[l]]⟩
  | .term, ⟨.const, (.name, n) :: ls⟩ => if ls.all (·.1 = .level) then some ⟨5, [[n], (ls.map (·.2)).reverse]⟩ else none
  | .term, ⟨.app, [(.term, f), (.term, a)]⟩ => some ⟨6, [[a], [f]]⟩
  | .term, ⟨.lam i, [(.term, t), (.term, b), (.name, n)]⟩ => some ⟨7, [[i], [n], [b], [t]]⟩
  | .term, ⟨.pi i, [(.term, t), (.term, b), (.name, n)]⟩ => some ⟨8, [[i], [n], [b], [t]]⟩
  | .term, ⟨.letE i, [(.term, t), (.term, v), (.term, b), (.name, n)]⟩ => some ⟨9, [[i], [n], [b], [v], [t]]⟩
  | .term, ⟨.nat (.small n), []⟩ => some ⟨10, [[n]]⟩
  | .term, ⟨.nat (.big n), []⟩ => some ⟨11, [n.reverse]⟩
  | .term, ⟨.text s, []⟩ => some ⟨12, [s.reverse]⟩
  | .term, ⟨.mdata, [(.term, e)]⟩ => some ⟨13, [[e]]⟩
  | .term, ⟨.proj i, [(.term, e), (.name, s)]⟩ => some ⟨14, [[i], [s], [e]]⟩
  | _, _ => none

/-- What the fields of an entry of this kind say. -/
def cooked : Kind → Raw → Option Entry
  | .name, ⟨1, [[p], [h], s]⟩ => some ⟨.str s.reverse h, [(.name, p)]⟩
  | .name, ⟨2, [[p], [h], [n]]⟩ => some ⟨.num (.small n) h, [(.name, p)]⟩
  | .name, ⟨3, [[p], [h], n]⟩ => some ⟨.num (.big n.reverse) h, [(.name, p)]⟩
  | .level, ⟨1, [[a]]⟩ => some ⟨.succ, [(.level, a)]⟩
  | .level, ⟨2, [[b], [a]]⟩ => some ⟨.max, [(.level, a), (.level, b)]⟩
  | .level, ⟨3, [[b], [a]]⟩ => some ⟨.imax, [(.level, a), (.level, b)]⟩
  | .level, ⟨4, [[n]]⟩ => some ⟨.param, [(.name, n)]⟩
  | .level, ⟨5, [[n]]⟩ => some ⟨.levelMVar, [(.name, n)]⟩
  | .term, ⟨1, [[i]]⟩ => some ⟨.bvar i, []⟩
  | .term, ⟨3, [[n]]⟩ => some ⟨.mvar, [(.name, n)]⟩
  | .term, ⟨4, [[l]]⟩ => some ⟨.sort, [(.level, l)]⟩
  | .term, ⟨5, [[n], ls]⟩ => some ⟨.const, (.name, n) :: ls.reverse.map (.level, ·)⟩
  | .term, ⟨6, [[a], [f]]⟩ => some ⟨.app, [(.term, f), (.term, a)]⟩
  | .term, ⟨7, [[i], [n], [b], [t]]⟩ => some ⟨.lam i, [(.term, t), (.term, b), (.name, n)]⟩
  | .term, ⟨8, [[i], [n], [b], [t]]⟩ => some ⟨.pi i, [(.term, t), (.term, b), (.name, n)]⟩
  | .term, ⟨9, [[i], [n], [b], [v], [t]]⟩ => some ⟨.letE i, [(.term, t), (.term, v), (.term, b), (.name, n)]⟩
  | .term, ⟨10, [[n]]⟩ => some ⟨.nat (.small n), []⟩
  | .term, ⟨11, [n]⟩ => some ⟨.nat (.big n.reverse), []⟩
  | .term, ⟨12, [s]⟩ => some ⟨.text s.reverse, []⟩
  | .term, ⟨13, [[e]]⟩ => some ⟨.mdata, [(.term, e)]⟩
  | .term, ⟨14, [[i], [s], [e]]⟩ => some ⟨.proj i, [(.term, e), (.name, s)]⟩
  | _, _ => none

theorem levels_back : ∀ {ls : List No}, ls.all (·.1 = .level) = true → (ls.map (·.2)).map (Prod.mk Kind.level) = ls
  | [], _ => rfl
  | (k, n) :: ls, h => by
    have h := Bool.and_eq_true_iff.mp h
    have hk : k = .level := of_decide_eq_true h.1
    show (Kind.level, n) :: _ = _
    rw [levels_back h.2, hk]

/-- What the fields of an entry say is the entry. -/
theorem cooked_raw {k : Kind} {e : Entry} {r : Raw} (h : raw k e = some r) : cooked k r = some e := by
  unfold raw at h
  split at h
  case h_12 n ls =>
    split at h
    · next hl =>
      cases h
      show some (Node.mk Label.const ((Kind.name, n) :: ((ls.map (·.2)).reverse.reverse.map (Prod.mk Kind.level)))) = _
      rw [List.reverse_reverse, levels_back hl]
    · cases h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h; simp only [cooked, List.reverse_reverse])

/-! ### The text in bytes -/

/-- The bytes of a section, the last one written first. -/
def section_ (k : Kind) (es : List Entry) : Option Bytes := do
  let rs ← es.mapM (raw k)
  if rs.all (·.fits (format k)) then some (rs.flatMap (·.write (format k))) else none

/-- That many entries of a section. -/
def entries (k : Kind) (n : Nat) (bs : Bytes) : Option (List Entry) := do
  let rs ← readAll (format k) n bs
  rs.mapM (cooked k)

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, as.mapM f = some bs →
    bs.length = as.length ∧ ∀ {γ : Type} {g : β → Option γ} {h : α → γ}, (∀ a b, f a = some b → g b = some (h a)) → bs.mapM g = some (as.map h)
  | [], bs, h => by
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  | a :: as, bs, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases has : as.mapM f with
      | none => rw [has] at h; cases h
      | some cs =>
        rw [has] at h
        cases h
        have ⟨len, ih⟩ := mapM_some has
        refine ⟨congrArg (· + 1) len, fun hg => ?_⟩
        rw [List.mapM_cons, hg a b ha, ih hg]
        rfl

/-- **A section that's read is the one that was written.** -/
theorem entries_section {k : Kind} {es : List Entry} {bs : Bytes} (h : section_ k es = some bs) : entries k es.length bs = some es := by
  unfold section_ at h
  cases hr : es.mapM (raw k) with
  | none => rw [hr] at h; cases h
  | some rs =>
    rw [hr] at h
    change (if rs.all (·.fits (format k)) then some (rs.flatMap (·.write (format k))) else none) = some bs at h
    split at h
    · next hf =>
      cases h
      have ⟨len, back⟩ := mapM_some hr
      unfold entries
      rw [← len, readAll_write hf]
      have := back (g := cooked k) (h := id) fun a b => cooked_raw
      rwa [List.map_id] at this
    · cases h

/-! ### The turns -/

/-- An entry's parts come before it: names before all levels, these before all terms, and those of a kind in their order. -/
def rank : Kind → Nat
  | .name => 0
  | .level => 1
  | .term => 2

def earlier (p q : No) : Bool := rank p.1 < rank q.1 || p.1 = q.1 && p.2 < q.2

/-- The entries of a kind, the last one first; and then the one that isn't written. -/
def turnsOf (k : Kind) : Nat → List No
  | 0 => [(k, 0)]
  | n + 1 => (k, n + 1) :: turnsOf k n

def turns (t : Text) : List No :=
  turnsOf .term t.terms.length ++ (turnsOf .level t.levels.length ++ turnsOf .name t.names.length)

/-- Whether each entry's parts are before it. (`Claims::claim` asks this of a part of the entry's own kind, and of no other: those are looked
for among the entries that are there.) -/
def ordered (t : Text) : Bool :=
  [Kind.name, .level, .term].all fun k =>
    (List.range (t.of k).length).all fun i => match nth (t.of k) (i + 1) with
      | some e => e.parts.all fun q => earlier q (k, i + 1) && q.2 ≤ (t.of q.1).length
      | none => true

theorem mem_turnsOf {k : Kind} {q : No} : ∀ {n}, q ∈ turnsOf k n ↔ q.1 = k ∧ q.2 ≤ n
  | 0 => by
    unfold turnsOf
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ ⟨rfl, Nat.le_refl _⟩, fun ⟨h, l⟩ => Prod.ext h (Nat.le_zero.mp l)⟩
  | n + 1 => by
    unfold turnsOf
    rw [List.mem_cons, mem_turnsOf]
    constructor
    · rintro (h | ⟨h, l⟩)
      · exact h ▸ ⟨rfl, Nat.le_refl _⟩
      · exact ⟨h, Nat.le_succ_of_le l⟩
    · rintro ⟨h, l⟩
      cases Nat.lt_or_eq_of_le l with
      | inl l => exact .inr ⟨h, Nat.le_of_lt_succ l⟩
      | inr l => exact .inl (Prod.ext h l)

/-- One kind after another. -/
theorem inOrder_append {text : No → Option Entry} {rest : List No} (k : Kind) : ∀ {n : Nat}, InOrder text rest →
    (∀ m, m ≤ n → ∀ e, text (k, m) = some e → ∀ q ∈ e.parts, (q.1 = k ∧ q.2 < m) ∨ q ∈ rest) → InOrder text (turnsOf k n ++ rest)
  | 0, hr, h => ⟨fun e he q hq => (h 0 (Nat.le_refl _) e he q hq).elim (fun h => absurd h.2 (Nat.not_lt_zero _)) id, hr⟩
  | n + 1, hr, h => by
    refine ⟨fun e he q hq => ?_, inOrder_append k hr fun m hm => h m (Nat.le_succ_of_le hm)⟩
    refine List.mem_append.mpr ((h (n + 1) (Nat.le_refl _) e he q hq).imp (fun h => ?_) id)
    exact mem_turnsOf.mpr ⟨h.1, Nat.le_of_lt_succ h.2⟩

theorem mem_turns {t : Text} {q : No} : q ∈ turns t ↔ q.2 ≤ (t.of q.1).length := by
  unfold turns
  rw [List.mem_append, List.mem_append, mem_turnsOf, mem_turnsOf, mem_turnsOf]
  obtain ⟨k, n⟩ := q
  cases k
  · constructor
    · rintro (h | h | h)
      · exact nomatch h.1
      · exact nomatch h.1
      · exact h.2
    · exact fun h => .inr (.inr ⟨rfl, h⟩)
  · constructor
    · rintro (h | h | h)
      · exact nomatch h.1
      · exact h.2
      · exact nomatch h.1
    · exact fun h => .inr (.inl ⟨rfl, h⟩)
  · constructor
    · rintro (h | h | h)
      · exact h.2
      · exact nomatch h.1
      · exact nomatch h.1
    · exact fun h => .inl ⟨rfl, h⟩

theorem parts_earlier {t : Text} (h : ordered t = true) {p : No} {e : Entry} (he : t.at p = some e) :
    ∀ q ∈ e.parts, earlier q p = true ∧ q ∈ turns t := by
  have written {k : Kind} {n : Nat} (hn : nth (t.of k) n = some e) : ∀ q ∈ e.parts, earlier q (k, n) = true ∧ q ∈ turns t := by
    have hk := List.all_eq_true.mp h k (by cases k <;> decide)
    have ⟨pos, le⟩ := nth_length hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos pos).symm⟩
    have hm := List.all_eq_true.mp hk m (List.mem_range.mpr le)
    rw [hn] at hm
    intro q hq
    have := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm q hq)
    exact ⟨this.1, mem_turns.mpr (of_decide_eq_true this.2)⟩
  have none_ : e.parts = [] → ∀ q ∈ e.parts, earlier q p = true ∧ q ∈ turns t := fun h q hq => by rw [h] at hq; cases hq
  obtain ⟨k, n⟩ := p
  cases n with
  | zero => cases k with
    | name => cases he; exact none_ rfl
    | level => cases he; exact none_ rfl
    | term => exact written he
  | succ n => cases k <;> exact written he

theorem turns_inOrder {t : Text} (h : ordered t = true) : InOrder t.at (turns t) := by
  have none_ : InOrder t.at [] := trivial
  have names : InOrder t.at (turnsOf .name t.names.length) := by
    have := inOrder_append (text := t.at) (rest := []) .name (n := t.names.length) none_ fun m _ e he q hq => by
      have he := (parts_earlier h he q hq).1
      obtain ⟨k, n⟩ := q
      cases k <;> simp [earlier, rank] at he
      exact .inl ⟨rfl, he⟩
    rwa [List.append_nil] at this
  have levels : InOrder t.at (turnsOf .level t.levels.length ++ turnsOf .name t.names.length) :=
    inOrder_append .level names fun m _ e he q hq => by
      have ⟨he, hm⟩ := parts_earlier h he q hq
      have hm := mem_turns.mp hm
      obtain ⟨k, n⟩ := q
      cases k <;> simp [earlier, rank] at he
      · exact .inr (mem_turnsOf.mpr ⟨rfl, hm⟩)
      · exact .inl ⟨rfl, he⟩
  exact inOrder_append .term levels fun m _ e he q hq => by
    have ⟨he, hm⟩ := parts_earlier h he q hq
    have hm := mem_turns.mp hm
    obtain ⟨k, n⟩ := q
    cases k <;> simp [earlier, rank] at he
    · exact .inr (List.mem_append.mpr (.inr (mem_turnsOf.mpr ⟨rfl, hm⟩)))
    · exact .inr (List.mem_append.mpr (.inl (mem_turnsOf.mpr ⟨rfl, hm⟩)))
    · exact .inl ⟨rfl, he⟩

/-! ### What's kept -/

/-- `Text`, and which entries the names and terms are that it was written for: each section's bytes, and how many entries it has. -/
structure Kept where
  parts : List No
  names : Nat × Bytes
  levels : Nat × Bytes
  terms : Nat × Bytes

/-- `Fingerprints::finish`, after these were written. (The checks at the end never fail: they're what a text that's written has. Where one
did, nothing would be kept.) -/
def keepAll (store : Store) (depth : Nat) (ps : List No) : Option Kept := do
  let (ns, w) ← writeAll store depth ps {}
  let t := w.text
  let names ← section_ .name t.names
  let levels ← section_ .level t.levels
  let terms ← section_ .term t.terms
  if ordered t && ns.all (fun n => n.2 ≤ (t.of n.1).length) then
    some ⟨ns, (t.names.length, names), (t.levels.length, levels), (t.terms.length, terms)⟩
  else none

/-- `Text::is_said`: whether these objects say the first of the names and terms that it was written for. -/
def Kept.isSaid {At : Type} [DecidableEq At] (s : Kept) (heap : At → Option (Node Label At)) (as : List At) : Bool :=
  match entries .name s.names.1 s.names.2, entries .level s.levels.1 s.levels.2, entries .term s.terms.1 s.terms.2 with
  | some names, some levels, some terms =>
    let t : Text := ⟨names, levels, terms⟩
    walk t.at heap (turns t) (s.parts.zip as)
  | _, _, _ => false

/-- An entry says one thing, so what the text and the store say of a part is the same. -/
theorem same_trans {P Q At : Type} {text : P → Option (Node Label P)} {store : Q → Option (Node Label Q)}
    {heap : At → Option (Node Label At)} {p : P} {q : Q} {a : At} (h : Same text store p q) : Same text heap p a ↔ Same store heap q a := by
  obtain ⟨t, tp, tq⟩ := h
  constructor
  · rintro ⟨u, up, ua⟩
    exact ⟨u, up.one tp ▸ tq, ua⟩
  · rintro ⟨u, uq, ua⟩
    exact ⟨u, uq.one tq ▸ tp, ua⟩

theorem zip_same {P Q At : Type} (R : P → Q → Prop) (S : P → At → Prop) (T : Q → At → Prop) (hR : ∀ p q a, R p q → (S p a ↔ T q a)) :
    ∀ {ps : List P} {qs : List Q} {as : List At}, ps.length = qs.length → (∀ c ∈ ps.zip qs, R c.1 c.2) →
      ((∀ c ∈ ps.zip as, S c.1 c.2) ↔ ∀ c ∈ qs.zip as, T c.1 c.2)
  | [], [], _, _, _ => Iff.intro (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | _ :: _, _ :: _, [], _, _ => Iff.intro (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  | p :: ps, q :: qs, a :: as, len, h => by
    have ih := zip_same R S T hR (ps := ps) (qs := qs) (as := as) (Nat.succ.inj len) fun c hc => h c (.tail _ hc)
    have one := hR p q a (h (p, q) (.head _))
    show (∀ c ∈ (p, a) :: ps.zip as, _) ↔ ∀ c ∈ (q, a) :: qs.zip as, _
    rw [List.forall_mem_cons, List.forall_mem_cons, ih]
    exact and_congr one Iff.rfl

/-- **What's kept of some names and terms is said by just the objects that stand for them.** `store`: the kernel's, whatever numbers its terms
have; `heap`: any objects, whatever they share. -/
theorem kept_iff {At : Type} [DecidableEq At] {store : Store} {depth : Nat} {ps : List No} {s : Kept} (h : keepAll store depth ps = some s)
    (heap : At → Option (Node Label At)) (as : List At) : s.isSaid heap as = true ↔ ∀ c ∈ ps.zip as, Same store heap c.1 c.2 := by
  unfold keepAll at h
  cases hw : writeAll store depth ps {} with
  | none => rw [hw] at h; cases h
  | some r =>
  obtain ⟨ns, w⟩ := r
  rw [hw] at h
  cases hn : section_ .name w.text.names with
  | none => simp [hn] at h
  | some names =>
  cases hl : section_ .level w.text.levels with
  | none => simp [hn, hl] at h
  | some levels =>
  cases ht : section_ .term w.text.terms with
  | none => simp [hn, hl, ht] at h
  | some terms =>
  simp only [Option.bind_eq_bind, Option.bind_some, hn, hl, ht] at h
  split at h
  · next hc =>
    cases h
    have hc := Bool.and_eq_true_iff.mp hc
    have ⟨_, _, len, each⟩ := writeAll_right nothing_right hw
    unfold Kept.isSaid
    simp only [entries_section hn, entries_section hl, entries_section ht]
    rw [← zip_same (Same w.text.at store) (Same w.text.at heap) (Same store heap) (fun _ _ _ h => same_trans h) (as := as) len each]
    constructor
    · exact walk_sound
    · intro h
      refine walk_complete (turns_inOrder hc.1) fun p hp => ⟨mem_turns.mpr ?_, h p hp⟩
      exact of_decide_eq_true (List.all_eq_true.mp hc.2 p.1 (List.of_mem_zip hp).1)
  · cases h

/-! ### A constant -/

/-- What a constant is without its parts (`Shape`): its kind, its flags, and how long each of its lists is: its universe parameters, the
declaration's constants, its constructors, its rules (`flags`, engines/slean-kernel/src/fingerprint.rs). -/
structure Shape where
  /-- 0 is an axiom, 1 a definition, 2 a theorem, 3 an opaque constant, and so on (`ConstantInfo`). -/
  kind : Nat
  flags : List Nat
  lists : List Nat
  deriving DecidableEq, Repr

/-- The axiom that stands for such a constant where its value isn't shown: unsafe unless that is safe. (A definition's first flag is its
safety, of which 1 is safe.) -/
def Shape.shownAs : Shape → Option Shape
  | ⟨1, safety :: _, params :: _⟩ => some ⟨0, [if safety = 1 then 0 else 1], [params, 0, 0, 0]⟩
  | ⟨2, _, params :: _⟩ => some ⟨0, [0], [params, 0, 0, 0]⟩
  | ⟨3, isUnsafe :: _, params :: _⟩ => some ⟨0, [isUnsafe], [params, 0, 0, 0]⟩
  | _ => none

/-- A constant: what it is without its parts, its counts, its names and terms but for its value (`parts`), and that one. -/
structure Constant (P : Type) where
  shape : Shape
  counts : List Nat
  parts : List P
  value : Option P

/-- Whether two are one: they have one shape, the same counts, and names and terms that are the same. -/
def Constant.Same {P At : Type} (text : P → Option (Node Label P)) (heap : At → Option (Node Label At)) (c : Constant P) (d : Constant At) :
    Prop :=
  c.shape = d.shape ∧ c.counts = d.counts ∧ c.parts.length = d.parts.length ∧ (∀ p ∈ c.parts.zip d.parts, KernelSaid.Same text heap p.1 p.2) ∧
    match c.value, d.value with
    | some v, some w => KernelSaid.Same text heap v w
    | none, none => True
    | _, _ => False

/-- `Said`. -/
structure Said where
  shape : Shape
  counts : List Nat
  statement : Kept
  value : Option Kept

/-- `Fingerprints::keeping`. -/
def keep (store : Store) (depth : Nat) (c : Constant No) : Option Said := do
  let statement ← keepAll store depth c.parts
  match c.value with
  | none => some ⟨c.shape, c.counts, statement, none⟩
  | some v => do
    let value ← keepAll store depth [v]
    some ⟨c.shape, c.counts, statement, some value⟩

section
variable {At : Type} [DecidableEq At]

/-- `Said::is_said`. -/
def Said.isSaid (s : Said) (heap : At → Option (Node Label At)) (d : Constant At) : Bool :=
  s.shape = d.shape && (s.counts = d.counts && (s.statement.parts.length = d.parts.length && (s.statement.isSaid heap d.parts &&
    match s.value, d.value with
    | some t, some v => t.isSaid heap [v]
    | none, none => true
    | _, _ => false)))

/-- `Said::is_shown_by`: whether `d` is the axiom that stands for this one. An axiom's parts are its name, its universe parameters and its
type, and each constant's first ones are these. -/
def Said.isShownBy (s : Said) (heap : At → Option (Node Label At)) (d : Constant At) : Bool :=
  s.shape.shownAs = some d.shape && s.statement.isSaid heap d.parts

theorem keep_some {store : Store} {depth : Nat} {c : Constant No} {s : Said} (h : keep store depth c = some s) :
    s.shape = c.shape ∧ s.counts = c.counts ∧ keepAll store depth c.parts = some s.statement ∧
      (match c.value with | none => s.value = none | some v => ∃ t, s.value = some t ∧ keepAll store depth [v] = some t) := by
  unfold keep at h
  cases hs : keepAll store depth c.parts with
  | none => rw [hs] at h; cases h
  | some statement =>
    rw [hs] at h
    cases hv : c.value with
    | none =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some v =>
      cases ht : keepAll store depth [v] with
      | none => simp [hv, ht] at h
      | some t =>
        simp only [hv, ht, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        exact ⟨rfl, rfl, rfl, t, rfl, ht⟩

theorem kept_length {store : Store} {depth : Nat} {ps : List No} {s : Kept} (h : keepAll store depth ps = some s) :
    s.parts.length = ps.length := by
  unfold keepAll at h
  cases hw : writeAll store depth ps {} with
  | none => rw [hw] at h; cases h
  | some r =>
  obtain ⟨ns, w⟩ := r
  rw [hw] at h
  cases hn : section_ .name w.text.names with
  | none => simp [hn] at h
  | some names =>
  cases hl : section_ .level w.text.levels with
  | none => simp [hn, hl] at h
  | some levels =>
  cases ht : section_ .term w.text.terms with
  | none => simp [hn, hl, ht] at h
  | some terms =>
  simp only [Option.bind_eq_bind, Option.bind_some, hn, hl, ht] at h
  split at h
  · cases h
    exact (writeAll_right nothing_right hw).2.2.1
  · cases h

/-- **A constant that the kernel read is said by just the objects that are it.** -/
theorem said_iff {store : Store} {depth : Nat} {c : Constant No} {s : Said} (h : keep store depth c = some s)
    (heap : At → Option (Node Label At)) (d : Constant At) : s.isSaid heap d = true ↔ c.Same store heap d := by
  obtain ⟨hshape, hcounts, hparts, hvalue⟩ := keep_some h
  unfold Said.isSaid Constant.Same
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hshape, hcounts, kept_length hparts, kept_iff hparts]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  cases hv : c.value with
  | none =>
    rw [hv] at hvalue
    rw [hvalue]
    cases d.value with
    | none => exact ⟨fun _ => trivial, fun _ => rfl⟩
    | some w => exact Iff.intro (fun h => nomatch h) (fun h => False.elim h)
  | some v =>
    rw [hv] at hvalue
    obtain ⟨t, hs, ht⟩ := hvalue
    rw [hs]
    cases d.value with
    | none => exact Iff.intro (fun h => nomatch h) (fun h => False.elim h)
    | some w =>
      show t.isSaid heap [w] = true ↔ Same store heap v w
      rw [kept_iff ht]
      exact ⟨fun h => h (v, w) (.head _), fun h c hc => by cases hc with | head => exact h | tail _ hc => cases hc⟩

/-- **And its axiom by those that are that.** -/
theorem shown_iff {store : Store} {depth : Nat} {c : Constant No} {s : Said} (h : keep store depth c = some s)
    (heap : At → Option (Node Label At)) (d : Constant At) :
    s.isShownBy heap d = true ↔ c.shape.shownAs = some d.shape ∧ ∀ p ∈ c.parts.zip d.parts, Same store heap p.1 p.2 := by
  obtain ⟨hshape, _, hparts, _⟩ := keep_some h
  unfold Said.isShownBy
  rw [Bool.and_eq_true, hshape, kept_iff hparts, decide_eq_true_eq]

end

#print axioms said_iff
#print axioms shown_iff

end KernelSaid
