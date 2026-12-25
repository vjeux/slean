/-!
What the kernel read of a constant is kept as a text, and somebody's objects are held against it later (`Text::is_said`,
engines/slean-kernel/src/said.rs). The text has entries, each a node whose parts are other entries; the objects are nodes too, whose parts are
objects. The walk gives each entry its turn, those with parts before their parts: each object that was claimed to say the entry is held
against it, and what the object's parts would have to say is claimed. `walk_sound`: after a yes, each object claimed stands for the very term
that its entry says. `walk_complete`: and if they all do, it's a yes.
-/

namespace KernelSaid

/-- A node whose parts are `P`s; its label is all else that it says. -/
structure Node (Label P : Type) where
  label : Label
  parts : List P
  deriving DecidableEq, Repr

/-- A term, a level or a name, with all that's below it. -/
inductive Tree (Label : Type) where
  | node (label : Label) (parts : List (Tree Label))

variable {Label P At : Type}

/-- The object, or the entry, `a` stands for this tree: `heap a` is the node there. -/
inductive Stands (heap : At → Option (Node Label At)) : At → Tree Label → Prop where
  | node {a : At} {o : Node Label At} {ts : List (Tree Label)} (there : heap a = some o) (len : o.parts.length = ts.length)
      (each : ∀ i (h : i < o.parts.length), Stands heap o.parts[i] (ts[i]'(len ▸ h))) : Stands heap a (.node o.label ts)

/-- The object `a` stands for what the entry `p` says. -/
def Same (text : P → Option (Node Label P)) (heap : At → Option (Node Label At)) (p : P) (a : At) : Prop :=
  ∃ t, Stands text p t ∧ Stands heap a t

/-- Claims: that the object says the entry. -/
abbrev Claims (P At : Type) := List (P × At)

/-- Each of these once. -/
def once [DecidableEq At] : List At → List At
  | [] => []
  | a :: as => if a ∈ as then once as else a :: once as

section
variable [DecidableEq Label] (text : P → Option (Node Label P)) (heap : At → Option (Node Label At))

/-- The object `a` held against the entry `p`: `none` is a no, else what its parts have to say. -/
def hold (p : P) (a : At) : Option (Claims P At) :=
  match text p, heap a with
  | some e, some o => if e.label = o.label ∧ e.parts.length = o.parts.length then some (e.parts.zip o.parts) else none
  | _, _ => none

/-- The same of each of these objects. -/
def holdAll (p : P) : List At → Option (Claims P At)
  | [] => some []
  | a :: as => match hold text heap p a, holdAll p as with
    | some c, some cs => some (c ++ cs)
    | _, _ => none

/-- The entries `turns`, one after the other. No claim may be left. (The code refuses one at once whose turn has passed.) -/
def walk [DecidableEq P] [DecidableEq At] : List P → Claims P At → Bool
  | [], claims => claims.isEmpty
  | p :: turns, claims =>
    match holdAll text heap p (once ((claims.filter (·.1 = p)).map (·.2))) with
    | some new => walk turns (new ++ claims.filter (·.1 ≠ p))
    | none => false

end

/-! ### The proof -/

/-- Nothing stands for two trees. -/
theorem Stands.one {heap : At → Option (Node Label At)} {a : At} {s t : Tree Label} (h : Stands heap a s) (k : Stands heap a t) : s = t := by
  induction h generalizing t with
  | @node a o ts there len _ ih =>
    generalize ha : a = b at k
    cases k with
    | @node _ o' us there' len' each' =>
      subst ha
      cases there.symm.trans there'
      congr 1
      exact List.ext_getElem (len.symm.trans len') fun i hi _ => ih i (len ▸ hi) (each' i (len ▸ hi))

theorem mem_once [DecidableEq At] {a : At} : ∀ {as : List At}, a ∈ once as ↔ a ∈ as
  | [] => Iff.rfl
  | b :: as => by
    unfold once
    have ih := mem_once (a := a) (as := as)
    split
    · next h => rw [ih, List.mem_cons]; exact ⟨.inr, fun | .inl e => e ▸ h | .inr h => h⟩
    · next => rw [List.mem_cons, List.mem_cons, ih]

/-- Trees for the parts, all at once. -/
theorem parts_of {Q : Type} {holds : Q → Tree Label → Prop} : ∀ {ps : List Q}, (∀ p ∈ ps, ∃ t, holds p t) →
    ∃ ts : List (Tree Label), ∃ len : ps.length = ts.length, ∀ i (h : i < ps.length), holds ps[i] (ts[i]'(len ▸ h))
  | [], _ => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | p :: ps, h => by
    obtain ⟨t, ht⟩ := h p (.head _)
    obtain ⟨ts, len, each⟩ := parts_of fun q hq => h q (.tail _ hq)
    refine ⟨t :: ts, congrArg (· + 1) len, fun i hi => ?_⟩
    cases i with
    | zero => exact ht
    | succ i => exact each i (Nat.lt_of_succ_lt_succ hi)

/-- Two nodes with one label, each of whose parts stands for what the other's does. -/
theorem same_of_parts {text : P → Option (Node Label P)} {heap : At → Option (Node Label At)} {p : P} {a : At} {e o}
    (he : text p = some e) (ho : heap a = some o) (label : e.label = o.label) (len : e.parts.length = o.parts.length)
    (h : ∀ c ∈ e.parts.zip o.parts, Same text heap c.1 c.2) : Same text heap p a := by
  obtain ⟨ts, tlen, each⟩ := parts_of (holds := fun (c : P × At) t => Stands text c.1 t ∧ Stands heap c.2 t) h
  have zlen : (e.parts.zip o.parts).length = e.parts.length := by rw [List.length_zip, ← len, Nat.min_self]
  have elen : e.parts.length = ts.length := zlen ▸ tlen
  refine ⟨.node e.label ts, .node he elen fun i hi => ?_, label ▸ .node ho (len ▸ elen) fun i hi => ?_⟩
  · have := (each i (zlen ▸ hi)).1
    rwa [List.getElem_zip] at this
  · have := (each i (zlen ▸ len ▸ hi)).2
    rwa [List.getElem_zip] at this

section
variable [DecidableEq Label] {text : P → Option (Node Label P)} {heap : At → Option (Node Label At)}

theorem hold_some {p : P} {a : At} {c : Claims P At} (h : hold text heap p a = some c) :
    ∃ e o, text p = some e ∧ heap a = some o ∧ e.label = o.label ∧ e.parts.length = o.parts.length ∧ c = e.parts.zip o.parts := by
  unfold hold at h
  split at h
  · next e o he ho =>
    split at h
    · next hs => exact ⟨e, o, he, ho, hs.1, hs.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- What the parts have to say is needed. -/
theorem hold_of_same {p : P} {a : At} (h : Same text heap p a) :
    ∃ (e : Node Label P) (o : Node Label At), text p = some e ∧ hold text heap p a = some (e.parts.zip o.parts) ∧
      ∀ c ∈ e.parts.zip o.parts, Same text heap c.1 c.2 := by
  obtain ⟨t, hp, ha⟩ := h
  cases hp with
  | @node _ e ts he elen eeach =>
    generalize ht : Tree.node e.label ts = t at ha
    cases ha with
    | @node _ o us ho olen oeach =>
      injection ht with label ht
      subst ht
      have len : e.parts.length = o.parts.length := elen.trans olen.symm
      refine ⟨e, o, he, ?_, fun c hc => ?_⟩
      · unfold hold
        rw [he, ho]
        exact ite_eq_left ⟨label, len⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < e.parts.length := Nat.lt_of_lt_of_le (List.length_zip ▸ hi) (Nat.min_le_left ..)
        rw [List.getElem_zip]
        exact ⟨_, eeach i hi', oeach i (len ▸ hi')⟩

theorem holdAll_some {p : P} : ∀ {as : List At} {cs : Claims P At}, holdAll text heap p as = some cs →
    ∀ a ∈ as, ∃ c, hold text heap p a = some c ∧ ∀ q ∈ c, q ∈ cs
  | b :: as, cs, h, a, ha => by
    unfold holdAll at h
    split at h
    · next c cs' hc hcs =>
      cases h
      cases ha with
      | head => exact ⟨c, hc, fun q hq => List.mem_append_left _ hq⟩
      | tail _ ha =>
        obtain ⟨d, hd, sub⟩ := holdAll_some hcs a ha
        exact ⟨d, hd, fun q hq => List.mem_append_right _ (sub q hq)⟩
    · cases h

theorem holdAll_of {p : P} {good : P × At → Prop} : ∀ {as : List At}, (∀ a ∈ as, ∃ c, hold text heap p a = some c ∧ ∀ q ∈ c, good q) →
    ∃ cs, holdAll text heap p as = some cs ∧ ∀ q ∈ cs, good q
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | a :: as, h => by
    obtain ⟨c, hc, gc⟩ := h a (.head _)
    obtain ⟨cs, hcs, gcs⟩ := holdAll_of fun b hb => h b (.tail _ hb)
    refine ⟨c ++ cs, by unfold holdAll; rw [hc, hcs], fun q hq => ?_⟩
    exact (List.mem_append.mp hq).elim (gc q) (gcs q)

variable [DecidableEq P] [DecidableEq At]

theorem mem_now {p : P} {a : At} {claims : Claims P At} : a ∈ once ((claims.filter (·.1 = p)).map (·.2)) ↔ (p, a) ∈ claims := by
  rw [mem_once, List.mem_map]
  constructor
  · rintro ⟨⟨q, b⟩, h, rfl⟩
    have := List.mem_filter.mp h
    have hq : q = p := of_decide_eq_true this.2
    exact hq ▸ this.1
  · exact fun h => ⟨(p, a), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

/-- **A yes is right,** whatever the text and the turns are: each object claimed stands for the term that its entry says. -/
theorem walk_sound : ∀ {turns : List P} {claims : Claims P At}, walk text heap turns claims = true → ∀ c ∈ claims, Same text heap c.1 c.2
  | [], claims, h, c, hc => by
    rw [List.isEmpty_iff.mp h] at hc
    cases hc
  | p :: turns, claims, h, (q, a), hc => by
    unfold walk at h
    split at h
    · next new hnew =>
      have ih := walk_sound h
      by_cases e : q = p
      · cases e
        obtain ⟨c, hh, sub⟩ := holdAll_some hnew a (mem_now.mpr hc)
        obtain ⟨e, o, he, ho, label, len, rfl⟩ := hold_some hh
        exact same_of_parts he ho label len fun d hd => ih d (List.mem_append_left _ (sub d hd))
      · exact ih _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hc, decide_eq_true e⟩))
    · cases h

/-- The turn of an entry's parts comes after its own. -/
def InOrder (text : P → Option (Node Label P)) : List P → Prop
  | [] => True
  | p :: turns => (∀ e, text p = some e → ∀ q ∈ e.parts, q ∈ turns) ∧ InOrder text turns

/-- **A no is right too,** where each entry has its turn before its parts have theirs. -/
theorem walk_complete : ∀ {turns : List P} {claims : Claims P At}, InOrder text turns → (∀ c ∈ claims, c.1 ∈ turns ∧ Same text heap c.1 c.2) →
    walk text heap turns claims = true
  | [], claims, _, h => by
    cases claims with
    | nil => rfl
    | cons c _ => exact nomatch (h c (.head _)).1
  | p :: turns, claims, order, h => by
    unfold walk
    obtain ⟨new, hnew, good⟩ := holdAll_of (text := text) (heap := heap) (p := p) (good := fun c => c.1 ∈ turns ∧ Same text heap c.1 c.2)
      (as := once ((claims.filter (·.1 = p)).map (·.2))) fun a ha => by
        obtain ⟨e, o, he, hh, each⟩ := hold_of_same (h _ (mem_now.mp ha)).2
        exact ⟨_, hh, fun c hc => ⟨order.1 e he _ (List.of_mem_zip hc).1, each c hc⟩⟩
    rw [hnew]
    refine walk_complete order.2 fun c hc => (List.mem_append.mp hc).elim (good c) fun hc => ?_
    have hc := List.mem_filter.mp hc
    have hp := h c hc.1
    exact ⟨(List.mem_cons.mp hp.1).resolve_left (of_decide_eq_true hc.2), hp.2⟩

end

end KernelSaid
