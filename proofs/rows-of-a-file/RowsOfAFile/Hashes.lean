import RowsOfAFile.Whole
import RowsOfAFile.Begins

/-!
# The hash of a name

`name_hash`, `hash_alone`, `make_hashes`, `hash_of_long`, `hash_after` and `text_hash` of `read.rs`: a file doesn't say its names' hashes, they're worked out of the names' parts. Those of a piece's names are kept once many of them were asked for, those of a piece's texts once a long one was, and everybody goes on from what's kept: so whatever is kept has to be right, whoever made it.
-/

namespace RowsOfAFile

open Out

/-- What names' hashes are made of: `names::ANONYMOUS_HASH`, `names::hash` of a prefix's hash and a number, `string_hash`, and `names::BIG_NUMBER_HASH`. Nothing here goes by what these are. -/
structure Hashing where
  anonymous : Nat
  mix : Nat → Nat → Nat
  text : Bytes → Nat
  big : Nat

/-- `Form::name`. -/
def Opened.name (f : Opened) (j : Junk) (id : Nat) : Out Name := do
  match ← f.own j 0 id with
  | .name n => ok n
  | _ => no

/-- `Form::hash_after`: the hash of a name whose prefix has the hash `before`. -/
def Opened.hashAfter (f : Opened) (j : Junk) (H : Hashing) (before : Nat) : Name → Out Nat
  | .anonymous => ok H.anonymous
  | .str _ s => do
    match ← f.own j 1 s with
    | .text b => ok (H.mix before (H.text b))
    | _ => no
  | .num _ n => ok (H.mix before n)
  | .bigNum _ _ => ok (H.mix before H.big)

/-- `LONG`: a text with more bytes than that is a long one. -/
def LONG_TEXT : Nat := 256

/-- The loop in `text_hash`: the hashes of `n` of a piece's rows, from the `i`-th on. -/
def rowHashes (H : Hashing) (b : Bytes) (w : Words) : (n i : Nat) → Out (List Nat)
  | 0, _ => ok []
  | n + 1, i => do
    let row ← textRow b w i
    let l ← rowHashes H b w n (i + 1)
    ok (H.text row :: l)

/-- `Form::text_hash`, of the text `id`. A long one's hash is made with those of the others in its piece, and kept: whoever asks later finds what this gives (`proofs/RoomForBytes.lean`). `room` is whether the system has memory for them. -/
def Opened.textHash (f : Opened) (j : Junk) (H : Hashing) (room : Bool) (id : Nat) : Out Nat := do
  let a ← (if id ≥ (f.tables 1).n then no else rowAt (f.tables 1) id)
  let b ← f.bytes a.piece
  let long ← f.its 1 a.ordinal
  let w ← textWork b a.rows long (j.words (a.rows + 2))
  let text ← textRow b w a.place
  if text.length ≤ LONG_TEXT ∨ room = false then ok (H.text text) else do
    let all ← rowHashes H b w a.rows 0
    idx all a.place

/-- What a name's prefix is. -/
def Name.before : Name → Option Nat
  | .anonymous => none
  | .str p _ | .num p _ | .bigNum p _ => some p

/-- **The hash that a name has:** its prefix's, and what's behind it. The name 0 is the anonymous one. -/
def Opened.hashOf (f : Opened) (j : Junk) (H : Hashing) (id : Nat) : Out Nat :=
  if id = 0 then ok H.anonymous else
  match f.name j id with
  | ok n => match n.before with
    | none => ok H.anonymous
    | some p => if _h : p < id then do
        let before ← f.hashOf j H p
        f.hashAfter j H before n
      else no
  | no => no
  | panics => panics
termination_by id

/-- What the room says of the hashes when somebody looks, by the number of the look: nothing, or that of a name. Between two looks others may have put some there. (And what else is asked that others change, by a number that no name has: how many pieces have their hashes, `Form::hashed`, and
how many parts are gone through before the count of these, `Form::long`, says that it's enough: whatever these say.) -/
abbrev Looks := Nat → Nat → Option Nat

/-- The loop in `hash_alone` from the name `at_` on, `rounds` more: what's given back is the hash of the last one, the names that were gone through behind it, and the next look; or that so many were gone through that it's enough. `t` is the look that comes next. -/
def goUp (f : Opened) (j : Junk) (H : Hashing) (look : Looks) : (left : Nat) → (t : Nat) → (parts : List Name) → (at_ : Nat) → Out (Option (Nat × List Name) × Nat)
  | left, t, parts, at_ => match look t at_ with
    | some hash => ok (some (hash, parts), t + 1)
    | none => do
      let n ← f.name j at_
      match n.before with
      | none => ok (some (H.anonymous, parts), t + 1)
      | some p => match left with
        | 0 => ok (none, t + 1)
        | left + 1 => goUp f j H look left (t + 1) (n :: parts) p

/-- `for name in parts.into_iter().rev() { hash = self.hash_after(hash, name)? }`. -/
def goDown (f : Opened) (j : Junk) (H : Hashing) : (hash : Nat) → List Name → Out Nat
  | hash, [] => ok hash
  | hash, n :: l => do
    let hash ← f.hashAfter j H hash n
    goDown f j H hash l

mutual
/-- `Form::hash_alone`, of the name `id`; `deep` is how many of these may be in each other. -/
def hashAlone (f : Opened) (j : Junk) (H : Hashing) (look : Looks) : (deep : Nat) → (t id : Nat) → Out (Nat × Nat)
  | 0, _, _ => panics
  | deep + 1, t, id => do
    let its ← (if id ≥ (f.tables 0).n then no else rowAt (f.tables 0) id)
    -- (as many as there are of them where the count never says so)
    let left := (look t ((f.tables 0).n + 1)).getD 0
    let (found, t) ← goUp f j H look left (t + 1) [] id
    match found with
    | some (hash, parts) => do ok (← goDown f j H hash parts, t)
    | none => do
      -- `hash_of_long`: `hashed` is what the look `t` says
      let from_ := (look t (f.tables 0).n).getD 0
      let t ← hashPieces f j H look deep (its.ordinal + 1 - from_) (t + 1) from_
      match look t id with
      | some hash => ok (hash, t + 1)
      | none => no

/-- The loop in `hash_of_long`: the hashes of `n` pieces, from the `ordinal`-th on. -/
def hashPieces (f : Opened) (j : Junk) (H : Hashing) (look : Looks) : (deep : Nat) → (n t ordinal : Nat) → Out Nat
  | _, 0, t, _ => ok t
  | deep, n + 1, t, ordinal => do
    let a ← firstOf (f.tables 0) ordinal
    let (_, t) ← makeHashes f j H look deep a.rows t a.first a.first H.anonymous 0 []
    hashPieces f j H look deep n t (ordinal + 1)

/-- The loop in `make_hashes`, `n` names more from the `id`-th on: the piece begins with `first`, `(p, before)` is the last prefix and its hash, and `made` are the hashes of the names before. -/
def makeHashes (f : Opened) (j : Junk) (H : Hashing) (look : Looks) : (deep : Nat) → (n t first id before p : Nat) → (made : List Nat) → Out (List Nat × Nat)
  | _, 0, t, _, _, _, _, made => ok (made, t)
  | deep, n + 1, t, first, id, before, p, made => do
    let name ← f.name j id
    let (before, p, t) ← (match name.before with
      | none => ok (before, p, t)
      | some q => if q = p then ok (before, p, t) else
        if q < first then do
          let (before, t) ← hashAlone f j H look deep t q
          ok (before, q, t)
        else do ok (← idx made (q - first), q, t))
    let hash ← f.hashAfter j H before name
    makeHashes f j H look deep n t first (id + 1) before p (made ++ [hash])
end

/-- `Form::name_hash`: `many` is whether enough names of the piece were asked for. -/
def nameHash (f : Opened) (j : Junk) (H : Hashing) (look : Looks) (deep : Nat) (many : Bool) (t id : Nat) : Out (Nat × Nat) := do
  let a ← (if id ≥ (f.tables 0).n then no else rowAt (f.tables 0) id)
  match look t id with
  | some hash => ok (hash, t + 1)
  | none => if many = false then hashAlone f j H look deep (t + 1) id else
    match makeHashes f j H look deep a.rows (t + 1) a.first a.first H.anonymous 0 [] with
    | ok (all, t) => do ok (← idx all a.place, t)
    | no => hashAlone f j H look deep (t + 1) id
    | panics => panics

/-! ## They're right -/

/-- All that somebody finds is right. -/
def RightLooks (f : Opened) (j : Junk) (H : Hashing) (look : Looks) : Prop := ∀ t id h, id < (f.tables 0).n → look t id = some h → f.hashOf j H id = ok h

theorem name_ok {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (id : Nat) : Calm (f.name j id) ∧ ∀ n, f.name j id = ok n → id < (f.tables 0).n ∧ (n.before = none → id = 0) ∧ ∀ p, n.before = some p → p < id := by
  obtain ⟨c, k⟩ := any_file_does_no_harm h j (f.checks id) (t := 0) (by decide) id
  unfold Opened.name
  constructor
  · refine calm_then c fun row _ => ?_
    split
    · exact calm_ok _
    · exact calm_no
  · intro n hn
    obtain ⟨row, h1, h2⟩ := then_ok.mp hn
    have right := k row h1
    have lt : id < (f.tables 0).n := by
      rcases Nat.lt_or_ge id (f.tables 0).n with g | g
      · exact g
      · unfold Opened.own Opened.ask at h1; rw [ite_eq_left g] at h1; cases h1
    split at h2
    · cases h2
      refine ⟨lt, fun e => right.1 ?_, fun p e => ?_⟩
      · cases n <;> simp_all [Name.before]
      · cases n <;> simp only [Name.before, Option.some.injEq, reduceCtorEq] at e
        · subst e; exact right.2 _ _ (.inl rfl)
        · subst e; exact right.2 _ _ (.inr (.inl rfl))
        · subst e; exact right.2 _ _ (.inr (.inr rfl))
    · cases h2

/-- Where each of these rows is there, all have their hashes. -/
theorem rowHashes_is {H : Hashing} {b : Bytes} {w : Words} {n i : Nat} (there : ∀ k, i ≤ k → k < i + n → ∃ x, textRow b w k = ok x) : ∃ l, rowHashes H b w n i = ok l ∧ ∀ k x, k < n → textRow b w (i + k) = ok x → l[k]? = some (H.text x) := by
  induction n generalizing i with
  | zero => exact ⟨[], rfl, fun k x lt => absurd lt (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := there i (Nat.le_refl _) (by omega)
    obtain ⟨l, hl, all⟩ := ih (i := i + 1) fun k k1 k2 => there k (by omega) (by omega)
    refine ⟨H.text x :: l, by rw [rowHashes, hx]; simp only [ok_then]; rw [hl]; rfl, fun k y lt hy => ?_⟩
    cases k with
    | zero => rw [Nat.add_zero, hx] at hy; cases hy; rfl
    | succ k => rw [List.getElem?_cons_succ]; exact all k y (by omega) (by rw [← hy]; congr 1; omega)

/-- **A text's hash is that of what the row says,** whoever has made it, whatever else is in its piece, and whatever the file is: an error where there's no such row. -/
theorem textHash_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (H : Hashing) (room : Bool) (id : Nat) : f.textHash j H room id = (do
    match ← f.own j 1 id with
    | .text b => ok (H.text b)
    | _ => no) := by
  unfold Opened.textHash Opened.own Opened.ask
  split
  · rfl
  · next lt =>
    obtain ⟨right, -⟩ := h.tables 1 (by decide)
    obtain ⟨a, i, k, r, s, e1, ar⟩ := rowAt_is right (row := id) (by omega)
    obtain ⟨-, -, inside, -, -, -, size, piece, -, -⟩ := ar.fits right
    rw [e1, show kindOf 1 = .texts from rfl]
    simp only [ok_then]
    cases hb : f.bytes a.piece with
    | no => rfl
    | panics => rfl
    | ok b =>
      have len := (h.bytes a.piece size piece).2 b hb
      have small := h.small size (List.mem_of_getElem? piece)
      simp only [ok_then]
      cases f.its 1 a.ordinal with
      | no => rfl
      | panics => rfl
      | ok long =>
        simp only [ok_then]
        obtain ⟨-, rows⟩ := texts_ok (b := b) (rows := a.rows) (long := long) (to := j.words (a.rows + 2)) (by omega) rfl
        cases hw : textWork b a.rows long (j.words (a.rows + 2)) with
        | no => rfl
        | panics => rfl
        | ok w =>
          obtain ⟨x, hx⟩ := rows w hw a.place inside
          obtain ⟨l, all, its⟩ := rowHashes_is (H := H) (b := b) (w := w) (n := a.rows) (i := 0) fun k _ k2 => rows w hw k (by omega)
          simp only [ok_then, hx]
          split
          · rfl
          · rw [all]
            exact idx_is (its a.place x inside (by rw [Nat.zero_add]; exact hx))

/-- So `hash_after`, which asks `text_hash` for a text's, is `Opened.hashAfter`. -/
theorem hashAfter_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (H : Hashing) (room : Bool) (before p s : Nat) : f.hashAfter j H before (.str p s) = (do ok (H.mix before (← f.textHash j H room s))) := by
  rw [textHash_is h, Opened.hashAfter]
  cases f.own j 1 s with
  | no => rfl
  | panics => rfl
  | ok row => cases row <;> rfl

theorem hashAfter_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (H : Hashing) (before : Nat) (n : Name) : Calm (f.hashAfter j H before n) := by
  cases n with
  | str p s =>
    unfold Opened.hashAfter
    refine calm_then (any_file_does_no_harm h j (f.checks s) (t := 1) (by decide) s).1 fun row _ => ?_
    split
    · exact calm_ok _
    · exact calm_no
  | _ => exact calm_ok _

/-- A name's hash is made of its prefix's. -/
theorem hashOf_next {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {id p : Nat} {n : Name} (hn : f.name j id = ok n) (hp : n.before = some p) : f.hashOf j H id = (do f.hashAfter j H (← f.hashOf j H p) n) := by
  have lt := (((name_ok h j id).2 n hn).2.2 p hp)
  rw [Opened.hashOf, ite_eq_right (by omega), hn]
  simp only [hp, lt, ↓reduceDIte]

/-- One that has none has the anonymous one's. -/
theorem hashOf_none {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {id : Nat} {n : Name} (hn : f.name j id = ok n) (hp : n.before = none) : f.hashOf j H id = ok H.anonymous := by
  have := ((name_ok h j id).2 n hn).2.1 hp
  rw [Opened.hashOf, ite_eq_left this]

theorem goDown_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (H : Hashing) (hash : Nat) (l : List Name) : Calm (goDown f j H hash l) := by
  induction l generalizing hash with
  | nil => exact calm_ok _
  | cons n l ih => exact calm_then (hashAfter_calm h j H hash n) fun _ _ => ih _

theorem then_then {α β γ : Type} (x : Out α) (g : α → Out β) (k : β → Out γ) : ((x >>= g) >>= k) = (x >>= fun a => g a >>= k) := by cases x <;> rfl

/-- **Going up from a name to a prefix whose hash is known, and down again, gives its hash.** `parts` are the names between the name `id`, which somebody asked for, and `at_`. -/
theorem goUp_ok {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} {id : Nat} (left t : Nat) (parts : List Name) (at_ : Nat) (hat : at_ < (f.tables 0).n) : Calm (goUp f j H look left t parts at_) ∧
    (RightLooks f j H look → f.hashOf j H id = (f.hashOf j H at_ >>= fun hash => goDown f j H hash parts) → ∀ hash l t', goUp f j H look left t parts at_ = ok (some (hash, l), t') → f.hashOf j H id = goDown f j H hash l) := by
  induction left generalizing t parts at_ with
  | zero =>
    rw [goUp]
    cases e : look t at_ with
    | some x =>
      refine ⟨nofun, fun right down hash l t' g => ?_⟩
      have g := Out.ok.inj g; simp only [Prod.mk.injEq, Option.some.injEq] at g; obtain ⟨⟨rfl, rfl⟩, -⟩ := g
      rw [down, right t at_ x hat e]; rfl
    | none =>
      obtain ⟨c, k⟩ := name_ok h j at_
      refine ⟨calm_then c fun n _ => ?_, fun right down hash l t' g => ?_⟩
      · split <;> nofun
      · obtain ⟨n, h1, h2⟩ := then_ok.mp g
        split at h2
        · next hp =>
          have g := Out.ok.inj h2; simp only [Prod.mk.injEq, Option.some.injEq] at g; obtain ⟨⟨rfl, rfl⟩, -⟩ := g
          rw [down, hashOf_none h h1 hp]; rfl
        · cases h2
  | succ left ih =>
    rw [goUp]
    cases e : look t at_ with
    | some x =>
      refine ⟨nofun, fun right down hash l t' g => ?_⟩
      have g := Out.ok.inj g; simp only [Prod.mk.injEq, Option.some.injEq] at g; obtain ⟨⟨rfl, rfl⟩, -⟩ := g
      rw [down, right t at_ x hat e]; rfl
    | none =>
      obtain ⟨c, k⟩ := name_ok h j at_
      refine ⟨calm_then c fun n hn => ?_, fun right down hash l t' g => ?_⟩
      · cases hp : n.before with
        | none => nofun
        | some p => exact (ih (t + 1) (n :: parts) p (by have := (k n hn).2.2 p hp; omega)).1
      · obtain ⟨n, h1, h2⟩ := then_ok.mp g
        cases hp : n.before with
        | none =>
          rw [hp] at h2
          have g := Out.ok.inj h2; simp only [Prod.mk.injEq, Option.some.injEq] at g; obtain ⟨⟨rfl, rfl⟩, -⟩ := g
          rw [down, hashOf_none h h1 hp]; rfl
        | some p =>
          rw [hp] at h2
          refine (ih (t + 1) (n :: parts) p (by have := (k n h1).2.2 p hp; omega)).2 right ?_ hash l t' h2
          rw [down, hashOf_next h h1 hp, then_then]; rfl

/-! ## All of them together -/

/-- The hashes of the names from `first` on that somebody has made are right. -/
def RightHashes (f : Opened) (j : Junk) (H : Hashing) (first : Nat) (made : List Nat) : Prop := ∀ (i x : Nat), made[i]? = some x → f.hashOf j H (first + i) = ok x

theorem rowOf_ok {f : Opened} {id : Nat} {a : At} (h : (if id ≥ (f.tables 0).n then no else rowAt (f.tables 0) id) = ok a) : id < (f.tables 0).n ∧ rowAt (f.tables 0) id = ok a := by
  split at h
  · cases h
  · exact ⟨by omega, h⟩

/-- **Where all that somebody finds is right, so is the hash that `hash_alone` gives.** -/
theorem hashAlone_right {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} (right : RightLooks f j H look) {deep t id x t' : Nat} (e : hashAlone f j H look deep t id = ok (x, t')) : f.hashOf j H id = ok x := by
  cases deep with
  | zero => rw [hashAlone] at e; cases e
  | succ deep =>
    rw [hashAlone] at e
    obtain ⟨its, h1, e⟩ := then_ok.mp e
    have lt := (rowOf_ok h1).1
    obtain ⟨⟨found, t1⟩, h2, e⟩ := then_ok.mp e
    cases found with
    | some r =>
      obtain ⟨hash, parts⟩ := r
      simp only at e
      obtain ⟨y, h3, e⟩ := then_ok.mp e
      cases e
      have := (goUp_ok h (H := H) (look := look) (id := id) _ (t + 1) [] id lt).2 right (by cases f.hashOf j H id <;> rfl) hash parts _ h2
      rw [this, h3]
    | none =>
      simp only at e
      obtain ⟨t2, -, e⟩ := then_ok.mp e
      split at e
      · next y hy => cases e; exact right t2 id _ lt hy
      · cases e

/-- **And so are those that `make_hashes` makes of a piece's names.** `before` is the hash of the name `p`. -/
theorem makeHashes_right {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} (right : RightLooks f j H look) {deep first : Nat} (n t before p : Nat) (made : List Nat) {l : List Nat} {t' : Nat} (so_far : RightHashes f j H first made) (last : f.hashOf j H p = ok before)
    (e : makeHashes f j H look deep n t first (first + made.length) before p made = ok (l, t')) : l.length = made.length + n ∧ RightHashes f j H first l := by
  induction n generalizing t before p made with
  | zero => rw [makeHashes] at e; cases e; exact ⟨rfl, so_far⟩
  | succ n ih =>
    rw [makeHashes] at e
    obtain ⟨name, h1, e⟩ := then_ok.mp e
    obtain ⟨⟨before', p', t1⟩, h2, e⟩ := then_ok.mp e
    simp only at e
    obtain ⟨hash, h3, e⟩ := then_ok.mp e
    -- the prefix's hash is right, and so is the name's
    have own : f.hashOf j H p' = ok before' ∧ f.hashOf j H (first + made.length) = ok hash := by
      cases hp : name.before with
      | none =>
        rw [hp] at h2
        cases h2
        refine ⟨last, ?_⟩
        rw [hashOf_none h h1 hp]
        cases name <;> simp_all [Name.before, Opened.hashAfter]
      | some q =>
        rw [hp] at h2
        simp only at h2
        have low := ((name_ok h j _).2 name h1).2.2 q hp
        have done : f.hashOf j H q = ok before' ∧ p' = q := by
          split at h2
          · next eq => rw [eq]; cases h2; exact ⟨last, rfl⟩
          · split at h2
            · obtain ⟨⟨y, t2⟩, h4, h5⟩ := then_ok.mp h2
              cases h5
              exact ⟨hashAlone_right h right h4, rfl⟩
            · obtain ⟨y, h4, h5⟩ := then_ok.mp h2
              have h5 := Out.ok.inj h5
              simp only [Prod.mk.injEq] at h5
              obtain ⟨e1, e2, -⟩ := h5
              have hq : made[q - first]? = some y := by
                unfold idx at h4
                split at h4
                · next y' hy => cases h4; exact hy
                · cases h4
              have := so_far _ _ hq
              rw [show first + (q - first) = q by omega] at this
              exact ⟨by rw [this, e1], e2.symm⟩
        obtain ⟨d1, d2⟩ := done
        refine ⟨by rw [d2]; exact d1, ?_⟩
        rw [hashOf_next h h1 hp, d1]
        exact h3
    have := ih t1 before' p' (made ++ [hash]) (fun i x hx => by
      rcases getElem?_snoc.mp hx with g | ⟨g, g'⟩
      · exact so_far i x g
      · subst g'; rw [g]; exact own.2) own.1 (by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact e)
    refine ⟨by rw [this.1, List.length_append, List.length_singleton]; omega, this.2⟩

/-- **What's kept:** a hash that somebody can find for a name is one that somebody has made with its piece's others, who had found only such ones. (`make_hashes` puts them there all at once, when it's through: `proofs/RoomForBytes.lean`.) -/
inductive Kept (f : Opened) (j : Junk) (H : Hashing) : (id hash : Nat) → Prop where
  | made (look : Looks) (found : ∀ t id x, id < (f.tables 0).n → look t id = some x → Kept f j H id x) {deep t x t' : Nat} {a : At} {l : List Nat} (piece : ∃ id, id < (f.tables 0).n ∧ rowAt (f.tables 0) id = ok a)
      (all : makeHashes f j H look deep a.rows t a.first a.first H.anonymous 0 [] = ok (l, t')) {i : Nat} (its : l[i]? = some x) : Kept f j H (a.first + i) x

/-- **Whatever is kept is right,** whoever made it, in whatever order, of whatever file. -/
theorem kept_is_right {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {id x : Nat} (k : Kept f j H id x) : f.hashOf j H id = ok x := by
  induction k with
  | made look found piece all its ih =>
    refine (makeHashes_right h (first := _) (fun t id x lt e => ih t id x lt e) _ _ _ _ [] (fun i x hx => by simp at hx) ?_ all).2 _ _ its
    rw [Opened.hashOf, ite_eq_left rfl]

/-- **Whoever asks for a name's hash gets the one that it has:** whatever others have made meanwhile, of whatever file. -/
theorem nameHash_right {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} (found : ∀ t id x, id < (f.tables 0).n → look t id = some x → Kept f j H id x) {deep : Nat} {many : Bool} {t id x t' : Nat} (e : nameHash f j H look deep many t id = ok (x, t')) :
    f.hashOf j H id = ok x := by
  have right : RightLooks f j H look := fun t id x lt e => kept_is_right h (found t id x lt e)
  unfold nameHash at e
  obtain ⟨a, h1, e⟩ := then_ok.mp e
  obtain ⟨lt, ha⟩ := rowOf_ok h1
  split at e
  · next y hy => cases e; exact right t id _ lt hy
  · split at e
    · exact hashAlone_right h right e
    · split at e
      · next l t2 hm =>
        obtain ⟨y, h2, e⟩ := then_ok.mp e
        cases e
        have hq : l[a.place]? = some x := by
          unfold idx at h2
          split at h2
          · next y' hy => cases h2; exact hy
          · cases h2
        have := (makeHashes_right h (first := a.first) right _ _ _ _ [] (fun i x hx => by simp at hx) (by rw [Opened.hashOf, ite_eq_left rfl]) hm).2 _ _ hq
        obtain ⟨c6, -⟩ := rowAt_next (h.tables 0 (by decide)).1 lt ha
        rwa [c6] at this
      · exact hashAlone_right h right e
      · cases e

/-! ## It comes to an end -/

/-- Making the hashes of a piece asks for those of names in pieces before it alone, if at all. -/
theorem makeHashes_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} {deep first : Nat} (alone : ∀ t q, q < first → Calm (hashAlone f j H look deep t q)) (n t before p : Nat) (made : List Nat) :
    Calm (makeHashes f j H look deep n t first (first + made.length) before p made) := by
  induction n generalizing t before p made with
  | zero => rw [makeHashes]; exact calm_ok _
  | succ n ih =>
    rw [makeHashes]
    refine calm_then (name_ok h j _).1 fun name h1 => calm_then ?_ fun r _ => ?_
    · cases hp : name.before with
      | none => exact calm_ok _
      | some q =>
        have low := ((name_ok h j _).2 name h1).2.2 q hp
        simp only
        split
        · exact calm_ok _
        · split
          · next lt => exact calm_then (alone _ _ lt) fun _ _ => calm_ok _
          · have lt : q - first < made.length := by omega
            rw [idx_is (List.getElem?_eq_getElem lt)]
            exact calm_ok _
    · refine calm_then (hashAfter_calm h j H _ _) fun hash _ => ?_
      have := ih r.2.2 r.1 r.2.1 (made ++ [hash])
      rwa [List.length_append, List.length_singleton, ← Nat.add_assoc] at this

/-- **`hash_alone` is no deeper in itself than there are pieces before the name's:** so it comes to an end, of whatever file. -/
theorem hashAlone_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} (deep t id : Nat) (lt : id < (f.tables 0).n) (its : ∀ a, rowAt (f.tables 0) id = ok a → a.ordinal < deep) : Calm (hashAlone f j H look deep t id) := by
  obtain ⟨right, top⟩ := h.tables 0 (by decide)
  induction deep generalizing t id with
  | zero =>
    obtain ⟨a, _, _, _, _, e, -⟩ := rowAt_is right lt
    exact absurd (its a e) (Nat.not_lt_zero _)
  | succ deep ih =>
    rw [hashAlone]
    obtain ⟨a, _, _, _, _, e, -⟩ := rowAt_is right lt
    have low := its a e
    rw [ite_eq_right (by omega), e]
    simp only [ok_then]
    refine calm_then (goUp_ok h _ (t + 1) [] id lt (id := id)).1 fun r _ => ?_
    obtain ⟨found, t1⟩ := r
    cases found with
    | some r => exact calm_then (goDown_calm h j H _ _) fun _ _ => calm_ok _
    | none =>
      simp only
      have pieces : ∀ n t o, n = 0 ∨ o + n ≤ a.ordinal + 1 → Calm (hashPieces f j H look deep n t o) := by
        intro n
        induction n with
        | zero => intro t o _; rw [hashPieces]; exact calm_ok _
        | succ n ih' =>
          intro t o ho
          rw [hashPieces]
          rcases firstOf_is right top o with ⟨g, -⟩ | ⟨b, i, k, r, s, g1, g2, g3, g4, g5⟩
          · rw [g]; exact calm_no
          · rw [g1]
            simp only [ok_then]
            refine calm_then ?_ fun r _ => ih' _ _ (by omega)
            have ln : b.first < (f.tables 0).n := by
              have il := (List.getElem?_eq_some_iff.mp g3.next).1
              have hl : (f.tables 0).runs[(f.tables 0).runs.length - 1]? = some (f.tables 0).runs[(f.tables 0).runs.length - 1] := List.getElem?_eq_getElem (by omega)
              have := (right.right.up (i := i + 1) (j := (f.tables 0).runs.length - 1) (by omega) g3.next hl).1
              have hn := right.n
              rw [ite_eq_right (by omega)] at hn
              unfold lastRow at hn
              rw [List.getLast?_eq_getElem?, hl] at hn
              simp only at hn
              have := g3.inside.2.2
              omega
            refine makeHashes_calm h (fun t q hq => ih t q (by omega) fun c e' => ?_) b.rows t H.anonymous 0 []
            -- (it's of a piece before)
            obtain ⟨o1, o2⟩ := ordinal_up right (show q ≤ b.first by omega) ln e' g2
            have := (rowAt_next right (show q < (f.tables 0).n by omega) e').1
            have : c.ordinal ≠ b.ordinal := fun z => by have := o2 z; omega
            omega
      refine calm_then (pieces _ _ _ (by omega)) fun t2 _ => ?_
      split
      · exact calm_ok _
      · exact calm_no

/-- **Whatever a file is, asking for a name's hash comes to an end, and never panics.** -/
theorem nameHash_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {H : Hashing} {look : Looks} {deep : Nat} (enough : (f.tables 0).pieces < deep) (many : Bool) (t id : Nat) : Calm (nameHash f j H look deep many t id) := by
  obtain ⟨right, top⟩ := h.tables 0 (by decide)
  have alone : ∀ t q, q < (f.tables 0).n → Calm (hashAlone f j H look deep t q) := fun t q hq => hashAlone_calm h deep t q hq fun a e => by have := (rowAt_next right hq e).2.2.1; omega
  unfold nameHash
  by_cases lt : id < (f.tables 0).n
  · obtain ⟨a, _, _, _, _, e, -⟩ := rowAt_is right lt
    obtain ⟨c6, c3, -⟩ := rowAt_next right lt e
    rw [ite_eq_right (by omega), e]
    simp only [ok_then]
    split
    · exact calm_ok _
    · split
      · exact alone _ _ lt
      · have c := makeHashes_calm h (H := H) (look := look) (first := a.first) (fun t q hq => alone t q (by omega)) a.rows (t + 1) H.anonymous 0 []
        rw [List.length_nil, Nat.add_zero] at c
        split
        · next l t2 hm =>
          have long : l.length = a.rows := by
            have key : ∀ (n t before p : Nat) (made l : List Nat) (t' : Nat), makeHashes f j H look deep n t a.first (a.first + made.length) before p made = ok (l, t') → l.length = made.length + n := by
              intro n
              induction n with
              | zero => intro t before p made l t' e; rw [makeHashes] at e; cases e; rfl
              | succ n ih =>
                intro t before p made l t' e
                rw [makeHashes] at e
                obtain ⟨name, -, e⟩ := then_ok.mp e
                obtain ⟨r, -, e⟩ := then_ok.mp e
                obtain ⟨hash, -, e⟩ := then_ok.mp e
                have := ih r.2.2 r.1 r.2.1 (made ++ [hash]) l t' (by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact e)
                rw [this, List.length_append, List.length_singleton]; omega
            have := key _ _ _ _ [] _ _ hm
            simpa using this
          have lt : a.place < l.length := by omega
          rw [idx_is (List.getElem?_eq_getElem lt)]
          exact calm_ok _
        · exact alone _ _ lt
        · next hm => exact absurd hm c
  · rw [ite_eq_left (by omega)]; exact calm_no

/-! ## Of a file that was written -/

/-- The hash of the name `id` among the names that were written. -/
def Content.hashOf (s : Content) (H : Hashing) (id : Nat) : Option Nat :=
  if id = 0 then some H.anonymous else
  match s.names[id]? with
  | none | some .anonymous => none
  | some (.str p x) => if _h : p < id then do some (H.mix (← s.hashOf H p) (H.text (← (s.texts 1)[x]?))) else none
  | some (.num p n) => if _h : p < id then do some (H.mix (← s.hashOf H p) n) else none
  | some (.bigNum p _) => if _h : p < id then do some (H.mix (← s.hashOf H p) H.big) else none
termination_by id

/-- **The hash of a name of a file that was written is that of the name that was written.** -/
theorem written_hash {s : Content} {f : Opened} {j : Junk} {H : Hashing} (read : ∀ t id, t < TABLES → f.own j t id = match s.row t id with
      | some row => ok row
      | none => no) (id : Nat) {x : Nat} (e : s.hashOf H id = some x) : f.hashOf j H id = ok x := by
  induction id using Nat.strongRecOn generalizing x with
  | _ id ih =>
    rw [Content.hashOf] at e
    rw [Opened.hashOf]
    split at e
    · next z => rw [ite_eq_left z]; cases e; rfl
    · next z =>
      rw [ite_eq_right z]
      have name : ∀ n, s.names[id]? = some n → f.name j id = ok n := fun n hn => by
        unfold Opened.name
        have : s.row 0 id = some (.name n) := by unfold Content.row; simp [kindOf, hn]
        rw [read 0 id (by decide), this]; rfl
      cases hn : s.names[id]? with
      | none => rw [hn] at e; cases e
      | some n =>
        rw [hn] at e
        rw [name n hn]
        cases n with
        | anonymous => cases e
        | str p t =>
          simp only [Name.before] at e ⊢
          split at e
          · next lt =>
            rw [dite_eq_left_iff.mpr (fun c => absurd lt c)]
            cases hp : s.hashOf H p with
            | none => rw [hp] at e; cases e
            | some y =>
              rw [hp] at e
              rw [ih p lt hp]
              cases ht : (s.texts 1)[t]? with
              | none => rw [ht] at e; cases e
              | some b =>
                rw [ht] at e
                have : s.row 1 t = some (.text b) := by unfold Content.row; simp [kindOf, ht]
                simp only [ok_then, Opened.hashAfter]
                rw [read 1 t (by decide), this]
                exact congrArg ok (Option.some.inj e)
          · cases e
        | num p k =>
          simp only [Name.before] at e ⊢
          split at e
          · next lt =>
            rw [dite_eq_left_iff.mpr (fun c => absurd lt c)]
            cases hp : s.hashOf H p with
            | none => rw [hp] at e; cases e
            | some y => rw [hp] at e; rw [ih p lt hp]; exact congrArg ok (Option.some.inj e)
          · cases e
        | bigNum p k =>
          simp only [Name.before] at e ⊢
          split at e
          · next lt =>
            rw [dite_eq_left_iff.mpr (fun c => absurd lt c)]
            cases hp : s.hashOf H p with
            | none => rw [hp] at e; cases e
            | some y => rw [hp] at e; rw [ih p lt hp]; exact congrArg ok (Option.some.inj e)
          · cases e

end RowsOfAFile
