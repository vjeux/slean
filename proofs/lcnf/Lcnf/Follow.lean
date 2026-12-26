import Lcnf.Work

/-!
# Following the old code

`work` follows a term that has a value as far as it goes: through calls of functions whose code is in the tables, local functions, fields, and
`cases` on what's known. What it comes by has a value, too, and is kept.
-/

namespace Lcnf
variable {tb : Tables} {Γ₀ : Known}

/-- What's come of a term that has a value: that it can't be, or another term for it. -/
inductive Worked (tb : Tables) (Γ : Known) (t : (Nat → T) → T) where
  | no (h : Always tb Γ fun _ _ => False)
  | is (Δ : Known) (g : Grows tb Γ Δ) (s : S) (e : Always tb Γ fun P θ => Eqv P (t θ) (s.close θ))

theorem Always.absurd {Γ : Known} {C} (h : Always tb Γ fun _ _ => False) : Always tb Γ C := fun P f θ o => (h P f θ o).elim

section same
variable {Γ : Known} {t u v : (Nat → T) → T}

/-- Whatever the roots stand for, the two are the same. -/
abbrev Alw (tb : Tables) (Γ : Known) (t u : (Nat → T) → T) : Prop := Always tb Γ fun P θ => Eqv P (t θ) (u θ)
/-- It has a value, whatever they stand for. -/
abbrev Val' (tb : Tables) (Γ : Known) (t : (Nat → T) → T) : Prop := Always tb Γ fun P θ => Has P (t θ)

theorem Alw.eq (e : ∀ θ, t θ = u θ) : Alw tb Γ t u := fun P _ θ _ => by show Eqv P (t θ) (u θ); rw [e]; exact .refl _
theorem Alw.trans (e : Alw tb Γ t u) (k : Alw tb Γ u v) : Alw tb Γ t v := fun P f θ o => (e P f θ o).trans (k P f θ o)
theorem Alw.has (e : Alw tb Γ t u) (h : Val' tb Γ t) : Val' tb Γ u := fun P f θ o => (e P f θ o).has.mp (h P f θ o)
end same

/-- The same for a term that is the same. -/
@[inline] def Worked.from {Γ : Known} {t u} (e : Always tb Γ fun P θ => Eqv P (t θ) (u θ)) : Worked tb Γ u → Worked tb Γ t
  | .no h => .no h
  | .is Δ g s e' => .is Δ g s fun P f θ o => (e P f θ o).trans (e' P f θ o)

/-- Whether something could still come of it once more is known: it's code that couldn't be worked out to the end, or has some in it. -/
def S.waits (tb : Tables) : S → Bool
  | .const d f _ => d.loose && !tb.ctor.contains f
  | s => s.loose

/-- To be found by what's called there. -/
def Known.note (Γ : Known) (s : S) : Known := match s with
  | .const _ f _ => Γ.find fun ix => { ix with calls := ix.calls.alter f fun l => some (s :: l.getD []) }
  | .app .. => Γ.find fun ix => { ix with apps := s :: ix.apps }
  | _ => Γ

theorem Grows.note {Γ : Known} {s} : Grows tb Γ (Γ.note s) := by
  unfold Known.note; split
  · exact .find
  · exact .find
  · exact .refl

/-- `s` has a value. -/
def Known.seen (Γ : Known) (s : S) : Known := if (Γ.info s).has then Γ else (Γ.learnHas s).note s

theorem Grows.seen {Γ : Known} {s} (g : Grows tb Γ₀ Γ) (h : Here tb Γ₀ s) : Grows tb Γ₀ (Γ.seen s) := by
  unfold Known.seen; split
  · exact g
  · exact ⟨by rw [Grows.note (tb := tb).1]; simpa using g.1, fun P f θ o => Grows.note.2 P f θ (Known.learnHas_ok (g.2 P f θ o) (h P f θ o))⟩

theorem Grows.con' {Γ : Known} {s} (g : Grows tb Γ₀ Γ) (h : Always tb Γ₀ fun P θ => ∃ c, Is P (s.close θ) c) : Grows tb Γ₀ (Γ.learnCon s) :=
  ⟨by simpa using g.1, fun P f θ o => Known.learnCon_ok (g.2 P f θ o) (h P f θ o)⟩
theorem Grows.cur' {Γ : Known} {s b} (g : Grows tb Γ₀ Γ) (h : Same' tb Γ₀ s b) : Grows tb Γ₀ (Γ.learnCur s b) :=
  ⟨by simpa using g.1, fun P f θ o => Known.learnCur_ok (g.2 P f θ o) (h P f θ o)⟩
theorem Grows.among {Γ : Known} {s cs} (g : Grows tb Γ₀ Γ) (h : Always tb Γ₀ fun P θ => ∃ c, c ∈ cs ∧ Is P (s.close θ) c) : Grows tb Γ₀ (Γ.learnAmong s cs) :=
  ⟨by simpa using g.1, fun P f θ o => Known.learnAmong_ok (g.2 P f θ o) (h P f θ o)⟩
/-- `t` jumps to `j`. -/
def Known.jump (Γ : Known) (j t : S) : Known := Γ.find fun ix => { ix with jumps := ix.jumps.alter j fun l => some (t :: l.getD []) }

instance {Γ : Known} {s : S} : Nonempty { t : S // Same' tb Γ s t } := ⟨s, fun _ _ _ _ => .refl _⟩

/-- As far as `s` has been worked out. -/
partial def Known.tip (Γ : Known) (s : S) : { t : S // Same' tb Γ s t } := match h : (Γ.info s).cur with
  | some t => if t = s then ⟨s, fun _ _ _ _ => .refl _⟩ else
    let ⟨u, e⟩ := Γ.tip t
    ⟨u, fun P f θ o => (known_cur h P f θ o).trans (e P f θ o)⟩
  | Option.none => ⟨s, fun _ _ _ _ => .refl _⟩

theorem Grows.takes' {Γ : Known} {s n} (g : Grows tb Γ₀ Γ) (h : Always tb Γ₀ fun P θ => Takes P n (s.close θ)) : Grows tb Γ₀ (Γ.learnTakes s n) :=
  ⟨by simpa using g.1, fun P f θ o => Known.learnTakes_ok (g.2 P f θ o) (h P f θ o)⟩

/-- What the old code's functions are, for the new code's to be compared with. -/
def Known.function (Γ : Known) (x : Var) (s : S) : Known := Γ.find fun ix => { ix with funs := ix.funs.alter x fun l => some (s :: l.getD []) }

/-- Whether none of these made `u`. -/
def noneOf (Γ : Known) (u : S) : (cs : List Glob) → Option (Yes (∀ c, c ∈ cs → Always tb Γ fun P θ => ¬ Is P (u.close θ) c))
  | [] => some ⟨fun _ h => nomatch h⟩
  | c :: cs => if h : c ∈ (Γ.info u).isnt then (noneOf Γ u cs).map fun ⟨k⟩ => ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ known_isnt h) (k d)⟩
    else Option.none

/-- Whether `u` is known to have been made by some constructor. -/
def anyOf (Γ : Known) (u : S) : Option (Yes (Always tb Γ fun P θ => ∃ c, Is P (u.close θ) c)) :=
  if h : (Γ.info u).con = true then some ⟨known_con h⟩ else Option.none

/-- Arguments, worked out as far as each of them goes. -/
inductive Settled (tb : Tables) (Γ : Known) (as : Ss) where
  | no (h : Always tb Γ fun _ _ => False)
  | is (Δ : Known) (g : Grows tb Γ Δ) (bs : Ss) (len : bs.length = as.length)
    (e : Always tb Γ fun P θ => ∀ i, i < as.length → Eqv P (as.args θ i) (bs.args θ i))

/-- What `t` waits for: the terms that one would have to know the constructors of, the first one first. -/
partial def blockers (tb : Tables) (Γ : Known) (t : S) : List S :=
  (go t (#[], {})).1.toList
where
  go (t : S) (r : Array S × Std.HashSet S) : Array S × Std.HashSet S :=
    if !t.waits tb || r.2.contains t || r.2.size > 200 then r else parts (Γ.tip (tb := tb) t).1 (r.1, r.2.insert t)
  parts (t : S) (r : Array S × Std.HashSet S) : Array S × Std.HashSet S := match t with
    | .run _ σ (.cases _ x _) => match σ.get x with
      | some u => go u (if r.1.contains u then r.1 else r.1.push u, r.2)
      | Option.none => r
    | .proj _ _ u | .enter _ u => go u r
    | .app _ u as => args as (go u r)
    | .const _ _ as => args as r
    | _ => r
  args (as : Ss) (r : Array S × Std.HashSet S) : Array S × Std.HashSet S := match as with
    | .nil => r
    | .cons _ _ s rest => if as.loose then args rest (go s r) else r

/-- `t` is tried again when one knows more. -/
def Known.waiting (Γ : Known) (tb : Tables) (t : S) : Known :=
  let us := blockers tb Γ t
  Γ.find fun ix => { ix with stuck := us.foldl (fun m u => m.alter u fun l => some (t :: l.getD [])) ix.stuck, all := t :: ix.all }

theorem Grows.waiting {Γ : Known} {t} : Grows tb Γ (Γ.waiting tb t) := .find

/-- `t`, a call of a function that goes by which constructor made its arguments, is tried again when one knows that. -/
def Known.asking (Γ : Known) (tb : Tables) (t : S) : (as : Ss) → Known
  | .nil => Γ
  | .cons _ _ a r =>
    let u := (Γ.tip (tb := tb) a).1
    let Δ := match u with
      | .lit _ | .erased | .clo .. => Γ
      | _ => if (Γ.info u).is.isSome then Γ else Γ.find fun ix => { ix with stuck := ix.stuck.alter u fun l => some (t :: l.getD []) }
    Δ.asking tb t r

theorem Grows.asking {t} : ∀ {as : Ss} {Γ : Known}, Grows tb Γ (Γ.asking tb t as)
  | .nil, _ => .refl
  | .cons _ _ a r, Γ => by
    unfold Known.asking
    dsimp only
    refine Grows.trans ?_ .asking
    split
    · exact .refl
    · exact .refl
    · exact .refl
    · split
      · exact .refl
      · exact .find

/-- The functions that go by which constructor made their arguments. -/
def Tables.asks (tb : Tables) (f : Glob) : Bool :=
  tb.tests.contains f || tb.parts.contains f || match tb.ints with | some I => I.less == some f || I.abs == some f | Option.none => false

/-- By what `t` might go on: what it waits for, and its parts, where these aren't known yet. -/
def Known.byWhat (Γ : Known) (tb : Tables) (t : S) : List S :=
  let more (s : S) (l : List S) : List S :=
    let u := (Γ.tip (tb := tb) s).1
    match u with
    | .lit _ | .erased | .clo .. => l
    | .const _ f _ => if tb.ctor.contains f then l else if l.contains u then l else u :: l
    | _ => if l.contains u then l else u :: l
  let rec all : Ss → List S → List S
    | .nil, l => l
    | .cons _ _ s r, l => more s (all r l)
  match t with
  | .const _ _ as => all as (blockers tb Γ t)
  | .app _ s as => more s (all as (blockers tb Γ t))
  | .proj _ _ s | .enter _ s => more s (blockers tb Γ t)
  | t => blockers tb Γ t

/-- The literals that these arguments are, if they are. -/
structure Lits (tb : Tables) (Γ : Known) (as : Ss) (is : List Nat) where
  Δ : Known
  g : Grows tb Γ Δ
  ls : List Lit
  p : Always tb Γ fun P θ => AllLit P (as.args θ) is ls

/-- What a function of the runtime's gives for these, whatever a word is. -/
def runs (k : Fn) (n : Nat) (is : List Nat) (ls : List Lit) : Option Lit :=
  let p := k.prim 32
  let q := k.prim 64
  if p.arity = n ∧ q.arity = n ∧ p.uses = is ∧ q.uses = is ∧ p.run ls = q.run ls then p.run ls else Option.none

theorem runs_gives {P : Prog} {f k n is ls r as} (fit : tb.Fit P) (hf : tb.prim[f]? = some k) (h : runs k n is ls = some r)
    (there : ∀ i, i < n → Has P (as i)) (lits : AllLit P as is ls) : Gives P (.const f n as) (.lit r) := by
  unfold runs at h
  dsimp only at h
  split at h
  · next e =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨w, hw, k⟩ := fit.prim
    rcases hw with rfl | rfl
    · have := (k f _ hf as (.lit r)).mpr ⟨e1 ▸ there, ls, e3 ▸ lits, r, h, rfl⟩
      rwa [e1] at this
    · have := (k f _ hf as (.lit r)).mpr ⟨e2 ▸ there, ls, e4 ▸ lits, r, e5 ▸ h, rfl⟩
      rwa [e2] at this
  · cases h

/-- The literal that `u` is. -/
def S.lit? (u : S) : Option { l : Lit // u = .lit l } := match u with
  | .lit l => some ⟨l, rfl⟩
  | _ => Option.none

/-- The elements of a list, last one first in what's to be made of them. -/
structure Elements (tb : Tables) (Γ : Known) (N : Arrays) (l : S) where
  Δ : Known
  g : Grows tb Γ Δ
  xs : List S
  p : Always tb Γ fun P θ => ListOf P N (xs.map (S.close θ)) (l.close θ)

/-- What an array of these is made by. -/
structure Made' (tb : Tables) (Γ : Known) (N : Arrays) (xs : List S) where
  Δ : Known
  g : Grows tb Γ Δ
  t : S
  p : Always tb Γ fun P θ => Pushed P N (xs.map (S.close θ)) (t.close θ)

/-- One more thing in the array `t`. -/
def pushed (N : Arrays) (hN : tb.arrays = some N) (Γ : Known) (g : Grows tb Γ₀ Γ) : (xs : List S) → (done : List S) → (t : S) →
    (p : Always tb Γ₀ fun P θ => Pushed P N (done.map (S.close θ)) (t.close θ)) → M tb (Option (Made' tb Γ₀ N (done ++ xs)))
  | [], done, t, p => return some ⟨Γ, g, t, by rw [List.append_nil]; exact p⟩
  | x :: xs, done, t, p => do
    match hf : N.push, here tb Γ x with
    | some f, some ⟨hx⟩ =>
      let ⟨as, la, ea⟩ ← mkFirst x .nil
      let ⟨bs, lb, eb⟩ ← mkFirst t as
      let ⟨cs, lc, ec⟩ ← mkFirst .erased bs
      let ⟨u, hu⟩ ← mkConst f cs
      have q : Always tb Γ₀ fun P θ => Pushed P N ((done ++ [x]).map (S.close θ)) (u.close θ) := fun P fit θ o => by
        dsimp only
        have len : cs.length = 3 := by rw [lc, lb, la]; rfl
        rw [List.map_append, hu, len]
        have e0 : cs.args θ 0 = .erased := by rw [ec]; rfl
        have e1 : cs.args θ 1 = t.close θ := by rw [ec, eb]; rfl
        have e2 : cs.args θ 2 = x.close θ := by rw [ec, eb, ea]; rfl
        have r := p P fit θ o
        have k : Pushed P N (done.map (S.close θ) ++ [cs.args θ 2]) (.const f 3 (cs.args θ)) := .push hf (fun i hi => ?_) (by rw [e1]; exact r)
        · rwa [e2] at k
        match i, hi with
        | 0, _ => rw [e0]; exact has_erased
        | 1, _ => rw [e1]; exact (fit.arrays hN).has r
        | 2, _ => rw [e2]; exact hx P fit θ (g.2 P fit θ o)
      have hu' : Here tb Γ₀ u := fun P fit θ o => (fit.arrays hN).has (q P fit θ o)
      match ← pushed N hN (Γ.seen u) (g.seen hu') xs (done ++ [x]) u q with
      | some r => return some (by rw [List.append_assoc] at r; exact r)
      | Option.none => return Option.none
    | _, _ => return Option.none

/-- What a call is by a rule: nothing can be there, or another term. -/
inductive Rule (tb : Tables) (Γ : Known) (t : (Nat → T) → T) where
  | no (h : Always tb Γ fun _ _ => False)
  | to (Δ : Known) (g : Grows tb Γ Δ) (v : S) (e : Always tb Γ fun P θ => Eqv P (t θ) (v.close θ))

mutual

/-- The elements of the list `l`, if it's written out. -/
partial def elements (Γ : Known) (g : Grows tb Γ₀ Γ) (N : Arrays) (l : S) (h : Here tb Γ₀ l) : M tb (Option (Elements tb Γ₀ N l)) := do
  match ← work Γ g l h with
  | .no _ => return Option.none
  | .is Δ g u eu => match hu : u with
    | .const d f as =>
      if hd : d.bound = as.bound then
        have e : ∀ θ, u.close θ = .const f as.length (as.args θ) := fun _ => by rw [hu, S.const_close hd]
        have eu : Alw tb Γ₀ (fun θ => l.close θ) fun θ => .const f as.length (as.args θ) := fun P fit θ o => by
          have := eu P fit θ o; dsimp only at this ⊢; rwa [e] at this
        if hn : f = N.nil then
          return some ⟨Δ, g, [], fun P fit θ o => .nil (hn ▸ eu P fit θ o)⟩
        else if hc : N.cons = some f ∧ as.length = 3 then
          match h1 : as.nth 1, h2 : as.nth 2 with
          | some x, some r =>
            have hr : Here tb Γ₀ r := fun P fit θ o => by
              have := call_has (eu.has h P fit θ o) 2 (by omega); rwa [Ss.nth_args h2] at this
            match ← elements Δ g N r hr with
            | some ⟨Δ, g, xs, p⟩ =>
              return some ⟨Δ, g, x :: xs, fun P fit θ o => by
                have := eu P fit θ o
                dsimp only at this ⊢
                rw [hc.2] at this
                show ListOf P N (x.close θ :: xs.map (S.close θ)) _
                rw [← Ss.nth_args h1]
                exact .cons hc.1 this (by rw [Ss.nth_args h2]; exact p P fit θ o)⟩
            | Option.none => return Option.none
          | _, _ => return Option.none
        else return Option.none
      else return Option.none
    | _ => return Option.none

/-- The arguments `is`, where each of them is a literal. -/
partial def literals (Γ : Known) (g : Grows tb Γ₀ Γ) (as : Ss) (h : HereAll tb Γ₀ as) (is : List Nat) : M tb (Option (Lits tb Γ₀ as is)) := do
  match his : is with
  | [] => return some ⟨Γ, g, [], fun _ _ _ _ => his ▸ .nil⟩
  | i :: is' =>
    match ha : as.nth i with
    | Option.none => return Option.none
    | some a =>
      if hi : i < as.length then
        match ← work Γ g a fun P f θ o => by have := h P f θ o i hi; rwa [Ss.nth_args ha] at this with
        | .no _ => return Option.none
        | .is Δ g u eu => match hu : u with
          | .lit l => match ← literals Δ g as h is' with
            | some ⟨Δ, g, ls, p⟩ =>
              return some ⟨Δ, g, l :: ls, fun P f θ o => his ▸ .cons (by
                rw [Ss.nth_args ha]; exact Le.lit (hu ▸ eu P f θ o).2) (p P f θ o)⟩
            | Option.none => return Option.none
          | _ => return Option.none
      else throw "too few arguments"

/-- Arguments that weren't worked out to the end, tried again. -/
partial def settle (Γ : Known) (g : Grows tb Γ₀ Γ) (as : Ss) (h : HereAll tb Γ₀ as) : M tb (Settled tb Γ₀ as) := do
  if !as.loose then return .is Γ g as rfl fun _ _ _ _ _ _ => .refl _
  match has : as with
  | .nil => return .is Γ g as rfl fun _ _ _ _ _ _ => .refl _
  | .cons d x s r =>
    if hd : d.bound = max s.bound r.bound then
      have ea : ∀ θ, as.args θ = first (s.close θ) (r.args θ) := fun _ => has ▸ Ss.args_of hd
      have la : as.length = r.length + 1 := has ▸ rfl
      match ← work Γ g s fun P f θ o => by have := h P f θ o 0 (by omega); rwa [ea] at this with
      | .no h => return .no h
      | .is Δ g u eu =>
        match ← settle Δ g r fun P f θ o i hi => by have := h P f θ o (i + 1) (by omega); rwa [ea] at this with
        | .no h => return .no h
        | .is Δ g bs len e =>
          let ⟨cs, l, ec⟩ ← mkFirst u bs
          return .is Δ g cs (by rw [l, len, la]) fun P f θ o i hi => by
            rw [ea, ec]
            cases i with
            | zero => exact eu P f θ o
            | succ i => exact e P f θ o i (by omega)
    else throw "a list that isn't one"

/-- Another term for `s`, which has a value: as far as it can be worked out. -/
partial def work (Γ : Known) (g : Grows tb Γ₀ Γ) (s : S) (h : Here tb Γ₀ s) : M tb (Worked tb Γ₀ fun θ => s.close θ) := do
  let ⟨t, e⟩ := Γ.tip (tb := tb) s
  have e : Same' tb Γ₀ s t := .back g e
  -- nothing was learned since the last time that it might go on by
  if (Γ.info t).cur = some t && Γ.settled t then
    return if t = s then .is Γ g t e else .is (Γ.learnCur s t) (g.cur' e) t e
  tick
  say fun _ => s!"      work {t.show 3}"
  match ← further Γ g t (Alw.has e h) with
  | .no h => return .no h
  | .is Δ g u k =>
    have ku : Same' tb Γ₀ s u := fun P f θ o => (e P f θ o).trans (k P f θ o)
    match u with
    | .lit _ | .erased | .clo .. | .root _ =>
      if t = u then return .is Δ g u ku else return .is (Δ.learnCur t u) (g.cur' k) u ku
    | _ =>
      -- it goes on once more is known
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } :=
        if u.waits tb && (Δ.info u).cur != some u then ⟨(Δ.seen u).waiting tb u, (g.seen (Alw.has ku h)).trans .waiting⟩ else ⟨Δ, g⟩
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } := match u with
        | .const _ f as => if tb.asks f && (Δ.info u).cur != some u then ⟨Δ.asking tb u as, g.trans .asking⟩ else ⟨Δ, g⟩
        | _ => ⟨Δ, g⟩
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } := ⟨Δ.learnRests u (Δ.byWhat tb u), g.trans .rests⟩
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } := ⟨Δ.learnCur u u, g.cur' fun _ _ _ _ => .refl _⟩
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } := if t = u then ⟨Δ, g⟩ else ⟨Δ.learnCur t u, g.cur' k⟩
      let ⟨Δ, g⟩ : { Δ : Known // Grows tb Γ₀ Δ } := if s = u || s = t then ⟨Δ, g⟩ else ⟨Δ.learnCur s u, g.cur' ku⟩
      return .is Δ g u ku

/-- What a call is by the rules, but for its function's code. -/
partial def call (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (h : Val' tb Γ₀ fun θ => .const f as.length (as.args θ)) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  have there : HereAll tb Γ₀ as := fun P fit θ o => call_has (h P fit θ o)
  if as.loose && !tb.ctor.contains f then
    match ← settle Γ g as there with
    | .no h => return some (.no h)
    | .is Δ g bs len e =>
      if bs ≠ as then
        let ⟨w, hw⟩ ← mkConst f bs
        return some (.to Δ g w fun P fit θ o => by
          show Eqv P _ (w.close θ)
          rw [hw, len]; exact .const fit.fair (e P fit θ o))
  if tb.succ = some f || tb.zero = some f then return ← callSucc Γ g f as there
  if tb.ctor.contains f then return Option.none
  if tb.checks.contains f then return ← callCheck Γ g f as h
  if tb.kinds.contains f then return ← callKind Γ g f as h
  if let some r ← callArray Γ g f as there then return some r
  if let some r ← callTag Γ g f as there then return some r
  if let some r ← callPrim Γ g f as h then return some r
  if let some r ← callTest Γ g f as there then return some r
  if let some r ← callNext Γ g f as there then return some r
  if let some r ← callPart Γ g f as there then return some r
  match hi : tb.impl[f]? with
  | some f' =>
    if hf : f < tb.names ∧ tb.ctor[f]? = Option.none then
      let ⟨t, ht⟩ ← mkConst f' as
      return some (.to Γ g t fun P fit θ _ => by
        show Eqv P _ (t.close θ); rw [ht]; exact fit.impl hi (fit.fn hf.1 hf.2) _ _)
    else return Option.none
  | Option.none => return Option.none

/-- A check of what the types say: what's a function anyway, it gives back. -/
partial def callCheck (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (h : Val' tb Γ₀ fun θ => .const f as.length (as.args θ)) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hc : tb.checks[f]?, ha : as.nth 0 with
  | some n, some a =>
    if one : as.length = 1 then
      match ← work Γ g a fun P fit θ o => by have := call_has (h P fit θ o) 0 (by omega); rwa [Ss.nth_args ha] at this with
      | .no h => return some (.no h)
      | .is Δ g u eu =>
        have same (t : Always tb Γ₀ fun P θ => Takes P n (u.close θ)) : Always tb Γ₀ fun P θ => Eqv P (.const f as.length (as.args θ)) (u.close θ) :=
          fun P fit θ o => by
            have e : Eqv P (as.args θ 0) (u.close θ) := by rw [Ss.nth_args ha]; exact eu P fit θ o
            show Eqv P (.const f as.length (as.args θ)) _
            rw [one]
            exact ((fit.checks hc).same ((t P fit θ o).le fit.fair e.1)).trans e
        if ht : n ≤ (Δ.info u).takes then return some (.to Δ g u (same (.back g (known_takes ht))))
        if h1 : n = 1 then
          have t : Always tb Γ₀ fun P θ => Takes P n (u.close θ) := fun P fit θ o => by
            have e : Eqv P (as.args θ 0) (u.close θ) := by rw [Ss.nth_args ha]; exact eu P fit θ o
            have := h P fit θ o
            dsimp only at this
            rw [one] at this
            exact h1 ▸ ((fit.checks hc).one h1 this).le fit.fair e.2
          return some (.to (Δ.learnTakes u n) (g.takes' t) u (same t))
        have g : Grows tb Γ₀ (Δ.seen u) := g.seen fun P fit θ o => by
          have := call_has (h P fit θ o) 0 (by omega)
          rw [Ss.nth_args ha] at this; exact (eu P fit θ o).has.mp this
        let Δ := Δ.seen u
        match wants tb Δ u with
        | some ⟨k, wk⟩ => if hk : n ≤ k then return some (.to Δ g u (same fun P fit θ o => (wk P fit θ (g.2 P fit θ o)).takes hk))
        | Option.none => pure ()
        if u = a then return Option.none
        let ⟨bs, lb, eb⟩ ← mkFirst u .nil
        let ⟨w, hw⟩ ← mkConst f bs
        return some (.to Δ g w fun P fit θ o => by
          show Eqv P _ (w.close θ)
          rw [hw, show bs.length = as.length by rw [lb, one]; rfl]
          refine .const fit.fair fun i hi => ?_
          rw [show i = 0 by omega, Ss.nth_args ha, eb]
          exact eu P fit θ o)
    else return Option.none
  | _, _ => return Option.none

/-- A look whether one of the constructors of a type made something gives that, and it's known then. -/
partial def callKind (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (h : Val' tb Γ₀ fun θ => .const f as.length (as.args θ)) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hk : tb.kinds[f]?, ha : as.nth 0 with
  | some cs, some a =>
    if one : as.length = 1 then
      have has : Always tb Γ₀ fun P θ => Has P (.const f 1 (as.args θ)) := fun P fit θ o => one ▸ h P fit θ o
      match ← work Γ g a fun P fit θ o => by have := call_has (h P fit θ o) 0 (by omega); rwa [Ss.nth_args ha] at this with
      | .no h => return some (.no h)
      | .is Δ g u eu =>
        have e : Always tb Γ₀ fun P θ => Eqv P (as.args θ 0) (u.close θ) := fun P fit θ o => by dsimp only; rw [Ss.nth_args ha]; exact eu P fit θ o
        have k : Always tb Γ₀ fun P θ => ∃ c, c ∈ cs ∧ Is P (u.close θ) c := fun P fit θ o =>
          ((fit.kinds hk).one (has P fit θ o)).imp fun _ k => ⟨k.1, (e P fit θ o).1.is k.2⟩
        return some (.to (Δ.learnAmong u cs) (g.among k) u fun P fit θ o => by
          show Eqv P (.const f as.length (as.args θ)) (u.close θ)
          rw [one]
          exact ((fit.kinds hk).same (has P fit θ o)).trans (e P fit θ o))
    else return Option.none
  | _, _ => return Option.none

/-- `Nat.zero`, and `Nat.succ` of a number, and of the number before one. -/
partial def callSucc (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  if hz : tb.zero = some f ∧ as.length = 0 then
    return some (.to Γ g (.lit (.nat 0)) fun P fit θ _ => by
      show Eqv P (.const f as.length (as.args θ)) (.lit (.nat 0))
      rw [hz.2, ← fit.zero hz.1]; exact fit.null.eqv)
  if hf : tb.succ = some f ∧ as.length = 1 then
    match ha : as.nth 0 with
    | Option.none => return Option.none
    | some a =>
      have ta : Here tb Γ₀ a := fun P fit θ o => by have := there P fit θ o 0 (by omega); rwa [Ss.nth_args ha] at this
      match ← work Γ g a ta with
      | .no h => return some (.no h)
      | .is Δ g u eu => match hu : u with
        | .lit (.nat n) =>
          return some (.to Δ g (.lit (.nat (n + 1))) fun P fit θ o => by
            show Eqv P (.const f as.length (as.args θ)) (.lit (.nat (n + 1)))
            rw [hf.2, ← fit.succ hf.1]
            refine (fit.next ?_).eqv
            rw [Ss.nth_args ha]
            exact Le.lit (hu ▸ eu P fit θ o).2)
        | .proj d' 0 t => match maker tb Δ t with
          | some ⟨c, hc⟩ =>
            if ht : c = f ∧ d'.bound = t.bound then
              return some (.to Δ g t fun P fit θ o => by
                show Eqv P (.const f as.length (as.args θ)) (t.close θ)
                have is_ : Is P (t.close θ) P.succ := fit.succ hf.1 ▸ ht.1 ▸ hc P fit θ (g.2 P fit θ o)
                obtain ⟨n, h1, h2⟩ := is_.pred fit.nats fit.diff
                rw [hf.2, ← fit.succ hf.1]
                refine (fit.next ?_).same h1
                rw [Ss.nth_args ha]
                refine Le.lit (h2.ge.trans ?_)
                have := (eu P fit θ o).2
                rwa [hu, S.proj_close ht.2] at this)
            else return Option.none
          | Option.none => return Option.none
        | _ => return Option.none
  else return Option.none

/-- `List.toArray` of a list that's written out. -/
partial def callArray (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hN : tb.arrays, h1 : as.nth 1 with
  | some N, some l =>
    if hA : N.toArray = f ∧ as.length = 2 then
      match ← elements Γ g N l fun P fit θ o => by have := there P fit θ o 1 (by omega); rwa [Ss.nth_args h1] at this with
      | Option.none => return Option.none
      | some ⟨Δ, g, xs, p⟩ =>
        let ⟨as0, l0, e0⟩ ← mkFirst (.lit (.nat xs.length)) .nil
        let ⟨bs, lb, eb⟩ ← mkFirst .erased as0
        let ⟨t, ht⟩ ← mkConst N.mkEmpty bs
        have pt : Always tb Γ₀ fun P θ => Pushed P N (([] : List S).map (S.close θ)) (t.close θ) := fun P fit θ o => by
          dsimp only
          rw [ht, show bs.length = 2 by rw [lb, l0]; rfl]
          refine .empty fun i hi => ?_
          rw [eb]
          match i, hi with
          | 0, _ => exact has_erased
          | 1, _ => rw [e0]; exact has_lit
        match ← pushed N hN (Δ.seen t) (g.seen fun P fit θ o => (fit.arrays hN).has (pt P fit θ o)) xs [] t pt with
        | Option.none => return Option.none
        | some ⟨Δ, g, u, q⟩ =>
          return some (.to Δ g u fun P fit θ o => by
            show Eqv P (.const f as.length (as.args θ)) (u.close θ)
            rw [hA.2, ← hA.1]
            refine (fit.arrays hN).same (hA.2 ▸ there P fit θ o) ?_ (q P fit θ o)
            rw [Ss.nth_args h1]; exact p P fit θ o)
    else return Option.none
  | _, _ => return Option.none

/-- `getObjTagNat`: a constructor's number. -/
partial def callTag (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  if hf : tb.tag = some f ∧ as.length = 2 then
    match h1 : as.nth 1 with
    | Option.none => return Option.none
    | some a => match ← work Γ g a fun P fit θ o => by have := there P fit θ o 1 (by omega); rwa [Ss.nth_args h1] at this with
      | .no h => return some (.no h)
      | .is Δ g u eu => match maker tb Δ u with
        | Option.none => ask u; return Option.none
        | some ⟨c, hc⟩ => match hi : tb.tags[c]? with
          | Option.none => return Option.none
          | some i =>
            return some (.to Δ g (.lit (.nat i)) fun P fit θ o => by
              show Eqv P (.const f as.length (as.args θ)) (.lit (.nat i))
              have t := there P fit θ o
              rw [hf.2] at t ⊢
              refine (fit.tag hf.1 hi t ?_).eqv
              rw [Ss.nth_args h1]
              exact (eu P fit θ o).2.is (hc P fit θ (g.2 P fit θ o)))
  else return Option.none

/-- A comparison of two literals, or of a number with zero. -/
partial def callTest (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hk : tb.tests[f]?, hN : tb.truth with
  | some t, some N =>
    if two : as.length = 2 then
      let result (Δ : Known) (g : Grows tb Γ₀ Δ) (v : Bool)
          (q : Always tb Γ₀ fun P θ => ∃ a b, Gives P (as.args θ 0) (.lit a) ∧ Gives P (as.args θ 1) (.lit b) ∧ t.run a b = some v) :
          M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
        let ⟨u, hu⟩ ← mkTruth N t.dec v
        return some (.to Δ g u fun P fit θ o => by
          have t := there P fit θ o
          obtain ⟨a, b, h0, h1, hr⟩ := q P fit θ o
          show Eqv P (.const f as.length (as.args θ)) (u.close θ)
          rw [two] at t ⊢
          exact (fit.test hk hN t h0 h1 hr).trans (hu P fit.fair θ))
      match ← literals Γ g as there [0, 1] with
      | some ⟨Δ, g, [a, b], q⟩ => match hr : t.run a b with
        | Option.none => return Option.none
        | some v =>
          have q' : Always tb Γ₀ fun P θ => ∃ a b, Gives P (as.args θ 0) (.lit a) ∧ Gives P (as.args θ 1) (.lit b) ∧ t.run a b = some v := fun P fit θ o => by
            cases q P fit θ o with
            | cons h0 r => cases r with
              | cons h1 _ => exact ⟨a, b, h0, h1, hr⟩
          result Δ g v q'
      | _ =>
        if ht : t.kind = .nat ∧ t.cmp = .eq then
          match ha : as.nth 0, hb : as.nth 1 with
          | some a, some b =>
            match ← work Γ g a fun P fit θ o => by have := there P fit θ o 0 (by omega); rwa [Ss.nth_args ha] at this with
            | .no h => return some (.no h)
            | .is Δ g u eu => match ← work Δ g b fun P fit θ o => by have := there P fit θ o 1 (by omega); rwa [Ss.nth_args hb] at this with
              | .no h => return some (.no h)
              | .is Δ g v ev =>
                if hv : v = .lit (.nat 0) then
                  have h1 : Always tb Γ₀ fun P θ => Gives P (as.args θ 1) (.lit (.nat 0)) := fun P fit θ o => by
                    dsimp only; rw [Ss.nth_args hb]; exact Le.lit (hv ▸ ev P fit θ o).2
                  match maker tb Δ u with
                  | some ⟨c, hc⟩ =>
                    have is_ : Always tb Γ₀ fun P θ => Is P (as.args θ 0) c := fun P fit θ o => by
                      dsimp only; rw [Ss.nth_args ha]; exact (eu P fit θ o).2.is (hc P fit θ (g.2 P fit θ o))
                    if hz : tb.zero = some c then
                      result Δ g true fun P fit θ o => by
                        have z := fit.zero hz ▸ is_ P fit θ o
                        refine ⟨_, _, Le.lit (z.zero fit.nats fit.diff).2, h1 P fit θ o, ?_⟩
                        unfold Test.run; dsimp only; rw [ite_eq_left ht.1, ht.2]; rfl
                    else if hs : tb.succ = some c then
                      result Δ g false fun P fit θ o => by
                        obtain ⟨n, hn⟩ := (fit.succ hs ▸ is_ P fit θ o).succ fit.nats fit.diff
                        refine ⟨_, _, hn, h1 P fit θ o, ?_⟩
                        unfold Test.run; dsimp only; rw [ite_eq_left ht.1, ht.2]; rfl
                    else return Option.none
                  | Option.none => ask u; return Option.none
                else return Option.none
          | _, _ => return Option.none
        else return Option.none
    else return Option.none
  | _, _ => return Option.none

/-- `Nat.sub x 1` where `x` isn't zero, and `Nat.add x 1`. -/
partial def callNext (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hs : tb.succ, hk : tb.prim[f]?, ha : as.nth 0, hb : as.nth 1 with
  | some s, some (.nat k), some a, some b =>
    if two : as.length = 2 ∧ (k = .sub ∨ k = .add) then
      match ← work Γ g b fun P fit θ o => by have := there P fit θ o 1 (by omega); rwa [Ss.nth_args hb] at this with
      | .no h => return some (.no h)
      | .is Δ g v ev =>
        if hv : v = .lit (.nat 1) then
          have h1 : Always tb Γ₀ fun P θ => Gives P (as.args θ 1) (.lit (.nat 1)) := fun P fit θ o => by
            dsimp only; rw [Ss.nth_args hb]; exact Le.lit (hv ▸ ev P fit θ o).2
          if hadd : k = .add then
            let ⟨bs, lb, eb⟩ ← mkFirst a .nil
            let ⟨w, hw⟩ ← mkConst s bs
            return some (.to Δ g w fun P fit θ o => by
              show Eqv P (.const f as.length (as.args θ)) (w.close θ)
              rw [two.1, hw, show bs.length = 1 by rw [lb]; rfl, ← fit.succ hs]
              obtain ⟨_, _, r⟩ := fit.prim
              refine .of_gives fun v => (Runs.add (r f _ (hadd ▸ hk)) (h1 P fit θ o)).trans ?_
              have e : bs.args θ 0 = as.args θ 0 := by rw [eb, Ss.nth_args ha]; rfl
              exact ⟨fun ⟨n, h, hv⟩ => hv ▸ fit.next (e ▸ h), fun h => by
                obtain ⟨n, hn⟩ := fit.prev h
                exact ⟨n, e ▸ hn, h.one (fit.next hn)⟩⟩)
          else match ← work Δ g a fun P fit θ o => by have := there P fit θ o 0 (by omega); rwa [Ss.nth_args ha] at this with
            | .no h => return some (.no h)
            | .is Δ g u eu => match maker tb Δ u with
              | some ⟨c, hc⟩ =>
                if hc' : c = s then
                  let ⟨w, hw⟩ ← mkField tb u 0
                  return some (.to Δ g w fun P fit θ o => by
                    show Eqv P (.const f as.length (as.args θ)) (w.close θ)
                    have is_ := fit.succ hs ▸ hc' ▸ hc P fit θ (g.2 P fit θ o)
                    obtain ⟨n, hn, hp⟩ := Is.pred fit.nats is_ fit.diff
                    refine Eqv.trans ?_ (hw P fit θ ⟨_, hn⟩)
                    obtain ⟨_, _, r⟩ := fit.prim
                    have hsub : k = .sub := two.2.resolve_right hadd
                    have t := there P fit θ o
                    rw [two.1] at t ⊢
                    refine (Runs.sub (r f _ (hsub ▸ hk)) t ?_ (h1 P fit θ o)).same hp
                    rw [Ss.nth_args ha]; exact Le.lit (hn.ge.trans (eu P fit θ o).2))
                else return Option.none
              | Option.none => return Option.none
        else return Option.none
    else return Option.none
  | _, _, _, _ => return Option.none

/-- What a `cases` on an integer becomes, and one on what the runtime has in a form of its own. -/
partial def callPart (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  if let some r ← callInt Γ g f as there then return some r
  match hp : tb.parts[f]? with
  | some (c, i, n) =>
    if hn : n = as.length ∧ i < n then match ha : as.nth i with
      | some a => match ← work Γ g a fun P fit θ o => by have := there P fit θ o i (hn.1 ▸ hn.2); rwa [Ss.nth_args ha] at this with
        | .no h => return some (.no h)
        | .is Δ g u eu => match maker tb Δ u with
          | some ⟨c', hc⟩ =>
            if hc' : c' = c then
              let ⟨w, hw⟩ ← mkField tb u 0
              return some (.to Δ g w fun P fit θ o => by
                show Eqv P (.const f as.length (as.args θ)) (w.close θ)
                have is_ := hc' ▸ hc P fit θ (g.2 P fit θ o)
                have e : Eqv P (as.args θ i) (u.close θ) := by rw [Ss.nth_args ha]; exact eu P fit θ o
                refine Eqv.trans ?_ (hw P fit θ is_.has)
                refine Eqv.trans ?_ (.proj fit.fair e)
                rw [← hn.1]
                exact fit.part hp (hn.1 ▸ there P fit θ o) (e.2.is is_))
            else return Option.none
          | Option.none => return Option.none
      | Option.none => return Option.none
    else return Option.none
  | Option.none => return Option.none

partial def callInt (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  match hI : tb.ints, ha : as.nth 0 with
  | some I, some a =>
    if I.less != some f && I.abs != some f then return Option.none
    if pos : 0 < as.length then
      match ← work Γ g a fun P fit θ o => by have := there P fit θ o 0 pos; rwa [Ss.nth_args ha] at this with
      | .no h => return some (.no h)
      | .is Δ g u eu => match maker tb Δ u with
        | Option.none => ask u; return Option.none
        | some ⟨c, hc⟩ =>
          have e0 : Always tb Γ₀ fun P θ => Eqv P (as.args θ 0) (u.close θ) := fun P fit θ o => by dsimp only; rw [Ss.nth_args ha]; exact eu P fit θ o
          have is_ : Always tb Γ₀ fun P θ => Is P (u.close θ) c := fun P fit θ o => hc P fit θ (g.2 P fit θ o)
          if hl : I.less = some f ∧ as.length = 2 ∧ (c = I.ofNat ∨ I.negSucc = some c) then
            match hN : tb.truth, hb : as.nth 1 with
            | some N, some b => match ← work Δ g b fun P fit θ o => by have := there P fit θ o 1 (by omega); rwa [Ss.nth_args hb] at this with
              | .no h => return some (.no h)
              | .is Δ g v ev => match hv : v with
                | .const d f' (.cons d' x (.lit (.nat 0)) .nil) =>
                  if hz : f' = I.ofNat ∧ d.bound = (Ss.cons d' x (.lit (.nat 0)) .nil).bound ∧ d'.bound = max (S.lit (.nat 0)).bound Ss.nil.bound then
                    let ⟨w, hw⟩ ← mkTruth N true (c != I.ofNat)
                    return some (.to Δ g w fun P fit θ o => by
                      show Eqv P (.const f as.length (as.args θ)) (w.close θ)
                      have t := there P fit θ o
                      have := ev P fit θ o
                      rw [hv, S.const_close hz.2.1, Ss.args_of hz.2.2, hz.1, ← Ss.nth_args hb] at this
                      rw [hl.2.1] at t ⊢
                      refine (fit.less hI hl.1 hN t ((e0 P fit θ o).2.is (is_ P fit θ o)) hl.2.2 (this.trans ?_)).trans (hw P fit.fair θ)
                      refine .const fit.fair fun i hi => ?_
                      have hi : i < 1 := hi
                      rw [show i = 0 by omega]; exact .refl _)
                  else return Option.none
                | _ => return Option.none
            | _, _ => return Option.none
          else if hf : I.abs = some f ∧ as.length = 1 then
            let ⟨w, hw⟩ ← mkField tb u 0
            have ew : Always tb Γ₀ fun P θ => Eqv P (.proj 0 (as.args θ 0)) (w.close θ) := fun P fit θ o =>
              (Eqv.proj fit.fair (e0 P fit θ o)).trans (hw P fit θ (is_ P fit θ o).has)
            if h1 : c = I.ofNat then
              return some (.to Δ g w fun P fit θ o => by
                show Eqv P (.const f as.length (as.args θ)) (w.close θ)
                rw [hf.2]
                exact (fit.abs hI hf.1 (h1 ▸ (e0 P fit θ o).2.is (is_ P fit θ o))).trans (ew P fit θ o))
            else match hs : tb.succ with
              | some s =>
                if h2 : I.negSucc = some c then
                  let ⟨bs, lb, eb⟩ ← mkFirst w .nil
                  let ⟨r, hr⟩ ← mkConst s bs
                  return some (.to Δ g r fun P fit θ o => by
                    show Eqv P (.const f as.length (as.args θ)) (r.close θ)
                    rw [hf.2, hr, show bs.length = 1 by rw [lb]; rfl, ← fit.succ hs]
                    refine (fit.abs' hI hf.1 h2 ((e0 P fit θ o).2.is (is_ P fit θ o))).trans (.const fit.fair fun i hi => ?_)
                    rw [show i = 0 by omega, eb]; exact ew P fit θ o)
                else return Option.none
              | Option.none => return Option.none
          else return Option.none
    else return Option.none
  | _, _ => return Option.none

/-- What a call is by the rules that ask only for its arguments to be there: so it's there itself. -/
partial def total (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (there : HereAll tb Γ₀ as) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  if tb.succ = some f || tb.zero = some f then return ← callSucc Γ g f as there
  if let some r ← callTag Γ g f as there then return some r
  if let some r ← callTest Γ g f as there then return some r
  if let some r ← callPart Γ g f as there then return some r
  if let some r ← callNext Γ g f as there then return some r
  match hk : tb.prim[f]? with
  | Option.none => return Option.none
  | some k => match ← literals Γ g as there (k.prim 64).uses with
    | Option.none => return Option.none
    | some ⟨Δ, g, ls, q⟩ => match hr : runs k as.length (k.prim 64).uses ls with
      | Option.none => return Option.none
      | some r => return some (.to Δ g (.lit r) fun P fit θ o => (runs_gives fit hk hr (there P fit θ o) (q P fit θ o)).eqv)

/-- The runtime's functions on numbers and strings: of literals, and where one argument is enough. -/
partial def callPrim (Γ : Known) (g : Grows tb Γ₀ Γ) (f : Glob) (as : Ss) (h : Val' tb Γ₀ fun θ => .const f as.length (as.args θ)) :
    M tb (Option (Rule tb Γ₀ fun θ => .const f as.length (as.args θ))) := do
  have there : HereAll tb Γ₀ as := fun P fit θ o => call_has (h P fit θ o)
  match hk : tb.prim[f]? with
  | Option.none => return Option.none
  | some k =>
    if let some ⟨Δ, g, ls, q⟩ ← literals Γ g as there (k.prim 64).uses then
      match hr : runs k as.length (k.prim 64).uses ls with
      | Option.none => return Option.none
      | some r => return some (.to Δ g (.lit r) fun P fit θ o => (runs_gives fit hk hr (there P fit θ o) (q P fit θ o)).eqv)
    if two : as.length = 2 then
      match ha : as.nth 0, hb : as.nth 1 with
      | some a, some b =>
        match ← work Γ g a fun P f θ o => by have := there P f θ o 0 (by omega); rwa [Ss.nth_args ha] at this with
        | .no h => return some (.no h)
        | .is Δ g u eu => match ← work Δ g b fun P f θ o => by have := there P f θ o 1 (by omega); rwa [Ss.nth_args hb] at this with
          | .no h => return some (.no h)
          | .is Δ g v ev =>
            have lu {P θ} (fit : tb.Fit P) (o : Γ₀.Ok P θ) : ∀ l, u.lit?.map (·.1) = some l → Gives P (as.args θ 0) (.lit l) := fun l hl => by
              obtain ⟨⟨l', e'⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hl
              rw [Ss.nth_args ha]; exact Le.lit (e' ▸ eu P fit θ o).2
            have lv {P θ} (fit : tb.Fit P) (o : Γ₀.Ok P θ) : ∀ l, v.lit?.map (·.1) = some l → Gives P (as.args θ 1) (.lit l) := fun l hl => by
              obtain ⟨⟨l', e'⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hl
              rw [Ss.nth_args hb]; exact Le.lit (e' ▸ ev P fit θ o).2
            match hl : k.law (u.lit?.map (·.1)) (v.lit?.map (·.1)) (a = b) with
            | some o =>
              -- one of the two, or always the same
              have e : Always tb Γ₀ fun P θ => Eqv P (.const f as.length (as.args θ)) (o.term (as.args θ)) := fun P fit θ q => by
                have h' : Has P (.const f as.length (as.args θ)) := h P fit θ q
                dsimp only
                rw [two] at h' ⊢
                obtain ⟨w, hw, r⟩ := fit.prim
                refine (r f k hk).law (by omega) hl (lu fit q) (lv fit q) (fun hs => ?_) h'
                rw [Ss.nth_args ha, Ss.nth_args hb, of_decide_eq_true hs]
              match ho : o with
              | .fst =>
                return some (.to Δ g u fun P f θ q => (e P f θ q).trans (by
                  rw [ho]; show Eqv P (as.args θ 0) _; rw [Ss.nth_args ha]; exact eu P f θ q))
              | .snd =>
                return some (.to Δ g v fun P f θ q => (e P f θ q).trans (by
                  rw [ho]; show Eqv P (as.args θ 1) _; rw [Ss.nth_args hb]; exact ev P f θ q))
              | .lit l => return some (.to Δ g (.lit l) fun P f θ q => by have := e P f θ q; rw [ho] at this; exact this)
            | Option.none =>
              -- a product with a power of two, a quotient by one
              match hv : v.lit?, hu : u.lit? with
              | some ⟨l, _⟩, _ => match hs : k.shift l with
                | some (k', l') => match tb.prim.fold (fun r f' k => if k = k' then some f' else r) Option.none with
                  | Option.none => return Option.none
                  | some f' =>
                    if hk' : tb.prim[f']? = some k' then
                      let ⟨as0, l0, e0⟩ ← mkFirst (.lit l') .nil
                      let ⟨bs, lb, eb⟩ ← mkFirst a as0
                      let ⟨w, hw⟩ ← mkConst f' bs
                      return some (.to Δ g w fun P fit θ o => by
                        have h' : Has P (.const f as.length (as.args θ)) := h P fit θ o
                        dsimp only
                        rw [hw, show bs.length = 2 by rw [lb, l0]; rfl]
                        rw [two] at h' ⊢
                        obtain ⟨w, hw, r⟩ := fit.prim
                        refine (r f k hk).shift (r f' k' hk') hs (lv fit o l (by rw [hv]; rfl)) ?_ ?_ h'
                        · rw [eb, Ss.nth_args ha]; rfl
                        · rw [eb, e0]; rfl)
                    else return Option.none
                | Option.none => return Option.none
              | Option.none, some ⟨l, _⟩ =>
                if ht : k.turns = true ∧ (k.shift l).isSome then
                  let ⟨as0, l0, e0⟩ ← mkFirst a .nil
                  let ⟨bs, lb, eb⟩ ← mkFirst b as0
                  let ⟨w, hw⟩ ← mkConst f bs
                  return some (.to Δ g w fun P fit θ o => by
                    have h' : Has P (.const f as.length (as.args θ)) := h P fit θ o
                    dsimp only
                    rw [hw, show bs.length = 2 by rw [lb, l0]; rfl]
                    rw [two] at h' ⊢
                    obtain ⟨w, hw, r⟩ := fit.prim
                    refine (r f k hk).turn ht.1 ?_ ?_ h'
                    · rw [eb, Ss.nth_args hb]; rfl
                    · rw [eb, e0, Ss.nth_args ha]; rfl)
                else return Option.none
              | _, _ => return Option.none
      | _, _ => return Option.none
    else return Option.none

/-- One step from `s`, and then as far as it goes. -/
partial def further (Γ : Known) (g : Grows tb Γ₀ Γ) (s : S) (h : Here tb Γ₀ s) : M tb (Worked tb Γ₀ fun θ => s.close θ) := do
  let stay (Δ : Known) (g : Grows tb Γ₀ Δ) : M tb (Worked tb Γ₀ fun θ => s.close θ) := return .is Δ g s (Alw.eq fun _ => rfl)
  -- it goes on with another term
  let on (Δ : Known) (g : Grows tb Γ₀ Δ) (v : S) (e : Same' tb Γ₀ s v) : M tb (Worked tb Γ₀ fun θ => s.close θ) := do
    if v = s then return .is Δ g v e
    return (← work (Δ.seen v) (g.seen (Alw.has e h)) v (Alw.has e h)).from e
  -- it ends there
  let end_ (Δ : Known) (g : Grows tb Γ₀ Δ) (v : S) (e : Same' tb Γ₀ s v) : M tb (Worked tb Γ₀ fun θ => s.close θ) :=
    return .is (Δ.seen v) (g.seen (Alw.has e h)) v e
  match hs : s with
  | .root _ | .lit _ | .erased | .clo .. => stay Γ g
  | .run d σ c =>
    if hd : d.bound = σ.bound then
      have e : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .run (σ.env θ) c := .eq fun _ => hs ▸ S.run_close hd
      return (← code Γ g σ c (e.has h)).from e
    else throw "a term that isn't one"
  | .enter d t =>
    if hd : d.bound = t.bound then
      have e : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .enter (t.close θ) := .eq fun _ => hs ▸ S.enter_close hd
      match ← work Γ g t fun P f θ o => enter_has (e.has h P f θ o) with
      | .no h => return .no h
      | .is Δ g u eu =>
        have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .enter (u.close θ) := e.trans fun P f θ o => .enter f.fair (eu P f θ o)
        match hu : u with
        | .clo d' σ [] b =>
          if hd' : d'.bound = σ.bound then
            have e2 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .run (σ.env θ) b :=
              (e1.trans (.eq fun _ => by rw [hu, S.clo_close hd'])).trans fun _ _ _ _ => into_eqv
            return (← code Δ g σ b (e2.has h)).from e2
          else throw "a term that isn't one"
        | _ => throw "a jump to what is no join point"
    else throw "a term that isn't one"
  | .proj d i t =>
    if hd : d.bound = t.bound then
      have e : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .proj i (t.close θ) := .eq fun _ => hs ▸ S.proj_close hd
      match ← work Γ g t fun P f θ o => proj_has_of (e.has h P f θ o) with
      | .no h => return .no h
      | .is Δ g u eu =>
        have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .proj i (u.close θ) := e.trans fun P f θ o => .proj f.fair (eu P f θ o)
        match fieldOf tb u i with
        | some ⟨v, hv⟩ => on Δ g v (e1.trans fun P f θ o => hv P f θ (proj_has_of (e1.has h P f θ o)))
        | Option.none => do
          let ⟨w, hw⟩ ← mkProj i u
          end_ Δ g w (e1.trans (.eq fun θ => (hw θ).symm))
    else throw "a term that isn't one"
  | .const d f as =>
    if hd : d.bound = as.bound then
      have e : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .const f as.length (as.args θ) := .eq fun _ => hs ▸ S.const_close hd
      match ← call Γ g f as (e.has h) with
      | some (.no h) => return .no h
      | some (.to Δ g v ev) => on Δ g v (e.trans ev)
      | Option.none => match hb : tb.body[f]? with
        | Option.none => stay Γ g
        | some (ps, b) =>
          if l : as.length = ps.length then
            -- (not a second time inside of itself, if it goes on for ever there)
            if tb.loops.contains f then if (← get).shut || (← get).inside.contains f then return ← stay Γ g
            let ⟨σ, hσ⟩ ← mkBind .nil ps as
            have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .run (σ.env θ) b := e.trans fun P fit θ o => by
              show Eqv P (.const f as.length (as.args θ)) (.run (σ.env θ) b)
              rw [hσ, ← bind_eq (as := cut as.length (as.args θ)) fun i hi => ite_eq_left (l ▸ hi)]
              exact call_eqv (fit.body hb).1 (fit.body hb).2.1 (l.trans (fit.body hb).2.2.symm) (call_has (e.has h P fit θ o))
            return (← within f (code Γ g σ b (e1.has h))).from e1
          else if as.length < ps.length then stay Γ g
          else
            -- its first arguments, and then the others
            let ⟨fst, snd, len, all, eq⟩ ← mkParted ps.length as
            if pos : 0 < snd.length then
              let ⟨t, ht⟩ ← mkConst f fst
              let ⟨u, hu⟩ ← mkApp t snd
              on Γ g u (e.trans fun P fit θ o => by
                show Eqv P _ (u.close θ)
                rw [hu, ht, all, len]
                refine Eqv.trans ?_ (const_app (fit.body hb).1 pos).symm
                exact .const fit.fair fun i _ => by rw [eq]; exact .refl _)
            else throw "no arguments left"
    else throw "a term that isn't one"
  | .app d t as =>
    if hd : d.bound = max t.bound as.bound then
      have e : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .app (t.close θ) as.length (as.args θ) := .eq fun _ => hs ▸ S.app_close hd
      if zero : as.length = 0 then return ← on Γ g t (e.trans fun _ _ _ _ => app_nothing zero)
      match ← work Γ g t fun P f θ o => (app_has (e.has h P f θ o)).1 with
      | .no h => return .no h
      | .is Δ g u eu =>
        have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .app (u.close θ) as.length (as.args θ) := e.trans fun P f θ o => .app f.fair (eu P f θ o)
        have e1' := e1
        have there : HereAll tb Γ₀ as := fun P f θ o => (app_has (e.has h P f θ o)).2
        match hu : u with
        | .clo d' σ ps b =>
          if hd' : d'.bound = σ.bound then
            have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .app (.clo (σ.env θ) ps b) as.length (as.args θ) :=
              e1.trans (.eq fun _ => by rw [hu, S.clo_close hd'])
            if l : as.length < ps.length then
              let ⟨τ, hτ⟩ ← mkBind σ (ps.take as.length) as
              let ⟨w, hw⟩ ← mkFn τ (ps.drop as.length) b
              return .is Δ g w (e1.trans fun P f θ o => (beta_few l (there P f θ o)).trans (hτ θ ▸ hw P f.fair θ))
            else if pos : ps = [] then throw "an application of a join point without parameters"
            else if l : as.length = ps.length then
              let ⟨τ, hτ⟩ ← mkBind σ ps as
              have e2 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .run (τ.env θ) b := e1.trans fun P f θ o => by
                show Eqv P _ (.run (τ.env θ) b)
                rw [hτ]; exact beta pos l (there P f θ o)
              return (← code Δ g τ b (e2.has h)).from e2
            else
              let ⟨fst, snd, len, all, eq⟩ ← mkParted ps.length as
              if pos : 0 < snd.length then
                let ⟨v, hv⟩ ← mkApp u fst
                let ⟨w, hw⟩ ← mkApp v snd
                on Δ g w (e1.trans fun P f θ o => by
                  show Eqv P _ (w.close θ)
                  rw [hw, hv, hu, S.clo_close hd', all, len]
                  refine Eqv.trans ?_ (app_app pos).symm
                  exact ⟨.app f.fair (.refl _) fun i _ => by rw [eq]; exact .refl _, .app f.fair (.refl _) fun i _ => by rw [eq]; exact .refl _⟩)
              else throw "no arguments left"
          else throw "a term that isn't one"
        | .const d' f bs =>
          if hd' : d'.bound = bs.bound then
            have e1 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => .app (.const f bs.length (bs.args θ)) as.length (as.args θ) :=
              e1.trans (.eq fun _ => by rw [hu, S.const_close hd'])
            match hc : tb.checks[f]?, hb : bs.nth 0 with
            | some n, some b =>
              if l : bs.length = 1 ∧ n ≤ as.length then
                -- it has looked, and gives what the function itself gives
                let ⟨w, hw⟩ ← mkApp b as
                return ← on Δ g w (e1.trans fun P fit θ o => by
                  show Eqv P _ (w.close θ)
                  have h1 : Has P (.app (.const f bs.length (bs.args θ)) as.length (as.args θ)) := e1.has h P fit θ o
                  rw [l.1] at h1 ⊢
                  rw [hw, ← Ss.nth_args hb]
                  exact (fit.checks hc).app l.2 h1)
              else if bs.length = 1 then
                let ⟨w, hw⟩ ← mkApp u as
                return ← end_ Δ g w (e1'.trans (.eq fun θ => (hw θ).symm))
            | _, _ => pure ()
            if pos : 0 < as.length then
              let ⟨cs, len, hcs⟩ ← mkMore bs as
              let ⟨w, hw⟩ ← mkConst f cs
              on Δ g w (e1.trans fun P fit θ o => by
                show Eqv P _ (w.close θ)
                rw [hw, len, hcs]
                exact app_const (e1.has h P fit θ o) pos)
            else throw "an application to nothing"
          else throw "a term that isn't one"
        | .app d' v bs =>
          if hd' : d'.bound = max v.bound bs.bound then
            if pos : 0 < as.length then
              let ⟨cs, len, hcs⟩ ← mkMore bs as
              let ⟨w, hw⟩ ← mkApp v cs
              have e2 : Alw tb Γ₀ (fun θ => s.close θ) fun θ => w.close θ := e1.trans fun P fit θ o => by
                show Eqv P (.app (u.close θ) _ _) (w.close θ)
                rw [hu, S.app_close hd', hw, len, hcs]; exact app_app pos
              -- (a check that has all its arguments now is through)
              match v with
              | .const _ f _ => if tb.checks.contains f then on Δ g w e2 else end_ Δ g w e2
              | _ => end_ Δ g w e2
            else throw "an application to nothing"
          else throw "a term that isn't one"
        | .erased => return .is Δ g .erased (e1.trans fun P f θ o => by
            show Eqv P (.app (u.close θ) _ _) .erased
            rw [hu]; exact app_erased (there P f θ o))
        | _ => do
          let ⟨w, hw⟩ ← mkApp u as
          end_ Δ g w (e1.trans (.eq fun θ => (hw θ).symm))
    else throw "a term that isn't one"

/-- The same for code. -/
partial def code (Γ : Known) (g : Grows tb Γ₀ Γ) (σ : Ss) (c : Code) (h : Val' tb Γ₀ fun θ => .run (σ.env θ) c) :
    M tb (Worked tb Γ₀ fun θ => .run (σ.env θ) c) := do
  -- (what `c` is, once one has looked)
  have c_is {d : Code} (hc : c = d) : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => .run (σ.env θ) d := .eq fun _ => by rw [hc]
  match hc : c with
  | .let_ x v k =>
    have e := c_is hc
    have h' := e.has h
    let ⟨t, ht⟩ ← mkVal σ v
    have here_ : Here tb Γ₀ t := fun P f θ o => by
      show Has P (t.close θ); rw [ht]; exact let_has (h' P f θ o)
    match ← work (Γ.seen t) (g.seen here_) t here_ with
    | .no h => return .no h
    | .is Δ g u eu =>
      let ⟨τ, hτ⟩ ← mkSet σ x u
      have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => .run (τ.env θ) k := e.trans fun P f θ o => by
        refine (let_eqv f.fair (let_has (h' P f θ o))).trans ?_
        show Eqv P _ (.run (τ.env θ) k)
        rw [hτ, ← ht]; exact .set f.fair (eu P f θ o)
      return (← code Δ g τ k (e.has h)).from e
  | .func jp x ps b k =>
    let ⟨t, ht⟩ ← mkFn σ ps b
    let ⟨τ, hτ⟩ ← mkSet σ x t
    have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => .run (τ.env θ) k := (c_is hc).trans fun P f θ _ => by
      refine func_eqv.trans ?_
      show Eqv P _ (.run (τ.env θ) k)
      rw [hτ]; exact .set f.fair (ht P f.fair θ)
    return (← code (Γ.function x t) (g.trans .find) τ k (e.has h)).from e
  | .jmp j [] =>
    let ⟨s, hs⟩ ← lookup σ j
    let ⟨t, ht⟩ ← mkEnter s
    have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => t.close θ := (c_is hc).trans fun P f θ _ => by
      show Eqv P _ (t.close θ)
      rw [ht, hs]; exact enter_eqv
    return (← work (Γ.jump s t) (g.trans .find) t (e.has h)).from e
  | .jmp j (a :: as) =>
    let ⟨s, hs⟩ ← lookup σ j
    let ⟨ss, len, hss⟩ ← mkArgs σ (a :: as)
    let ⟨t, ht⟩ ← mkApp s ss
    have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => t.close θ := (c_is hc).trans fun P f θ _ => by
      show Eqv P _ (t.close θ)
      rw [ht, hs, len, hss]; exact jmp_eqv
    return (← work (Γ.jump s t) (g.trans .find) t (e.has h)).from e
  | .cases ty x alts =>
    have e0 := c_is hc
    have h' := e0.has h
    let ⟨s, hs⟩ ← lookup σ x
    have by_ : Always tb Γ₀ fun P θ => ∃ c, Is P (s.close θ) c := fun P f θ o => by
      show ∃ c, Is P (s.close θ) c; rw [hs]; exact cases_is (h' P f θ o)
    match ← work Γ g s fun P f θ o => (by_ P f θ o).elim fun _ => Is.has with
    | .no h => return .no h
    | .is Δ g u eu =>
      have by_ : Always tb Γ₀ fun P θ => ∃ c, Is P (u.close θ) c := fun P f θ o => (by_ P f θ o).imp fun _ => (eu P f θ o).1.is
      have back : Always tb Γ₀ fun P θ => ∀ c, Is P (u.close θ) c → Is P (σ.env θ x) c := fun P f θ o c k => hs θ ▸ (eu P f θ o).2.is k
      -- those that aren't named
      let other (Δ : Known) (g : Grows tb Γ₀ Δ) (no : Always tb Γ₀ fun P θ => ∀ c, c ∈ alts.named → ¬ Is P (u.close θ) c) :
          M tb (Worked tb Γ₀ fun θ => .run (σ.env θ) c) := do
        have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => others (σ.env θ) alts := e0.trans fun P f θ o =>
          cases_other ((by_ P f θ o).imp (back P f θ o)) fun c hc k => no P f θ o c hc ((eu P f θ o).1.is (hs θ ▸ k))
        match ho : alts.other with
        | some b =>
          have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => .run (σ.env θ) b := e.trans (.eq fun θ => others_some ho)
          return (← code Δ g σ b (e.has h)).from e
        | Option.none =>
          have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun _ => .none := e.trans (.eq fun θ => others_none ho)
          return .no fun P f θ o => (e.has h P f θ o).elim fun _ => not_none
      match maker tb Δ u with
      | some ⟨m, hm⟩ =>
        have is_ : Made tb Γ₀ u m := .back g hm
        match ha : alts.at_ m with
        | some (ys, b) =>
          let ⟨τ, hτ⟩ ← mkFieldsOf tb u σ 0 ys
          have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => .run (τ.env θ) b := e0.trans fun P f θ o => by
            refine (cases_eqv (back P f θ o m (is_ P f θ o))).trans ?_
            rw [pick_at ha]
            refine .run f.fair fun y _ => Eqv.trans ?_ (hτ P f θ (is_ P f θ o).has y)
            refine bind_rel (R := Eqv P) (fun i _ => ?_) fun _ => .refl _
            rw [Nat.zero_add, ← hs]; exact .proj f.fair (eu P f θ o)
          return (← code Δ g τ b (e.has h)).from e
        | Option.none => other Δ g fun P f θ o d hd k => named_at ha ((is_ P f θ o).one k ▸ hd)
      | Option.none => match noneOf Δ u alts.named with
        | some ⟨no⟩ => other Δ g fun P f θ o c hc => no c hc P f θ (g.2 P f θ o)
        | Option.none =>
          -- nobody knows
          let ⟨τ, hτ⟩ ← mkAt x u σ
          let ⟨t, ht⟩ ← mkStuck τ (.cases ty x alts)
          have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => t.close θ := e0.trans fun P f θ o => by
            refine Eqv.trans (.run f.fair fun y _ => ?_) (ht P f.fair θ)
            rw [hτ]
            by_cases ey : y = x
            · rw [ey, show set (σ.env θ) x (u.close θ) x = u.close θ from ite_eq_left rfl, ← hs]; exact eu P f θ o
            · rw [show set (σ.env θ) x (u.close θ) y = σ.env θ y from ite_eq_right ey]; exact .refl _
          return .is (Δ.learnCon u) (g.con' by_) t e
  | .ret x =>
    let ⟨s, hs⟩ ← lookup σ x
    have e : Alw tb Γ₀ (fun θ => .run (σ.env θ) c) fun θ => s.close θ := (c_is hc).trans fun P f θ _ => by
      show Eqv P _ (s.close θ); rw [hs]; exact ret_eqv
    return (← work Γ g s (e.has h)).from e
  | .unreach => return .no fun P f θ o => ((c_is hc).has h P f θ o).elim fun _ => no_unreach
  | .alt .. => return .no fun P f θ o => ((c_is hc).has h P f θ o).elim fun _ => no_alt
  | .rest _ => return .no fun P f θ o => ((c_is hc).has h P f θ o).elim fun _ => no_rest
  | .none => return .no fun P f θ o => ((c_is hc).has h P f θ o).elim fun _ => no_code

end

/-- What more is known once all that wasn't worked out to the end has been tried again; or that it can't be. -/
inductive Learnt (tb : Tables) (Γ : Known) where
  | no (h : Always tb Γ fun _ _ => False)
  | more (Δ : Known) (g : Grows tb Γ Δ)

/-- Whether the call `s` gives, by what's known now, what another constructor made than was learned of it before. -/
partial def clash (Γ : Known) (g : Grows tb Γ₀ Γ) (s : S) : M tb (Option (Yes (Always tb Γ₀ fun _ _ => False))) := do
  match hs : s, hc : (Γ.info s).is with
  | .const d f as, some c =>
    if tb.asks f then
      match hereAll tb Γ as with
      | Option.none => return Option.none
      | some ⟨there⟩ =>
        if hd : d.bound = as.bound then
          have e : ∀ θ, s.close θ = .const f as.length (as.args θ) := fun _ => by rw [hs, S.const_close hd]
          match ← total Γ g f as (there.back g) with
          | some (.no h) => return some ⟨h⟩
          | some (.to Δ g' v ev) => match maker tb Δ v with
            | some ⟨c', hv⟩ =>
              if ne : c ≠ c' then
                return some ⟨fun P f θ o => by
                  have k : Is P (s.close θ) c := known_is hc P f θ (g.2 P f θ o)
                  rw [e] at k
                  exact ne (k.one ((ev P f θ o).2.is (hv P f θ (g'.2 P f θ o))))⟩
              else return Option.none
            | Option.none => return Option.none
          | Option.none => return Option.none
        else return Option.none
    else return Option.none
  | _, _ => return Option.none

/-- `u` is known better: what waited for that is tried again. -/
partial def refresh (u : S) (Γ : Known) (g : Grows tb Γ₀ Γ) : M tb (Learnt tb Γ₀) := do
  modify fun st => { st with learned := st.learned + 1 }
  let now := (← get).learned
  let rec go (l : List S) (Δ : Known) (g : Grows tb Γ₀ Δ) : M tb (Learnt tb Γ₀) := match l with
    | [] => return .more Δ g
    | s :: l => match here tb Δ s with
      | Option.none => go l Δ g
      | some ⟨h⟩ => do
        -- a call can't give what another constructor made than was learned
        if let some ⟨no⟩ ← clash Δ g s then return .no no
        match ← work Δ g s (h.back g) with
        | .no h => return .no h
        | .is Δ g t _ => if t = s then go l (Δ.waiting tb s) (g.trans .waiting) else go l Δ g
  go (Γ.index.stuck[u]?.getD []).reverse (Γ.find fun ix => { ix with stuck := ix.stuck.erase u, now, since := ix.since.insert u now }) (g.trans .find)

end Lcnf
