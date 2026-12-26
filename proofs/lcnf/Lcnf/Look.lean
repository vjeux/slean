import Lcnf.Known

/-!
# Looking at a term

What the comparison can say of a term without going through any code: whether it has a value, which constructor made it, and a simpler term
that is the same.
-/

namespace Lcnf
variable {tb : Tables} {Γ : Known} {P : Prog} {θ : Nat → T}

/-- `p`, and its proof. -/
abbrev Yes (p : Prop) := PLift p

theorem S.run_close {d σ c} (h : d.bound = Ss.bound σ) : (S.run d σ c).close θ = .run (σ.env θ) c :=
  (ite_eq_left h : (if d.bound = σ.bound then T.run (σ.env θ) c else .none) = _)
theorem S.clo_close {d σ ps b} (h : d.bound = Ss.bound σ) : (S.clo d σ ps b).close θ = .clo (σ.env θ) ps b :=
  (ite_eq_left h : (if d.bound = σ.bound then T.clo (σ.env θ) ps b else .none) = _)
theorem S.const_close {d f as} (h : d.bound = Ss.bound as) : (S.const d f as).close θ = .const f as.length (as.args θ) :=
  (ite_eq_left h : (if d.bound = as.bound then T.const f as.length (as.args θ) else .none) = _)
theorem S.app_close {d s as} (h : d.bound = max (S.bound s) (Ss.bound as)) : (S.app d s as).close θ = .app (s.close θ) as.length (as.args θ) :=
  (ite_eq_left h : (if d.bound = max s.bound as.bound then T.app (s.close θ) as.length (as.args θ) else .none) = _)
theorem S.proj_close {d i s} (h : d.bound = S.bound s) : (S.proj d i s).close θ = .proj i (s.close θ) :=
  (ite_eq_left h : (if d.bound = s.bound then T.proj i (s.close θ) else .none) = _)
theorem S.enter_close {d s} (h : d.bound = S.bound s) : (S.enter d s).close θ = .enter (s.close θ) :=
  (ite_eq_left h : (if d.bound = s.bound then T.enter (s.close θ) else .none) = _)

/-- All of these have values. -/
abbrev HereAll (tb : Tables) (Γ : Known) (as : Ss) : Prop := Always tb Γ fun P θ => ∀ i, i < as.length → Has P (as.args θ i)

theorem has_erased : Has P .erased := ⟨_, gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩⟩
theorem has_lit {l} : Has P (.lit l) := ⟨_, gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩⟩

theorem known_has {s} (h : (Γ.info s).has = true) : Here tb Γ s := fun _ _ _ o => (o.info s).has h
theorem known_is {s c} (h : (Γ.info s).is = some c) : Made tb Γ s c := fun _ _ _ o => (o.info s).is c h
theorem known_con {s} (h : (Γ.info s).con = true) : Always tb Γ fun P θ => ∃ c, Is P (s.close θ) c := fun _ _ _ o => (o.info s).con h
theorem known_takes {s r} (h : r ≤ (Γ.info s).takes) : Always tb Γ fun P θ => Takes P r (s.close θ) := fun _ _ _ o => (o.info s).takes.mono h
theorem known_cur {s t} (h : (Γ.info s).cur = some t) : Same' tb Γ s t := fun _ _ _ o => (o.info s).cur t h
theorem known_ge {s a} (h : a ∈ (Γ.info s).ge) : Does tb Γ a s := fun _ _ _ o => (o.info s).ge a h
theorem known_isnt {s c} (h : c ∈ (Γ.info s).isnt) : Always tb Γ fun P θ => ¬ Is P (s.close θ) c := fun _ _ _ o => (o.info s).isnt c h

theorem known_among {s cs} (h : (Γ.info s).among = some cs) : Always tb Γ fun P θ => ∃ c, c ∈ cs ∧ Is P (s.close θ) c := fun _ _ _ o => (o.info s).among cs h

/-- Whether `s` is known to be a number. -/
def number (tb : Tables) (Γ : Known) (s : S) : Option (Yes (Always tb Γ fun P θ => ∃ n, Gives P (s.close θ) (.lit (.nat n)))) := match h : (Γ.info s).among, hz : tb.zero, hs : tb.succ with
  | some cs, some z, some c => if hc : ∀ d, d ∈ cs → d = z ∨ d = c then
      some ⟨fun P f θ o => by
        obtain ⟨d, hd, k⟩ := known_among h P f θ o
        exact k.number f.nats f.diff ((hc d hd).imp (f.zero hz ▸ ·) (f.succ hs ▸ ·))⟩ else Option.none
  | _, _, _ => Option.none

/-- Which constructor made `s`, and how many fields it has. -/
theorem proj_here {i s c p k} (hc : tb.ctor[c]? = some (p, k)) (hi : i < k) (h : Made tb Γ s c) :
    Always tb Γ fun P θ => Has P (.proj i (s.close θ)) := fun P f θ o => (h P f θ o).proj_has f.nats (f.ctor hc) hi

theorem Here.lit {l} : Here tb Γ (.lit l) := fun _ _ _ _ => has_lit
theorem Here.erased : Here tb Γ .erased := fun _ _ _ _ => has_erased
theorem Here.clo {d σ ps b} (h : d.bound = Ss.bound σ) : Here tb Γ (.clo d σ ps b) := fun P _ θ _ => by
  show Has P _; rw [S.clo_close h]; exact ⟨_, clo_self⟩
theorem Here.ctor {d f as p k} (h : d.bound = Ss.bound as) (hc : tb.ctor[f]? = some (p, k)) (len : as.length = p + k) (r : HereAll tb Γ as) :
    Here tb Γ (.const d f as) := fun P fit θ o => by
  show Has P _; rw [S.const_close h]; exact ⟨_, ctor_self (fit.ctor hc) len (r P fit θ o)⟩
/-- How many arguments `f` takes. -/
def Tables.takes (tb : Tables) (f : Glob) : Option { n : Nat // ∀ P, tb.Fit P → P.ctor f = Option.none ∧ P.arity f = n } := match hb : tb.body[f]? with
  | some (ps, _) => some ⟨ps.length, fun _ fit => ⟨(fit.body hb).1, (fit.body hb).2.2⟩⟩
  | Option.none => match ha : tb.arity[f]? with
    | some n => some ⟨n, fun _ fit => fit.arity ha⟩
    | Option.none => Option.none

theorem Here.few {d f as n} (h : d.bound = Ss.bound as) (hf : ∀ P, tb.Fit P → P.ctor f = Option.none ∧ P.arity f = n) (l : as.length < n)
    (r : HereAll tb Γ as) : Here tb Γ (.const d f as) := fun P fit θ o => by
  show Has P _; rw [S.const_close h]
  exact ⟨_, Lcnf.few (hf P fit).1 ((hf P fit).2 ▸ l) (r P fit θ o)⟩
theorem Here.proj {d i t c p k} (h : d.bound = S.bound t) (ht : (Γ.info t).is = some c) (hc : tb.ctor[c]? = some (p, k)) (hi : i < k) :
    Here tb Γ (.proj d i t) := fun P fit θ o => by
  show Has P _; rw [S.proj_close h]; exact proj_here hc hi (known_is ht) P fit θ o
theorem Here.pred {d t c} (h : d.bound = S.bound t) (ht : (Γ.info t).is = some c) (hc : tb.succ = some c) : Here tb Γ (.proj d 0 t) := fun P fit θ o => by
  show Has P _; rw [S.proj_close h]
  exact (Is.pred fit.nats (fit.succ hc ▸ known_is ht P fit θ o) fit.diff).elim fun _ h => ⟨_, h.2⟩
theorem Here.next {d f x s d'} (h : d.bound = Ss.bound (.cons d' x s .nil)) (h' : d'.bound = max (S.bound s) (Ss.bound .nil)) (hf : tb.succ = some f)
    (hn : Always tb Γ fun P θ => ∃ n, Gives P (s.close θ) (.lit (.nat n))) : Here tb Γ (.const d f (.cons d' x s .nil)) := fun P fit θ o => by
  show Has P _; rw [S.const_close h, ← fit.succ hf]
  obtain ⟨n, hn⟩ := hn P fit θ o
  exact ⟨_, fit.next (n := n) (by rw [Ss.args_of h']; exact hn)⟩
theorem HereAll.nil : HereAll tb Γ .nil := fun _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
theorem HereAll.cons {d x s r} (h : d.bound = max (S.bound s) (Ss.bound r)) (a : Here tb Γ s) (b : HereAll tb Γ r) :
    HereAll tb Γ (.cons d x s r) := fun P f θ o i hi => by
  rw [Ss.args_of h]
  cases i with
  | zero => exact a P f θ o
  | succ i => exact b P f θ o i (Nat.lt_of_succ_lt_succ hi)

mutual
/-- Whether `s` has a value, as far as one sees. -/
def here (tb : Tables) (Γ : Known) (s : S) : Option (Yes (Here tb Γ s)) :=
  if h : (Γ.info s).has = true then some ⟨known_has h⟩
  else match h : (Γ.info s).is with
  | some _ => some ⟨fun P f θ o => (known_is h P f θ o).has⟩
  | Option.none =>
    if h : (Γ.info s).con = true then some ⟨fun P f θ o => (known_con h P f θ o).elim fun _ => Is.has⟩
    else match s with
    | .lit _ => some ⟨.lit⟩
    | .erased => some ⟨.erased⟩
    | .clo d σ ps b => if h : d.bound = σ.bound then some ⟨.clo h⟩ else Option.none
    | .const d f as =>
      if h : d.bound = as.bound then
        match hc : tb.ctor[f]? with
        | some (p, k) => if len : as.length = p + k then do
            let ⟨r⟩ ← hereAll tb Γ as
            some ⟨.ctor h hc len r⟩
          else Option.none
        | Option.none => match tb.takes f with
          | some ⟨n, hn⟩ => if l : as.length < n then do
              let ⟨r⟩ ← hereAll tb Γ as
              some ⟨.few h hn l r⟩
            else Option.none
          | Option.none => match as with
            -- the number after one
            | .cons d' x s .nil => if hf : tb.succ = some f ∧ d'.bound = max s.bound Ss.nil.bound then
                (number tb Γ s).map fun ⟨hn⟩ => ⟨.next h hf.2 hf.1 hn⟩ else Option.none
            | _ => Option.none
      else Option.none
    | .proj d i t =>
      if h : d.bound = t.bound then
        match ht : (Γ.info t).is with
        | some c => match hc : tb.ctor[c]? with
          | some (p, k) => if hi : i < k then some ⟨.proj h ht hc hi⟩ else Option.none
          | Option.none => if hs : tb.succ = some c ∧ i = 0 then some ⟨hs.2 ▸ .pred h ht hs.1⟩ else Option.none
        | Option.none => Option.none
      else Option.none
    | _ => Option.none
def hereAll (tb : Tables) (Γ : Known) (as : Ss) : Option (Yes (HereAll tb Γ as)) := match as with
  | .nil => some ⟨.nil⟩
  | .cons d _ s r => if h : d.bound = max s.bound r.bound then do
      let ⟨a⟩ ← here tb Γ s
      let ⟨b⟩ ← hereAll tb Γ r
      some ⟨.cons h a b⟩
    else Option.none
end

/-- How many arguments the function `s` still wants. -/
def wants (tb : Tables) (Γ : Known) (s : S) : Option { r : Nat // Always tb Γ fun P θ => Wants P r (s.close θ) } := match s with
  | .clo d σ ps b => if h : d.bound = σ.bound ∧ ps ≠ [] then
      some ⟨ps.length, fun P f θ _ => by show Wants P _ (S.close θ _); rw [S.clo_close h.1]; exact .clo h.2⟩ else Option.none
  | .const d f as => if h : d.bound = as.bound then match tb.takes f with
      | some ⟨n, hn⟩ => if l : as.length < n then do
          let ⟨r⟩ : Yes (HereAll tb Γ as) ← if has : (Γ.info (.const d f as)).has = true then some ⟨fun P f θ o => by
              have := known_has has P f θ o
              dsimp only at this
              rw [S.const_close h] at this; exact call_has this⟩ else hereAll tb Γ as
          some ⟨n - as.length, fun P fit θ o => by
            show Wants P _ (S.close θ _); rw [S.const_close h]
            exact .const (hn P fit).1 (by rw [(hn P fit).2]; omega) (by omega) (r P fit θ o)⟩
        else Option.none
      | Option.none => Option.none
    else Option.none
  | _ => Option.none

theorem Made.zero {c} (h : tb.zero = some c) : Made tb Γ (.lit (.nat 0)) c := fun _ f _ _ => ⟨_, lit_self, congrArg some (f.zero h)⟩
theorem Made.succ {c n} (h : tb.succ = some c) : Made tb Γ (.lit (.nat (n + 1))) c := fun _ f _ _ => ⟨_, lit_self, congrArg some (f.succ h)⟩
theorem Made.ctor {d c as p k} (h : d.bound = Ss.bound as) (hc : tb.ctor[c]? = some (p, k)) (len : as.length = p + k) (r : HereAll tb Γ as) :
    Made tb Γ (.const d c as) c := fun P f θ o => by
  show Is P _ c; rw [S.const_close h]
  refine ⟨_, ctor_self (f.ctor hc) len (r P f θ o), ?_⟩
  unfold con; dsimp only; rw [f.ctor hc]; rfl

/-- `Nat.succ` of something is the number after that, if it has a value. -/
theorem succ_value {P : Prog} (f : tb.Fit P) {as : Nat → T} (h : Has P (.const P.succ 1 as)) :
    ∃ n, Gives P (as 0) (.lit (.nat n)) ∧ Gives P (.const P.succ 1 as) (.lit (.nat (n + 1))) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨n, hn⟩ := f.prev hv
  exact ⟨n, hn, f.next hn⟩

theorem Made.next {d c as} (h : d.bound = Ss.bound as) (hc : tb.succ = some c) (len : as.length = 1) (r : Here tb Γ (.const d c as)) :
    Made tb Γ (.const d c as) c := fun P f θ o => by
  have := r P f θ o
  show Is P _ c
  dsimp only at this
  rw [S.const_close h, len, ← f.succ hc] at this ⊢
  obtain ⟨n, _, hn⟩ := succ_value f this
  exact ⟨_, hn, rfl⟩

theorem Made.whole {d c as p k} (h : d.bound = Ss.bound as) (hc : tb.ctor[c]? = some (p, k)) (r : Here tb Γ (.const d c as)) :
    Made tb Γ (.const d c as) c := fun P f θ o => by
  have := r P f θ o
  show Is P _ c
  dsimp only at this
  rw [S.const_close h] at this ⊢
  refine ⟨_, ctor_self (f.ctor hc) (ctor_full (f.ctor hc) this) (call_has this), ?_⟩
  unfold con; dsimp only; rw [f.ctor hc]; rfl

/-- Which constructor made `s`. -/
def maker (tb : Tables) (Γ : Known) (s : S) : Option { c : Glob // Made tb Γ s c } :=
  match h : (Γ.info s).is with
  | some c => some ⟨c, known_is h⟩
  | Option.none => match hs : s with
    | .lit (.nat 0) => match hz : tb.zero with
      | some c => some ⟨c, .zero hz⟩
      | Option.none => Option.none
    | .lit (.nat (n + 1)) => match hz : tb.succ with
      | some c => some ⟨c, .succ hz⟩
      | Option.none => Option.none
    | .const d c as =>
      if h : d.bound = as.bound then match hc : tb.ctor[c]? with
        | some (p, k) =>
          if has : (Γ.info s).has = true then some ⟨c, .whole h hc (hs ▸ known_has has)⟩
          else if len : as.length = p + k then do
            let ⟨r⟩ ← hereAll tb Γ as
            some ⟨c, .ctor h hc len r⟩
          else Option.none
        | Option.none =>
          if hs' : tb.succ = some c ∧ as.length = 1 ∧ (Γ.info s).has = true then some ⟨c, .next h hs'.1 hs'.2.1 (hs ▸ known_has hs'.2.2)⟩ else Option.none
      else Option.none
    | _ => Option.none

/-- The argument `i`. -/
def Ss.nth : Ss → Nat → Option S
  | .nil, _ => Option.none
  | .cons d _ s r, i => if d.bound = max s.bound r.bound then match i with
      | 0 => some s
      | i + 1 => r.nth i
    else Option.none

theorem Ss.nth_args : ∀ {as : Ss} {i s}, as.nth i = some s → as.args θ i = s.close θ
  | .nil, _, _, h => by cases h
  | .cons d x t r, i, s, h => by
    unfold Ss.nth at h
    split at h
    · next e =>
      rw [Ss.args_of e]
      cases i with
      | zero => cases h; rfl
      | succ i => exact Ss.nth_args h
    · cases h

/-- Whether `b` can't do all that `a` does, by a look at them: they were made by other constructors, or are other numbers. -/
def apart (tb : Tables) (fuel : Nat) (a b : S) : Bool := match fuel with
  | 0 => false
  | fuel + 1 => match a, b with
    | .lit l, .lit l' => l != l'
    | .lit (.nat _), .const .. => false
    | .const .., .lit (.nat _) => false
    | .const _ c as, .const _ c' bs => tb.ctor.contains c && tb.ctor.contains c' && (c != c' || args fuel as bs)
    | .const _ c _, .lit _ | .const _ c _, .clo .. | .lit _, .const _ c _ | .clo .., .const _ c _ => tb.ctor.contains c
    | .lit _, .clo .. | .clo .., .lit _ => true
    | _, _ => false
where args (fuel : Nat) : Ss → Ss → Bool
  | .cons _ _ s r, .cons _ _ s' r' => apart tb fuel s s' || args fuel r r'
  | _, _ => false

end Lcnf
