import Lcnf.Follow
import Lcnf.Copy

/-!
# The comparison

`prove` goes through the new code. Each `let` there needs a value: one that the old code has worked out, too, or one that takes no work. Where the
new code asks which constructor made something, the old code has to ask as well, and both go on for each constructor. What the new code gives at
the end has to do all that the old code's does (`le`): functions by what they do with any arguments.

Nothing hangs on how it searches: whatever it says yes to comes with its proof.
-/

namespace Lcnf
variable {tb : Tables} {Γ₀ : Known}

/-- `C`, and what more is known by now. -/
structure With (tb : Tables) (Γ : Known) (C : Prop) where
  Δ : Known
  g : Grows tb Γ Δ
  yes : C

/-! ### Rules -/

section rules
variable {Γ : Known} {C : Prog → (Nat → T) → Prop}

/-- What holds whichever constructor made `u` holds. -/
theorem split_rule {u : S} (con : Always tb Γ fun P θ => ∃ c, Is P (u.close θ) c) (cs : List Glob)
    (each : ∀ c, c ∈ cs → Always tb (Γ.learnIs u c) C) (others : Always tb (Γ.learnIsnt u cs) C) : Always tb Γ C := fun P f θ o => by
  obtain ⟨c, h⟩ := con P f θ o
  by_cases m : c ∈ cs
  · exact each c m P f θ (Known.learnIs_ok o h)
  · exact others P f θ (Known.learnIsnt_ok o fun d hd k => m (h.one k ▸ hd))

/-- The old term has a value: otherwise there's nothing to be shown. -/
theorem assume_rule {a : S} {t : (Nat → T) → T} (h : Always tb (Γ.learnHas a) fun P θ => Le P (a.close θ) (t θ)) :
    Always tb Γ fun P θ => Le P (a.close θ) (t θ) := fun P f θ o =>
  .fold fun v hv => (h P f θ (Known.learnHas_ok o ⟨v, hv⟩)).unfold hv

/-- The roots from the `m`th on, `r` of them, have values. -/
def Known.there (Γ : Known) (m : Nat) : Nat → Known
  | 0 => Γ
  | r + 1 => (Γ.there m r).learnHas (.root (m + r))

theorem Known.there_ok {m P θ} (o : Γ.Ok P θ) : ∀ {r}, (∀ i, i < r → Has P (θ (m + i))) → (Γ.there m r).Ok P θ
  | 0, _ => o
  | r + 1, h => Known.learnHas_ok (Known.there_ok o fun i hi => h i (Nat.lt_succ_of_lt hi)) (h r (Nat.lt_succ_self r))

/-- And these terms have. -/
def learnAll (Γ : Known) : (as : Ss) → { Δ : Known // ∀ P θ, Γ.Ok P θ → (∀ i, i < as.length → Has P (as.args θ i)) → Δ.Ok P θ }
  | .nil => ⟨Γ, fun _ _ o _ => o⟩
  | .cons d x s r => if e : d.bound = max s.bound r.bound then
      let ⟨Δ, h⟩ := learnAll Γ r
      ⟨Δ.learnHas s, fun P θ o k => by
        rw [Ss.args_of e] at k
        exact Known.learnHas_ok (h P θ o fun i hi => k (i + 1) (Nat.succ_lt_succ hi)) (k 0 (Nat.succ_pos _))⟩
    else ⟨Γ, fun _ _ o _ => o⟩

/-- `r` new roots. -/
def Known.fresh (Γ : Known) (r : Nat) : Known := (Γ.more r).there Γ.next r

/-- **Functions that do the same with any `r` arguments:** new roots stand for these. -/
theorem fn_rule {r : Nat} {a b : S} {as : Ss} (ba : a.bound ≤ Γ.next) (bb : b.bound ≤ Γ.next)
    (wa : Always tb Γ fun P θ => Takes P r (a.close θ)) (wb : Always tb Γ fun P θ => Wants P r (b.close θ))
    (has : ∀ θ i, i < r → as.args θ i = θ (Γ.next + i))
    (k : Always tb (Γ.fresh r) fun P θ => Le P (.app (a.close θ) r (as.args θ)) (.app (b.close θ) r (as.args θ))) :
    Does tb Γ a b := fun P f θ o =>
  fn_le f.fair (wa P f θ o) (wb P f θ o) fun cs there => by
    let η : Nat → T := fun i => if i < Γ.next then θ i else cs (i - Γ.next)
    have old : ∀ i, i < Γ.next → θ i = η i := fun i hi => (ite_eq_left hi).symm
    have new : ∀ i, η (Γ.next + i) = cs i := fun i => by
      show (if Γ.next + i < Γ.next then _ else _) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have : Le P (.app (a.close η) r (as.args η)) (.app (b.close η) r (as.args η)) :=
      k P f η (Known.there_ok (Known.more_ok o old) fun i hi => by rw [new]; exact there i hi)
    rw [← S.close_eq old a ba, ← S.close_eq old b bb] at this
    refine Le.trans ?_ (this.trans ?_)
    · exact .app f.fair (.refl _) fun i hi => by rw [has η i hi, new]; exact .refl _
    · exact .app f.fair (.refl _) fun i hi => by rw [has η i hi, new]; exact .refl _

/-- **One that gives a function,** whatever `k` arguments it's given: new roots stand for these. -/
theorem stage_rule {k r : Nat} {a : S} {as : Ss} (ba : a.bound ≤ Γ.next) (wa : Always tb Γ fun P θ => Wants P k (a.close θ))
    (has : ∀ θ i, i < k → as.args θ i = θ (Γ.next + i))
    (then_ : Always tb (Γ.fresh k) fun P θ => Takes P (r - k) (.app (a.close θ) k (as.args θ))) : Always tb Γ fun P θ => Takes P r (a.close θ) :=
  fun P f θ o => (wa P f θ o).stage fun cs there => by
    let η : Nat → T := fun i => if i < Γ.next then θ i else cs (i - Γ.next)
    have old : ∀ i, i < Γ.next → θ i = η i := fun i hi => (ite_eq_left hi).symm
    have new : ∀ i, η (Γ.next + i) = cs i := fun i => by
      show (if Γ.next + i < Γ.next then _ else _) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have : Takes P (r - k) (.app (a.close η) k (as.args η)) :=
      then_ P f η (Known.there_ok (Known.more_ok o old) fun i hi => by rw [new]; exact there i hi)
    rw [← S.close_eq old a ba] at this
    exact this.le f.fair (.app f.fair (.refl _) fun i hi => by rw [has η i hi, new]; exact .refl _)
end rules

/-- The new roots, as arguments. -/
def mkRoots (m : Nat) : (r : Nat) → M tb { as : Ss // as.length = r ∧ ∀ θ i, i < r → as.args θ i = θ (m + i) }
  | 0 => return ⟨.nil, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | r + 1 => do
    let ⟨as, len, h⟩ ← mkRoots (m + 1) r
    let ⟨t, ht⟩ ← keep (.root m)
    let ⟨bs, l, e⟩ ← mkFirst t as
    return ⟨bs, by rw [l, len], fun θ i hi => by
      rw [e]
      cases i with
      | zero => show t.close θ = _; rw [ht]; rfl
      | succ i => exact (h θ i (by omega)).trans (by rw [show m + 1 + i = m + (i + 1) by omega])⟩

theorem get_none {θ : Nat → T} {x : Var} : ∀ {σ : Ss}, σ.get x = Option.none → σ.env θ x = .none
  | .nil, _ => rfl
  | .cons d y s r, h => by
    unfold Ss.get at h
    split at h
    · next e =>
      rw [Ss.env_of e]
      split at h
      · cases h
      · next e' => exact (ite_eq_right e').trans (get_none h)
    · next e => unfold Ss.env; rw [ite_eq_right e]; rfl

/-- What the old code can't go past: a term, and the constructors that are asked for there. (Not for ever: a constant may be its own code.) -/
def blocker (tb : Tables) (Γ : Known) (s : S) (deep : Nat := 1000) : Option (S × List Glob) := match deep with
  | 0 => Option.none
  | deep + 1 => match (Γ.tip (tb := tb) s).1 with
    | .run _ σ (.cases _ x alts) => match σ.get x with
      | some u => blocker tb Γ u deep <|> if (Γ.info u).is.isSome then Option.none else some (u, alts.named)
      | Option.none => Option.none
    | .proj _ _ u | .app _ u _ | .enter _ u => blocker tb Γ u deep
    | _ => Option.none

/-- That `c` made `u`, and what comes of it. -/
def learnMade (Γ : Known) (u : S) (c : Glob) : M tb (Learnt tb (Γ.learnIs u c)) := do
  let Δ := Γ.learnIs u c
  let g : Grows tb Δ Δ := .refl
  match hm : (Δ.info u).is with
  | some d => match ← mkEta tb u d with
    | some ⟨v, hv⟩ => refresh u (Δ.learnCur u v) (g.cur' fun P f θ o => hv P f θ (known_is hm P f θ o))
    | Option.none => refresh u Δ g
  | Option.none => refresh u Δ g

/-- `C`, if it holds for each constructor that may have made `u`. -/
def split {C : Prog → (Nat → T) → Prop} (Γ : Known) (g : Grows tb Γ₀ Γ) (u : S) (cs : List Glob)
    (k : {Γ₁ : Known} → (Δ : Known) → Grows tb Γ₁ Δ → M tb (Yes (Always tb Γ₁ C))) : M tb (Yes (Always tb Γ₀ C)) := do
  match anyOf (tb := tb) Γ u with
  | Option.none => throw "nobody asks which constructor made it"
  | some ⟨con⟩ =>
    -- (where only one of its type's constructors is left, that's the last one)
    let cs := match (Γ.info u).among with
      | some ds => match ds.filter fun d => !cs.contains d && !(Γ.info u).isnt.contains d with | [d] => cs ++ [d] | _ => cs
      | Option.none => cs
    say fun _ => s!"split on {u.show 9} by {cs}"
    let rec each : (cs : List Glob) → M tb (Yes (∀ c, c ∈ cs → Always tb (Γ.learnIs u c) C))
      | [] => return ⟨nofun⟩
      | c :: cs => do
        let ⟨p⟩ : Yes (Always tb (Γ.learnIs u c) C) ←
          if h : c ∈ ((Γ.learnIs u c).info u).isnt ∧ ((Γ.learnIs u c).info u).is = some c then
            pure ⟨fun P f θ o => (known_isnt h.1 P f θ o (known_is h.2 P f θ o)).elim⟩
          else match ← learnMade (tb := tb) Γ u c with
            | .no h => pure ⟨h.absurd⟩
            | .more Δ g => k Δ g
        let ⟨q⟩ ← each cs
        return ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ p) (q d)⟩
    let ⟨p⟩ ← each cs
    let ⟨q⟩ : Yes (Always tb (Γ.learnIsnt u cs) C) ← match ← refresh (tb := tb) u (Γ.learnIsnt u cs) .refl with
      | .no h => pure ⟨h.absurd⟩
      | .more Δ g => match hd : ((Γ.learnIsnt u cs).info u).among with
        | some ds =>
          if none_ : ∀ d, d ∈ ds → d ∈ ((Γ.learnIsnt u cs).info u).isnt then
            pure ⟨fun P f θ o => (known_among hd P f θ o).elim fun d k => (known_isnt (none_ d k.1) P f θ o k.2).elim⟩
          else k Δ g
        | Option.none => k Δ g
    return ⟨.back g (split_rule con cs p q)⟩

/-- Whether `a` gives a function with fewer than `r` arguments. -/
partial def takes {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a : S) (r : Nat) : M tb (Yes (Always tb Γ₀ fun P θ => Takes P r (a.close θ))) := do
  if h : r ≤ (Γ.info a).takes then return ⟨.back g (known_takes h)⟩
  match wants tb Γ a with
  | Option.none =>
    match ha : a with
    | .const d f as =>
      match hc : tb.checks[f]? with
      | some n =>
        if h : d.bound = as.bound ∧ as.length = 1 ∧ r ≤ n then
          return ⟨fun P fit θ o => by
            dsimp only
            rw [ha, S.const_close h.1, h.2.1]; exact (fit.checks hc).takes.mono h.2.2⟩
        else throw "another number of arguments"
      | Option.none => ask a; throw "nobody knows whether it's a function"
    | .app d t as =>
      if h : d.bound = max t.bound as.bound then
        ask a
        let ⟨p⟩ ← takes Γ g n t (r + as.length)
        return ⟨fun P f θ o => by
          dsimp only
          rw [ha, S.app_close h]; exact (p P f θ o).app⟩
      else throw "a term that isn't one"
    | _ => match n, blocker tb Γ a with
      | n + 1, some (u, cs) =>
        -- it gives one whichever way it goes on
        split Γ g u cs fun Δ g => do
          match here tb Δ a with
          | Option.none => throw "a value that's lost"
          | some ⟨h⟩ => match ← work Δ g a (h.back g) with
            | .no h => return ⟨h.absurd⟩
            | .is Δ g u e =>
              let ⟨q⟩ ← takes Δ g n u r
              return ⟨fun P f θ o => (q P f θ o).le f.fair (e P f θ o).1⟩
      | _, _ => ask a; throw "nobody knows whether it's a function"
  | some ⟨k, wa⟩ =>
    if l : r ≤ k then return ⟨fun P f θ o => (wa P f θ (g.2 P f θ o)).takes l⟩
    ask a
    if ba : a.bound ≤ Γ.next then
      let ⟨as, len, has⟩ ← mkRoots Γ.next k
      let ⟨t, ht⟩ ← mkApp a as
      let Δ := (Γ.fresh k).learnHas t
      match here tb Δ t with
      | Option.none => throw "a value that's lost"
      | some ⟨h⟩ =>
        let ⟨q⟩ : Yes (Always tb Δ fun P θ => Takes P (r - k) (t.close θ)) ← match ← work Δ .refl t h with
          | .no h => pure ⟨h.absurd⟩
          | .is Ε g' u e => do
            let ⟨q⟩ ← takes Ε g' n u (r - k)
            pure ⟨fun P f θ o => (q P f θ o).le f.fair (e P f θ o).1⟩
        return ⟨.back g (stage_rule ba wa has fun P f θ o => by
          -- without a value, it gives nothing with more arguments, either
          intro n bs u hn r hu
          have hv : Has P (t.close θ) := by
            obtain ⟨_, v, hv, _⟩ := app_gives.mp hu; rw [ht, len]; exact ⟨v, hv⟩
          have := q P f θ (Known.learnHas_ok o hv)
          dsimp only at this
          rw [ht, len] at this
          exact this n bs u hn r hu)⟩
    else throw "a root that isn't there yet"

/-- An old term for a new one: that nothing can be there, a term that has a value and does no more, or none so far. -/
inductive Image (tb : Tables) (Γ : Known) (t : (Nat → T) → T) where
  | no (h : Always tb Γ fun _ _ => False)
  | is (Δ : Known) (g : Grows tb Γ Δ) (u : S) (hu : Here tb Γ u) (p : Always tb Γ fun P θ => Le P (u.close θ) (t θ))
  | not

/-- The same for a term that does more. -/
@[inline] def Image.up {Γ : Known} {t u} (e : Always tb Γ fun P θ => Le P (t θ) (u θ)) : Image tb Γ t → Image tb Γ u
  | .no h => .no h
  | .is Δ g s hs p => .is Δ g s hs fun P f θ o => (p P f θ o).trans (e P f θ o)
  | .not => .not

/-- How far one gets with new code: to its end, or to code that needs something else first. -/
inductive Walked (tb : Tables) (Γ : Known) (t : (Nat → T) → T) where
  | no (h : Always tb Γ fun _ _ => False)
  | ends (Δ : Known) (g : Grows tb Γ Δ) (u : S) (hu : Here tb Γ u) (p : Always tb Γ fun P θ => Le P (u.close θ) (t θ))
  | stops (Δ : Known) (g : Grows tb Γ Δ) (σ : Ss) (c : Code) (p : Always tb Γ fun P θ => Le P (.run (σ.env θ) c) (t θ))

@[inline] def Walked.up {Γ : Known} {t u} (e : Always tb Γ fun P θ => Le P (t θ) (u θ)) : Walked tb Γ t → Walked tb Γ u
  | .no h => .no h
  | .ends Δ g s hs p => .ends Δ g s hs fun P f θ o => (p P f θ o).trans (e P f θ o)
  | .stops Δ g σ c p => .stops Δ g σ c fun P f θ o => (p P f θ o).trans (e P f θ o)

/-- A join point's code, where one jumps there. -/
structure Entered (tb : Tables) (Γ : Known) (t : (Nat → T) → T) where
  σ : Ss
  c : Code
  p : Always tb Γ fun P θ => Le P (.run (σ.env θ) c) (t θ)

/-- What an environment's images say of code: that they have values is looked up. -/
def enter (Γ : Known) (g : Grows tb Γ₀ Γ) (σ : Ss) (j : Var) (as : List Arg) : M tb (Entered tb Γ₀ fun θ => .run (σ.env θ) (.jmp j as)) := do
  let ⟨s, hs⟩ ← lookup σ j
  match hc : s with
  | .clo d τ ps b =>
    if hd : d.bound = τ.bound then
      have es : ∀ θ, σ.env θ j = .clo (τ.env θ) ps b := fun θ => by rw [← hs, hc, S.clo_close hd]
      match has : as with
      | [] =>
        if hp : ps = [] then
          return ⟨τ, b, fun P _ θ _ => by
            show Le P (.run (τ.env θ) b) (.run (σ.env θ) (.jmp j as))
            rw [has]
            refine Le.trans ?_ enter_eqv.2
            rw [es, hp]; exact into_eqv.2⟩
        else throw "a jump with too few arguments"
      | a :: as' =>
        let ⟨ss, len, hss⟩ ← mkArgs σ (a :: as')
        match hereAll tb Γ ss with
        | Option.none => throw "a jump with what has no value"
        | some ⟨there⟩ =>
          if hp : ps ≠ [] ∧ ss.length = ps.length then
            let ⟨υ, hυ⟩ ← mkBind τ ps ss
            return ⟨υ, b, fun P f θ o => by
              show Le P (.run (υ.env θ) b) (.run (σ.env θ) (.jmp j as))
              rw [has]
              refine Le.trans ?_ jmp_eqv.2
              rw [es, hυ, ← hss]
              have := beta (σ := τ.env θ) (b := b) hp.1 hp.2 (there P f θ (g.2 P f θ o))
              rw [len] at this; exact this.2⟩
          else throw "a jump with another number of arguments"
    else throw "a term that isn't one"
  | _ => throw "a jump to what is no join point"

/-- The code of the join point that `w`, a jump, goes to. -/
def jumpInto (Γ : Known) (w : S) : M tb (Entered tb Γ fun θ => w.close θ) := do
  match hw : w with
  | .enter d s => match hs : s with
    | .clo d' τ [] b =>
      if h : d.bound = s.bound ∧ d'.bound = τ.bound then
        return ⟨τ, b, fun P _ θ _ => by
          show Le P (.run (τ.env θ) b) (S.close θ w)
          rw [hw, S.enter_close h.1, hs, S.clo_close h.2]; exact into_eqv.2⟩
      else throw "a term that isn't one"
    | _ => throw "a jump to what is no join point"
  | .app d s ss => match hs : s with
    | .clo d' τ ps b =>
      if h : d.bound = max s.bound ss.bound ∧ d'.bound = τ.bound ∧ ps ≠ [] ∧ ss.length = ps.length then
        match hereAll tb Γ ss with
        | Option.none => throw "a jump with what has no value"
        | some ⟨there⟩ =>
          let ⟨υ, hυ⟩ ← mkBind τ ps ss
          return ⟨υ, b, fun P f θ o => by
            show Le P (.run (υ.env θ) b) (S.close θ w)
            rw [hw, S.app_close h.1, hs, S.clo_close h.2.1, hυ]
            exact (beta h.2.2.1 h.2.2.2 (there P f θ o)).2⟩
      else throw "a jump with another number of arguments"
    | _ => throw "a jump to what is no join point"
  | _ => throw "no jump"

/-- What `p` shows of `a` and `b`, or what was shown of them before. When they come up again, `p` shows it with what's known of these two alone, and
then it's there for every way through the code that knows as much. -/
def once (Γ : Known) (a b : S) (p : (Δ : Known) → M tb (Yes (Does tb Δ a b))) : M tb (Yes (Does tb Γ a b)) := do
  let st ← get
  for e in st.shown[(a, b)]?.getD [] do
    if h : e.a = a ∧ e.b = b then
      if let some ⟨k⟩ := Γ.knows tb e.facts then
        say fun _ => "  shown before"
        return ⟨fun P f θ o => h.1 ▸ h.2 ▸ e.yes P f θ (k P f θ o)⟩
      if (← get).loud then for f in e.facts do if !f.2.within (Γ.info f.1) then dbg_trace s!"  not known: {f.1.show 4}: has {f.2.has} {(Γ.info f.1).has}, is {f.2.is} {(Γ.info f.1).is}, isnt {f.2.isnt} {(Γ.info f.1).isnt}, con {f.2.con} {(Γ.info f.1).con}, takes {f.2.takes} {(Γ.info f.1).takes}, cur {f.2.cur.map (S.show 4)} {(Γ.info f.1).cur.map (S.show 4)}"
  if st.once.contains (a, b) && !st.more.contains (a, b) && (st.shown[(a, b)]?.getD []).length < 8 then
    let N := Γ.narrow tb [a, b]
    say fun _ => s!"  once more, with {N.facts.length} facts"
    match ← attempt (p N.Δ) with
    | some ⟨q⟩ =>
      let e : Shown tb := { a, b, facts := N.facts, yes := fun P f θ h => q P f θ (N.ok P θ h) }
      modify fun st => { st with shown := st.shown.alter (a, b) fun l => some (e :: l.getD []) }
      return ⟨fun P f θ o => q P f θ (N.ok P θ (N.known P θ o))⟩
    | Option.none => modify fun st => { st with more := st.more.insert (a, b) }
  let r ← p Γ
  modify fun st => { st with once := st.once.insert (a, b) }
  return r

mutual

/-- Whether `b` does all that `a` does; both have values, `a` in the old code. -/
partial def le {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a b : S) (ha : Here tb Γ₀ a) (hb : Here tb Γ₀ b) :
    M tb (With tb Γ₀ (Does tb Γ₀ a b)) := do
  if h : a = b then return ⟨Γ, g, fun _ _ _ _ => h ▸ .refl _⟩
  match ← work Γ g a ha with
  | .no h => return ⟨Γ, g, h.absurd⟩
  | .is Δ g a' ea => match ← work Δ g b hb with
    | .no h => return ⟨Δ, g, h.absurd⟩
    | .is Δ g b' eb =>
      let ⟨Δ, g, p⟩ ← leHead Δ g n a' b' (Alw.has ea ha) (Alw.has eb hb)
      return ⟨Δ, g, fun P f θ o => (ea P f θ o).1.trans ((p P f θ o).trans (eb P f θ o).2)⟩

/-- The same for two that have been worked out. -/
partial def leHead {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a b : S) (ha : Here tb Γ₀ a) (hb : Here tb Γ₀ b) :
    M tb (With tb Γ₀ (Does tb Γ₀ a b)) := do
  if h : a = b then return ⟨Γ, g, fun _ _ _ _ => h ▸ .refl _⟩
  if h : a ∈ (Γ.info b).ge then return ⟨Γ, g, .back g (known_ge h)⟩
  if apart tb 6 a b then throw "two terms made by others"
  say fun _ => s!"  {a.show 9} ≤ {b.show 9}?"
  match ← attempt (leParts Γ g n a b ha hb) with
  | some p => return p
  | Option.none =>
    -- a check gives no more than what it's given
    match hea : a with
    | .const d f as => match hc : tb.checks[f]?, h0 : as.nth 0 with
      | some _, some a0 =>
        if h : d.bound = as.bound ∧ as.length = 1 then
          have ea : ∀ θ, a.close θ = .const f 1 (as.args θ) := fun _ => by rw [hea, S.const_close h.1, h.2]
          match ← attempt (le Γ g n a0 b (fun P fit θ o => by
              have := call_has ((Alw.eq ea).has (hea ▸ ha) P fit θ o) 0 Nat.zero_lt_one; rwa [Ss.nth_args h0] at this) hb) with
          | some ⟨Δ, g, p⟩ =>
            return ⟨Δ, g, fun P fit θ o => by
              show Le P (S.close θ a) _
              rw [ea]
              refine (fit.checks hc).le.trans ?_
              rw [Ss.nth_args h0]; exact p P fit θ o⟩
          | Option.none => pure ()
      | _, _ => pure ()
    | .app d (.const d' f bs) as => match hc : tb.checks[f]?, h0 : bs.nth 0 with
      | some _, some a0 =>
        if h : d.bound = max (S.const d' f bs).bound as.bound ∧ d'.bound = bs.bound ∧ bs.length = 1 then
          let ⟨w, hw⟩ ← mkApp a0 as
          have e : Does tb Γ₀ a w := fun P fit θ o => by
            show Le P (a.close θ) (w.close θ)
            rw [hea, S.app_close h.1, S.const_close h.2.1, h.2.2, hw, ← Ss.nth_args h0]
            exact .app fit.fair (fit.checks hc).le fun _ _ => .refl _
          match ← attempt (le (Γ.seen w) (g.seen fun P fit θ o => (e P fit θ o).has (hea ▸ ha P fit θ o)) n w b
              (fun P fit θ o => (e P fit θ o).has (hea ▸ ha P fit θ o)) hb) with
          | some ⟨Δ, g, p⟩ => return ⟨Δ, g, fun P fit θ o => (e P fit θ o).trans (p P fit θ o)⟩
          | Option.none => pure ()
      | _, _ => pure ()
    | _ => pure ()
    match (blocker tb Γ a <|> blocker tb Γ b), wants tb Γ b with
    | Option.none, some ⟨r, wb⟩ =>
      if ← failed Γ a b then throw "two functions that didn't compare"
      match ← attempt (once Γ a b fun Γ => do
          let ⟨ta⟩ ← takes Γ .refl n a r
          match wants tb Γ b with
          | some ⟨r', wb⟩ => if h : r' = r then leFn Γ n a b r ta (h ▸ wb) else throw "another number of arguments"
          | Option.none => throw "no function") with
      | some ⟨p⟩ => return ⟨Γ.learnGe b a, g.trans (.ge p), .back g p⟩
      | Option.none =>
        fails Γ a b
        throw "two functions that don't compare"
    | b?, _ => match b? with
      | some (u, cs) => match n with
        | 0 => throw "too many cases in each other"
        | n + 1 => do
          -- for each constructor
          let ⟨p⟩ ← split ((Γ.seen a).seen b) ((g.seen ha).seen hb) u cs (C := fun P θ => Le P (a.close θ) (b.close θ)) fun Δ g => do
            match here tb Δ a, here tb Δ b with
            | some ⟨ha⟩, some ⟨hb⟩ => return ⟨(← le Δ g n a b (ha.back g) (hb.back g)).yes⟩
            | _, _ => throw "a value that's lost"
          return ⟨Γ, g, p⟩
      | Option.none => throw "two terms that aren't alike"

/-- Two terms with one head. -/
partial def leParts {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a b : S) (ha : Here tb Γ₀ a) (hb : Here tb Γ₀ b) :
    M tb (With tb Γ₀ (Does tb Γ₀ a b)) := do
  match hea : a, heb : b with
  | .const d f as, .const d' f' bs =>
    if h : f = f' ∧ as.length = bs.length ∧ d.bound = as.bound ∧ d'.bound = bs.bound then
      have ea : ∀ θ, a.close θ = .const f as.length (as.args θ) := fun _ => hea ▸ S.const_close h.2.2.1
      have eb : ∀ θ, b.close θ = .const f as.length (bs.args θ) := fun _ => by rw [heb, S.const_close h.2.2.2, h.1, h.2.1]
      have ta : HereAll tb Γ₀ as := fun P fit θ o => call_has ((Alw.eq ea).has ha P fit θ o)
      have ub : HereAll tb Γ₀ bs := fun P fit θ o => h.2.1 ▸ call_has ((Alw.eq eb).has hb P fit θ o)
      match hc : tb.ctor[f]? with
      | some (p, k) =>
        let ⟨Δ, g, q⟩ ← leAll Γ g n p as bs h.2.1 ta ub
        return ⟨Δ, g, fun P fit θ o => by
          show Le P (a.close θ) (b.close θ)
          have len := ctor_full (fit.ctor hc) ((Alw.eq ea).has ha P fit θ o)
          rw [ea, eb]
          exact ctor_le (fit.ctor hc) (h.2.1 ▸ ub P fit θ o) fun i hi => q P fit θ o _ (Nat.le_add_right p i) (by omega)⟩
      | Option.none =>
        let ⟨Δ, g, q⟩ ← leAll Γ g n 0 as bs h.2.1 ta ub
        return ⟨Δ, g, fun P fit θ o => by
          show Le P (a.close θ) (b.close θ)
          rw [ea, eb]
          exact .const fit.fair fun i hi => q P fit θ o i (Nat.zero_le i) hi⟩
    else throw "two calls that aren't alike"
  | .app d s as, .app d' s' bs =>
    if h : as.length = bs.length ∧ d.bound = max s.bound as.bound ∧ d'.bound = max s'.bound bs.bound then
      have ea : ∀ θ, a.close θ = .app (s.close θ) as.length (as.args θ) := fun _ => hea ▸ S.app_close h.2.1
      have eb : ∀ θ, b.close θ = .app (s'.close θ) as.length (bs.args θ) := fun _ => by rw [heb, S.app_close h.2.2, h.1]
      have ta := (Alw.eq ea).has ha
      have ub := (Alw.eq eb).has hb
      let ⟨Δ, g, q⟩ ← le Γ g n s s' (fun P f θ o => (app_has (ta P f θ o)).1) fun P f θ o => (app_has (ub P f θ o)).1
      let ⟨Δ, g, r⟩ ← leAll Δ g n 0 as bs h.1 (fun P f θ o => (app_has (ta P f θ o)).2) fun P f θ o => h.1 ▸ (app_has (ub P f θ o)).2
      return ⟨Δ, g, fun P f θ o => by
        show Le P (a.close θ) (b.close θ)
        rw [ea, eb]
        exact .app f.fair (q P f θ o) fun i hi => r P f θ o i (Nat.zero_le i) hi⟩
    else throw "two applications that aren't alike"
  | .proj d i s, .proj d' j s' =>
    if h : i = j ∧ d.bound = s.bound ∧ d'.bound = s'.bound then
      have ea : ∀ θ, a.close θ = .proj i (s.close θ) := fun _ => hea ▸ S.proj_close h.2.1
      have eb : ∀ θ, b.close θ = .proj i (s'.close θ) := fun _ => by rw [heb, S.proj_close h.2.2, h.1]
      -- (as they are: with its fields written out, `s` would lead back here)
      let ⟨Δ, g, q⟩ ← leHead Γ g n s s' (fun P f θ o => proj_has_of ((Alw.eq ea).has ha P f θ o)) fun P f θ o => proj_has_of ((Alw.eq eb).has hb P f θ o)
      return ⟨Δ, g, fun P f θ o => by
        show Le P (a.close θ) (b.close θ)
        rw [ea, eb]
        exact .proj f.fair (q P f θ o)⟩
    else throw "two fields that aren't alike"
  | .clo d σ ps c, .clo d' τ ps' c' =>
    if h : d.bound = σ.bound ∧ d'.bound = τ.bound then
      have ea : ∀ θ, a.close θ = .clo (σ.env θ) ps c := fun _ => hea ▸ S.clo_close h.1
      have eb : ∀ θ, b.close θ = .clo (τ.env θ) ps' c' := fun _ => heb ▸ S.clo_close h.2
      if h' : ps = ps' ∧ c = c' then
        -- the same code
        let ⟨Δ, g, q⟩ ← leEnv Γ g n (c.vars {}).toList σ τ
        return ⟨Δ, g, fun P f θ o => by
          show Le P (a.close θ) (b.close θ)
          rw [ea, eb, ← h'.1, ← h'.2]
          exact .clo f.fair fun x _ hx => q P f θ o x (Std.HashSet.mem_toList.mpr (Code.vars_sees hx))⟩
      else if h' : ps = [] ∧ ps' = [] then
        -- two join points without parameters
        let ⟨t, ht⟩ ← mkRun σ c
        if ← failed Γ a b then throw "two join points that didn't compare"
        fails Γ a b
        let ⟨q⟩ ← start Γ g n t τ c'
        modify fun st => { st with no := st.no.erase (a, b) }
        return ⟨Γ, g, fun P f θ o => by
          show Le P (a.close θ) (b.close θ)
          rw [ea, eb, h'.1, h'.2]
          have : Le P (t.close θ) (.run (τ.env θ) c') := q P f θ o
          rw [ht] at this
          exact jp_le this⟩
      else throw "two functions that aren't alike"
    else throw "a term that isn't one"
  | .run d σ c, .run d' τ c' =>
    if h : d.bound = σ.bound ∧ d'.bound = τ.bound ∧ c = c' then
      let ⟨Δ, g, q⟩ ← leEnv Γ g n (c.vars {}).toList σ τ
      return ⟨Δ, g, fun P f θ o => by
        show Le P (a.close θ) (b.close θ)
        rw [hea, heb, S.run_close h.1, S.run_close h.2.1, ← h.2.2]
        exact .run f.fair fun x hx => q P f θ o x (Std.HashSet.mem_toList.mpr (Code.vars_sees hx))⟩
    else throw "two pieces of code that aren't alike"
  | _, _ => throw "two terms that aren't alike"

/-- Arguments, one by one, but for the first ones. -/
partial def leAll {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (skip : Nat) (as bs : Ss) (len : as.length = bs.length)
    (ha : HereAll tb Γ₀ as) (hb : HereAll tb Γ₀ bs) :
    M tb (With tb Γ₀ (Always tb Γ₀ fun P θ => ∀ i, skip ≤ i → i < as.length → Le P (as.args θ i) (bs.args θ i))) := do
  match hea : as, heb : bs with
  | .nil, _ => return ⟨Γ, g, fun _ _ _ _ i _ hi => by subst hea; exact absurd hi (Nat.not_lt_zero _)⟩
  | .cons d _ s r, .cons d' _ s' r' =>
    if h : d.bound = max s.bound r.bound ∧ d'.bound = max s'.bound r'.bound then
      have ea : ∀ θ, as.args θ = first (s.close θ) (r.args θ) := fun _ => hea ▸ Ss.args_of h.1
      have eb : ∀ θ, bs.args θ = first (s'.close θ) (r'.args θ) := fun _ => heb ▸ Ss.args_of h.2
      have la : as.length = r.length + 1 := hea ▸ rfl
      have lb : bs.length = r'.length + 1 := heb ▸ rfl
      have ta : HereAll tb Γ₀ r := fun P f θ o i hi => by
        have := ha P f θ o (i + 1) (by omega); rwa [ea] at this
      have ub : HereAll tb Γ₀ r' := fun P f θ o i hi => by
        have := hb P f θ o (i + 1) (by omega); rwa [eb] at this
      match hsk : skip with
      | 0 =>
        let ⟨Δ, g, p⟩ ← le Γ g n s s' (fun P f θ o => by have := ha P f θ o 0 (by omega); rwa [ea] at this)
          fun P f θ o => by have := hb P f θ o 0 (by omega); rwa [eb] at this
        let ⟨Δ, g, q⟩ ← leAll Δ g n 0 r r' (by omega) ta ub
        return ⟨Δ, g, fun P f θ o i _ hi => by
          rw [ea, eb]
          cases i with
          | zero => exact p P f θ o
          | succ i => exact q P f θ o i (Nat.zero_le i) (by omega)⟩
      | sk + 1 =>
        let ⟨Δ, g, q⟩ ← leAll Γ g n sk r r' (by omega) ta ub
        return ⟨Δ, g, fun P f θ o i hs hi => by
          rw [ea, eb]
          cases i with
          | zero => omega
          | succ i => exact q P f θ o i (by omega) (by omega)⟩
    else throw "a list that isn't one"
  | _, .nil => throw "too few arguments"

/-- What these variables stand for, one by one. -/
partial def leEnv {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (xs : List Var) (σ τ : Ss) :
    M tb (With tb Γ₀ (Always tb Γ₀ fun P θ => ∀ x, x ∈ xs → Le P (σ.env θ x) (τ.env θ x))) := do
  match hx : xs with
  | [] => return ⟨Γ, g, fun _ _ _ _ _ h => (List.not_mem_nil (hx ▸ h)).elim⟩
  | x :: xs' =>
    let one : With tb Γ₀ (Always tb Γ₀ fun P θ => Le P (σ.env θ x) (τ.env θ x)) ←
      match hs : σ.get x, ht : τ.get x with
      | some s, some t => do
        match here tb Γ s, here tb Γ t with
        | some ⟨h⟩, some ⟨k⟩ =>
          let ⟨Δ, g, p⟩ ← le Γ g n s t (h.back g) (k.back g)
          pure ⟨Δ, g, fun P f θ o => by dsimp only; rw [Ss.get_env hs, Ss.get_env ht]; exact p P f θ o⟩
        | _, _ => throw "a variable without a value"
      | Option.none, Option.none => pure ⟨Γ, g, fun _ _ _ _ => by dsimp only; rw [get_none hs, get_none ht]; exact .refl _⟩
      | _, _ => throw "a variable that's only there once"
    let ⟨Δ, g, q⟩ ← leEnv one.Δ one.g n xs' σ τ
    return ⟨Δ, g, fun P f θ o y hy => (List.mem_cons.mp (hx ▸ hy)).elim (fun e => by rw [e]; exact one.yes P f θ o) (q P f θ o y)⟩

/-- Two functions, by what they do with any arguments. -/
partial def leFn (Γ : Known) (n : Nat) (a b : S) (r : Nat) (wa : Always tb Γ fun P θ => Takes P r (a.close θ))
    (wb : Always tb Γ fun P θ => Wants P r (b.close θ)) : M tb (Yes (Does tb Γ a b)) := do
  if hb : a.bound ≤ Γ.next ∧ b.bound ≤ Γ.next then
    let ⟨as, len, has⟩ ← mkRoots Γ.next r
    let ⟨t, ht⟩ ← mkApp a as
    let Δ := Γ.fresh r
    match hereAll tb Δ as with
    | Option.none => throw "a parameter without a value"
    | some ⟨there⟩ =>
      let done (e : Code × Ss) (p : Always tb Δ fun P θ => Le P (.run (e.2.env θ) e.1) (.app (b.close θ) r (as.args θ))) : M tb (Yes (Does tb Γ a b)) := do
        let ⟨q⟩ ← start Δ .refl n t e.2 e.1
        return ⟨fn_rule hb.1 hb.2 wa wb has fun P f θ o => by
          have := (q P f θ o).trans (p P f θ o)
          rwa [ht, len] at this⟩
      match hb' : b with
      | .clo d σ ps c =>
        if h : d.bound = σ.bound ∧ ps ≠ [] ∧ r = ps.length then
          let ⟨τ, hτ⟩ ← mkBind σ ps as
          done (c, τ) fun P f θ o => by
            show Le P (.run (τ.env θ) c) (.app (b.close θ) r (as.args θ))
            rw [hb', S.clo_close h.1, hτ]
            exact (beta h.2.1 h.2.2 (len ▸ there P f θ o)).2
        else throw "a term that isn't one"
      | .const d f bs =>
        if h : d.bound = bs.bound ∧ 0 < r then
          let ⟨cs, len', hcs⟩ ← mkMore bs as
          match hereAll tb Δ cs with
          | Option.none => throw "a parameter without a value"
          | some ⟨th⟩ =>
            -- the call itself
            let itself : M tb (Yes (Does tb Γ a b)) := do
              if hf : f < tb.names ∧ tb.ctor[f]? = Option.none then
                let xs := (List.range cs.length).map (· + 1)
                if lx : xs.length = cs.length then
                  let ⟨τ, hτ⟩ ← mkBind .nil xs cs
                  let ⟨ds, ld, hds⟩ ← mkArgs τ (xs.map .var)
                  if hd : ds = cs then
                    done (.let_ 0 (.const f (xs.map .var)) (.ret 0), τ) fun P f' θ o => by
                      show Le P (.run (τ.env θ) (.let_ 0 (.const f (xs.map .var)) (.ret 0))) (.app (b.close θ) r (as.args θ))
                      rw [hb', S.const_close h.1]
                      refine Le.trans ?_ (const_app (f'.fn hf.1 hf.2) h.2).2
                      refine let_ret_le.trans ?_
                      show Le P (.const f (xs.map Arg.var).length (args (τ.env θ) (xs.map .var))) _
                      rw [← hds θ, hd, List.length_map, lx, len', len, hcs]; exact .refl _
                  else throw "other arguments"
                else throw "other arguments"
              else throw "a function that isn't in the tables"
            match hf : tb.body[f]? with
            | Option.none => itself
            | some (ps, c) =>
              if let some p ← attempt itself then return p
              if l : bs.length + as.length = ps.length then
                let ⟨τ, hτ⟩ ← mkBind .nil ps cs
                done (c, τ) fun P f' θ o => by
                  show Le P (.run (τ.env θ) c) (.app (b.close θ) r (as.args θ))
                  rw [hb', S.const_close h.1]
                  refine Le.trans ?_ (const_app (f'.body hf).1 h.2).2
                  have := call_eqv (f'.body hf).1 (f'.body hf).2.1 ((len'.trans l).trans (f'.body hf).2.2.symm) (th P f' θ o)
                  have en : τ.env θ = bind nowhere ps (cs.args θ) := hτ θ
                  rw [bind_eq (as := cut cs.length (cs.args θ)) (bs := cs.args θ) fun i hi => ite_eq_left (by omega), ← en, len', len, hcs] at this
                  exact this.2
              else throw "another number of arguments"
        else throw "a term that isn't one"
      | _ => throw "no function"
  else throw "a root that isn't there yet"

/-- An old term for the new one `t`, whose parts have old terms already. -/
partial def image {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (t : S) : M tb (Image tb Γ₀ fun θ => t.close θ) := do
  tick
  match here tb Γ t with
  | some ⟨h⟩ =>
    have h : Here tb Γ₀ t := h.back g
    match ← work Γ g t h with
    | .no h => return .no h
    | .is Δ g u e => return .is Δ g u (Alw.has e h) fun P f θ o => (e P f θ o).2
  | Option.none =>
    if let .const _ f (.cons _ _ w .nil) := t then if tb.succ = some f then ask w
    match ht : t with
    | .proj d i s =>
      if hd : d.bound = s.bound then
        have e : Alw tb Γ₀ (fun θ => t.close θ) fun θ => .proj i (s.close θ) := .eq fun _ => ht ▸ S.proj_close hd
        match here tb Γ s with
        | Option.none => throw "a field of what has no value"
        | some ⟨h⟩ =>
          have h : Here tb Γ₀ s := h.back g
          match ← work Γ g s h with
          | .no h => return .no h
          | .is Δ g u eu =>
            have e1 : Alw tb Γ₀ (fun θ => t.close θ) fun θ => .proj i (u.close θ) := e.trans fun P f θ o => .proj f.fair (eu P f θ o)
            let ⟨v, hv⟩ ← mkField tb u i
            if v = t then
              ask u
              return .not
            have e2 : Alw tb Γ₀ (fun θ => t.close θ) fun θ => v.close θ := e1.trans fun P f θ o => hv P f θ (Alw.has eu h P f θ o)
            return (← image Δ g n v).up fun P f θ o => (e2 P f θ o).2
      else throw "a term that isn't one"
    | .const d f as =>
      if hd : d.bound = as.bound then
        have e : Alw tb Γ₀ (fun θ => t.close θ) fun θ => .const f as.length (as.args θ) := .eq fun _ => ht ▸ S.const_close hd
        match hereAll tb Γ as with
        | Option.none => throw "a call with what has no value"
        | some ⟨ha⟩ =>
          have ha : HereAll tb Γ₀ as := ha.back g
          match ← total Γ g f as ha with
          | some (.no h) => return .no h
          | some (.to Δ g w ew) => return (← image Δ g n w).up fun P fit θ o => (ew P fit θ o).2.trans (e P fit θ o).2
          | Option.none => match ← findCall Γ g n f as ha (Γ.index.calls[f]?.getD []) with
          | .no h => return .no h
          | .is Δ g u hu p => return .is Δ g u hu fun P fit θ o => (p P fit θ o).trans (e P fit θ o).2
          | .not =>
            if let some f' := tb.copy[f]? then
              if !(← get).inside.contains f then
                let r ← findCopy Γ g n f f' as ha (Γ.index.calls[f']?.getD [])
                match r with
                | .no h => return .no h
                | .is Δ g u hu p => return .is Δ g u hu fun P fit θ o => (p P fit θ o).trans (e P fit θ o).2
                | .not => pure ()
            match hb : tb.body[f]? with
            | Option.none => return .not
            | some (ps, b) =>
              if l : as.length = ps.length then
                -- what its code gives
                let ⟨σ, hσ⟩ ← mkBind .nil ps as
                if tb.loops.contains f then if (← get).inside.contains f then return .not
                match ← within f (walk Γ g n false σ b) with
                | .no h => return .no h
                | .stops .. => return .not
                | .ends Δ g u hu p =>
                  return .is Δ g u hu fun P fit θ o => by
                    refine (p P fit θ o).trans (Le.trans ?_ (e P fit θ o).2)
                    show Le P (.run (σ.env θ) b) (.const f as.length (as.args θ))
                    rw [hσ, ← bind_eq (as := cut as.length (as.args θ)) fun i hi => ite_eq_left (l ▸ hi)]
                    exact (call_eqv (fit.body hb).1 (fit.body hb).2.1 (l.trans (fit.body hb).2.2.symm) (ha P fit θ o)).2
              else if ps.length < as.length then
                -- the first ones, and then the others
                let ⟨fst, snd, len, all, eq⟩ ← mkParted ps.length as
                if pos : 0 < snd.length then
                  let ⟨v, hv⟩ ← mkConst f fst
                  match ← image Γ g n v with
                  | .no h => return .no h
                  | .not => return .not
                  | .is Δ g v' hv' p =>
                    let ⟨w, hw⟩ ← mkApp v' snd
                    return (← image (Δ.seen v') (g.seen hv') n w).up fun P fit θ o => by
                      refine Le.trans ?_ (e P fit θ o).2
                      show Le P (w.close θ) (.const f as.length (as.args θ))
                      rw [hw, all]
                      refine (Le.app fit.fair (p P fit θ o) fun _ _ => .refl _).trans ?_
                      rw [hv, len]
                      refine (const_app (fit.body hb).1 pos).1.trans ?_
                      exact .const fit.fair fun i _ => by rw [eq]; exact .refl _
                else return .not
              else return .not
      else throw "a term that isn't one"
    | .app d s as =>
      if hd : d.bound = max s.bound as.bound then
        have e : Alw tb Γ₀ (fun θ => t.close θ) fun θ => .app (s.close θ) as.length (as.args θ) := .eq fun _ => ht ▸ S.app_close hd
        match here tb Γ s, hereAll tb Γ as with
        | some ⟨h⟩, some ⟨ha⟩ =>
          have h : Here tb Γ₀ s := h.back g
          have ha : HereAll tb Γ₀ as := ha.back g
          match ← work Γ g s h with
          | .no h => return .no h
          | .is Δ g u eu =>
            if zero : as.length = 0 then
              return .is Δ g u (Alw.has eu h) fun P f θ o => (eu P f θ o).2.trans ((app_nothing zero).2.trans (e P f θ o).2)
            have hs : Here tb Γ₀ u := Alw.has eu h
            have e1 : Alw tb Γ₀ (fun θ => t.close θ) fun θ => .app (u.close θ) as.length (as.args θ) := e.trans fun P f θ o => .app f.fair (eu P f θ o)
            match hu : u with
            | .const d' f bs =>
              if h' : d'.bound = bs.bound ∧ 0 < as.length ∧ f < tb.names ∧ tb.ctor[f]? = Option.none then
                let ⟨cs, len, hcs⟩ ← mkMore bs as
                let ⟨w, hw⟩ ← mkConst f cs
                return (← image Δ g n w).up fun P fit θ o => by
                  refine Le.trans ?_ (e1 P fit θ o).2
                  show Le P (w.close θ) (.app (u.close θ) as.length (as.args θ))
                  rw [hw, len, hcs, hu, S.const_close h'.1]
                  exact (const_app (fit.fn h'.2.2.1 h'.2.2.2) h'.2.1).2
              else return .not
            | .app d' v bs =>
              if h' : d'.bound = max v.bound bs.bound ∧ 0 < as.length then
                let ⟨cs, len, hcs⟩ ← mkMore bs as
                let ⟨w, hw⟩ ← mkApp v cs
                return (← image Δ g n w).up fun P f θ o => by
                  refine Le.trans ?_ (e1 P f θ o).2
                  show Le P (w.close θ) (.app (u.close θ) as.length (as.args θ))
                  rw [hw, len, hcs, hu, S.app_close h'.1]
                  exact (app_app h'.2).2
              else return .not
            | .erased =>
              return .is Δ g .erased .erased fun P f θ o => by
                refine Le.trans ?_ (e1 P f θ o).2
                show Le P .erased (.app (u.close θ) as.length (as.args θ))
                rw [hu]; exact (app_erased (ha P f θ o)).2
            | _ =>
              match ← findApp Δ g n u as hs ha Δ.index.apps with
              | .no h => return .no h
              | .is Δ g v hv p => return .is Δ g v hv fun P f θ o => (p P f θ o).trans (e1 P f θ o).2
              | .not => match hu : u with
                | .clo d' σ ps b =>
                  if h' : d'.bound = σ.bound ∧ ps ≠ [] ∧ as.length = ps.length then
                    let ⟨τ, hτ⟩ ← mkBind σ ps as
                    match ← walk Δ g n false τ b with
                    | .no h => return .no h
                    | .stops .. => return .not
                    | .ends Δ g v hv p =>
                      return .is Δ g v hv fun P f θ o => by
                        refine (p P f θ o).trans (Le.trans ?_ (e1 P f θ o).2)
                        show Le P (.run (τ.env θ) b) (.app (u.close θ) as.length (as.args θ))
                        rw [hu, S.clo_close h'.1, hτ]
                        exact (beta h'.2.1 h'.2.2 (ha P f θ o)).2
                  else if h' : d'.bound = σ.bound ∧ as.length < ps.length then
                    -- too few: that's a function
                    let ⟨τ, hτ⟩ ← mkBind σ (ps.take as.length) as
                    let ⟨w, hw⟩ ← mkFn τ (ps.drop as.length) b
                    have e2 : Alw tb Γ₀ (fun θ => .app (u.close θ) as.length (as.args θ)) fun θ => w.close θ := fun P f θ o => by
                      show Eqv P (.app (u.close θ) as.length (as.args θ)) (w.close θ)
                      rw [hu, S.clo_close h'.1]
                      exact (beta_few h'.2 (ha P f θ o)).trans (hτ θ ▸ hw P f.fair θ)
                    have hw : Here tb Γ₀ w := fun P f θ o => by
                      have k : Has P (.app (u.close θ) as.length (as.args θ)) := by
                        rw [hu, S.clo_close h'.1]
                        exact ((beta_few h'.2 (ha P f θ o)).has).mpr ⟨_, clo_self⟩
                      exact (e2 P f θ o).has.mp k
                    return .is Δ g w hw fun P f θ o => (e2 P f θ o).2.trans (e1 P f θ o).2
                  else if ps ≠ [] then
                    -- the first ones, and then the others
                    let ⟨fst, snd, len, all, eq⟩ ← mkParted ps.length as
                    if pos : 0 < snd.length then
                      let ⟨v, hv⟩ ← mkApp u fst
                      match ← image Δ g n v with
                      | .no h => return .no h
                      | .not => return .not
                      | .is Δ g v' hv' p =>
                        let ⟨w, hw⟩ ← mkApp v' snd
                        return (← image (Δ.seen v') (g.seen hv') n w).up fun P f θ o => by
                          refine Le.trans ?_ (e1 P f θ o).2
                          show Le P (w.close θ) (.app (u.close θ) as.length (as.args θ))
                          rw [hw, all]
                          refine (Le.app f.fair (p P f θ o) fun _ _ => .refl _).trans ?_
                          rw [hv, len]
                          refine (app_app pos).1.trans ?_
                          exact .app f.fair (.refl _) fun i _ => by rw [eq]; exact .refl _
                    else return .not
                  else return .not
                | _ => return .not
        | _, _ => throw "an application of what has no value"
      else throw "a term that isn't one"
    | _ => return .not

/-- A call of the old code's that gives no more than this one. -/
partial def findCall {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (f : Glob) (as : Ss) (ha : HereAll tb Γ₀ as) (l : List S) :
    M tb (Image tb Γ₀ fun θ => .const f as.length (as.args θ)) := do
  match l with
  | [] => return .not
  | o :: l => match ho : o, here tb Γ o with
    | .const d f' bs, some ⟨h⟩ =>
      if apart.args tb 6 bs as then findCall Γ g n f as ha l
      else if h' : f' = f ∧ bs.length = as.length ∧ d.bound = bs.bound then
        have h : Here tb Γ₀ o := (ho ▸ h : Here tb Γ o).back g
        have e : Alw tb Γ₀ (fun θ => o.close θ) fun θ => .const f as.length (bs.args θ) := .eq fun _ => by rw [ho, S.const_close h'.2.2, h'.1, h'.2.1]
        match ← attempt (leAll Γ g n 0 bs as h'.2.1 (fun P fit θ o => h'.2.1 ▸ call_has (e.has h P fit θ o)) ha) with
        | Option.none => findCall Γ g n f as ha l
        | some ⟨Δ, g, q⟩ => match ← work Δ g o h with
          | .no h => return .no h
          | .is Δ g u eu =>
            return .is Δ g u (Alw.has eu h) fun P fit θ o =>
              (eu P fit θ o).2.trans ((e P fit θ o).1.trans (.const fit.fair fun i hi => q P fit θ o i (Nat.zero_le i) (h'.2.1 ▸ hi)))
      else findCall Γ g n f as ha l
    | _, _ => findCall Γ g n f as ha l

/-- A call of `f` in the old code that gives no more than this one of `g`, which is said to be a copy of `f`. -/
partial def findCopy {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (c f : Glob) (as : Ss) (ha : HereAll tb Γ₀ as) (l : List S) :
    M tb (Image tb Γ₀ fun θ => .const c as.length (as.args θ)) := do
  match l with
  | [] => return .not
  | o :: l => match ho : o, here tb Γ o with
    | .const d f' bs, some ⟨h⟩ =>
      if h' : f' = f ∧ d.bound = bs.bound then
        have h : Here tb Γ₀ o := (ho ▸ h : Here tb Γ o).back g
        have e : ∀ θ, o.close θ = .const f bs.length (bs.args θ) := fun _ => by rw [ho, S.const_close h'.2, h'.1]
        match ← attempt (copied n f c bs as) with
        | Option.none => findCopy Γ g n c f as ha l
        | some ⟨q⟩ => match ← work Γ g o h with
          | .no h => return .no h
          | .is Δ g u eu =>
            return .is Δ g u (Alw.has eu h) fun P fit θ o => by
              refine (eu P fit θ o).2.trans ?_
              rw [e]; exact q P fit θ (ha P fit θ o)
      else findCopy Γ g n c f as ha l
    | _, _ => findCopy Γ g n c f as ha l

/-- Whether `g` does with the arguments `bs` what `f` does with `as`: shown for all arguments that the copy may have. -/
partial def copied (n : Nat) (f g : Glob) (as bs : Ss) : M tb (Yes (∀ P, tb.Fit P → ∀ θ, (∀ i, i < bs.length → Has P (bs.args θ i)) →
    Le P (.const f as.length (as.args θ)) (.const g bs.length (bs.args θ)))) := do
  match hf : tb.body[f]?, hg : tb.body[g]? with
  | some (ps, b), some (qs, c) =>
    if as.small 2000 = 0 then throw "arguments that are too large"
    let p₀ := Plan.of f g ps as bs
    let ⟨σ, hσ⟩ ← mkBind p₀.σ ps p₀.E
    let p : Plan := { p₀ with σ }
    say fun _ => s!"  copy c{g} of c{f}, its arguments: {p.E.showArgs 5}; the same each time: {p.keep}"
    if h : p.f = f ∧ p.g = g ∧ p.m = bs.length ∧ ps.length = p.E.length ∧ qs.length = p.m ∧ p.E.inst bs.at_ = some as then
      let ⟨b', sw⟩ := p.swap b
      let ⟨Γ, ok⟩ := learnAll ((Known.empty 0).fresh p.m) p.E
      let ⟨a, ha⟩ ← mkRun σ b'
      let ⟨rs, len, has⟩ ← mkRoots 0 p.m
      let ⟨τ, hτ⟩ ← mkBind .nil qs rs
      let ⟨q⟩ ← within g (start (Γ₀ := Γ) Γ .refl n a τ c)
      return ⟨fun P fit θ there => by
        obtain ⟨hpf, hpg, hm, hn, hq, hE⟩ := h
        have right : p.copied.Right P P (· = p.copied) := {
          ctor := by show P.ctor p.f = _; rw [hpf]; exact (fit.body hf).1
          arity := by show P.arity p.f = p.E.length; rw [hpf, ← hn]; exact (fit.body hf).2.2
          code := by
            refine ⟨ps, b, b', p.Inv P, (· ∈ p.keep), fun θ => σ.env θ, by show P.body p.f = _; rw [hpf]; exact (fit.body hf).2.1, hn, p.stable, sw P, ?_⟩
            intro θ there hasE
            refine ⟨⟨θ, there, fun _ _ => rfl⟩, fun x hx _ => by dsimp only; rw [hσ]; exact bind_in hx, ?_⟩
            have o : Γ.Ok P θ := ok P θ (Known.there_ok (Known.more_ok (θ := θ) Known.empty_ok fun _ _ => rfl) fun i hi => by
              show Has P (θ (0 + i)); rw [Nat.zero_add]; exact there i hi) hasE
            have := q P fit θ o
            dsimp only at this
            rw [ha, hτ] at this
            refine this.trans ?_
            have e : bind (Ss.env θ .nil) qs (rs.args θ) = bind nowhere qs (cut p.m θ) := bind_eq fun i hi => by
              have hi : i < p.m := hq ▸ hi
              rw [has θ i hi, Nat.zero_add]; exact (ite_eq_left hi).symm
            rw [e]
            show Le P _ (.const p.g p.m θ)
            rw [hpg]
            exact (call_eqv (fit.body hg).1 (fit.body hg).2.1 (hq.symm.trans (fit.body hg).2.2.symm) there).2 }
        have := copy_le fit.fair (K := (· = p.copied)) (fun d hd => hd ▸ right) rfl (θ := bs.args θ) fun j hj => there j (hm ▸ hj)
        have ⟨l, e, _⟩ := Ss.inst_close (θ := θ) (η := bs.args θ) (fun _ _ => Ss.at_args) hE
        change Le P (.const p.f p.E.length (p.E.args (bs.args θ))) (.const p.g p.m (bs.args θ)) at this
        rwa [hpf, hpg, hm, l, e] at this⟩
    else throw "no copy of that"
  | _, _ => throw "a copy without code"

/-- An application of the old code's that gives no more than this one. -/
partial def findApp {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (s : S) (as : Ss) (hs : Here tb Γ₀ s) (ha : HereAll tb Γ₀ as)
    (l : List S) : M tb (Image tb Γ₀ fun θ => .app (s.close θ) as.length (as.args θ)) := do
  match l with
  | [] => return .not
  | o :: l => match ho : o, here tb Γ o with
    | .app d s' bs, some ⟨h⟩ =>
      if h' : bs.length = as.length ∧ d.bound = max s'.bound bs.bound then
        have h : Here tb Γ₀ o := (ho ▸ h : Here tb Γ o).back g
        have e : Alw tb Γ₀ (fun θ => o.close θ) fun θ => .app (s'.close θ) as.length (bs.args θ) := .eq fun _ => by rw [ho, S.app_close h'.2, h'.1]
        match ← attempt (do
          let p ← le Γ g n s' s (fun P f θ o => (app_has (e.has h P f θ o)).1) hs
          let q ← leAll p.Δ p.g n 0 bs as h'.1 (fun P f θ o => h'.1 ▸ (app_has (e.has h P f θ o)).2) ha
          return (⟨q.Δ, q.g, fun P f θ o => ⟨p.yes P f θ o, q.yes P f θ o⟩⟩ : With tb Γ₀ (Always tb Γ₀ fun P θ => Le P (s'.close θ) (s.close θ) ∧
            ∀ i, 0 ≤ i → i < bs.length → Le P (bs.args θ i) (as.args θ i)))) with
        | Option.none => findApp Γ g n s as hs ha l
        | some ⟨Δ, g, q⟩ => match ← work Δ g o h with
          | .no h => return .no h
          | .is Δ g u eu =>
            return .is Δ g u (Alw.has eu h) fun P f θ o =>
              (eu P f θ o).2.trans ((e P f θ o).1.trans (.app f.fair (q P f θ o).1 fun i hi => (q P f θ o).2 i (Nat.zero_le i) (h'.1 ▸ hi)))
      else findApp Γ g n s as hs ha l
    | _, _ => findApp Γ g n s as hs ha l

/-- An old function for the new one `t` at the variable `x`, or that one itself. -/
partial def function {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (t : S) (ht : Here tb Γ₀ t) (l : List S) :
    M tb (Image tb Γ₀ fun θ => t.close θ) := do
  match l with
  | [] => return .is Γ g t ht fun _ _ _ _ => .refl _
  | o :: l =>
    if o = t then return .is Γ g t ht fun _ _ _ _ => .refl _
    match here tb Γ o with
    | Option.none => function Γ g n t ht l
    | some ⟨h⟩ =>
      match ← attempt (le Γ g n o t (h.back g) ht) with
      | Option.none => function Γ g n t ht l
      | some ⟨Δ, g', p⟩ => return .is Δ g' o (h.back g) p

/-- New code, as far as each `let` in it has an old term. At a jump it stops, too, if it's told to. -/
partial def walk {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (jumps : Bool) (σ : Ss) (c : Code) :
    M tb (Walked tb Γ₀ fun θ => .run (σ.env θ) c) := do
  let same : Walked tb Γ₀ fun θ => .run (σ.env θ) c := .stops Γ g σ c fun _ _ _ _ => .refl _
  have c_is {d : Code} (hc : c = d) : Always tb Γ₀ fun P θ => Le P (.run (σ.env θ) d) (.run (σ.env θ) c) := fun _ _ _ _ => by dsimp only; rw [hc]; exact .refl _
  match hc : c with
  | .let_ x v k =>
    let ⟨t, ht⟩ ← mkVal σ v
    match ← image Γ g n t with
    | .no h => return .no h
    | .not =>
      if let .const _ c .nil := t then modify fun st => { st with wanted := st.wanted.insert c }
      if (← get).insts.contains x then modify fun st => { st with asked := st.asked.insert x }
      return same
    | .is Δ g u hu p =>
      let ⟨τ, hτ⟩ ← mkSet σ x u
      return (← walk (Δ.seen u) (g.seen hu) n jumps τ k).up fun P f θ o => by
        refine Le.trans ?_ (c_is hc P f θ o)
        have hv : Has P (val (σ.env θ) v) := by rw [← ht]; exact (p P f θ o).has (hu P f θ o)
        refine Le.trans ?_ (let_eqv f.fair hv).2
        show Le P (.run (τ.env θ) k) _
        rw [hτ, ← ht]; exact .set f.fair (p P f θ o)
  | .func jp x ps b k =>
    let ⟨t, ht⟩ ← mkFn σ ps b
    match here tb Γ t with
    | Option.none => throw "a function that is no value"
    | some ⟨h⟩ =>
      -- (one that is nowhere applied is looked at where it's needed)
      let old := (← get).copies.getD x x
      match ← if jp || (← get).called.contains x then function Γ g n t (h.back g) ((Γ.index.funs[old]?.getD []).take 4) else pure (.is Γ g t (h.back g) fun _ _ _ _ => .refl _) with
      | .no h => return .no h
      | .not => return same
      | .is Δ g u hu p =>
        let ⟨τ, hτ⟩ ← mkSet σ x u
        return (← walk (Δ.seen u) (g.seen hu) n jumps τ k).up fun P f θ o => by
          refine Le.trans ?_ (c_is hc P f θ o)
          refine Le.trans ?_ func_eqv.2
          show Le P (.run (τ.env θ) k) _
          rw [hτ]; exact .set f.fair ((p P f θ o).trans (ht P f.fair θ).2)
  | .jmp j as =>
    if jumps then return same
    let e ← enter Γ g σ j as
    return (← walk Γ g n jumps e.σ e.c).up fun P f θ o => (e.p P f θ o).trans (c_is hc P f θ o)
  | .cases ty x alts =>
    let ⟨s, hs⟩ ← lookup σ x
    match here tb Γ s with
    | Option.none => throw "a `cases` on what has no value"
    | some ⟨h⟩ => match ← work Γ g s (h.back g) with
      | .no h => return .no h
      | .is Δ g u eu =>
        have back : Always tb Γ₀ fun P θ => ∀ c, Is P (u.close θ) c → Is P (σ.env θ x) c := fun P f θ o c k => hs θ ▸ (eu P f θ o).2.is k
        let other (Δ : Known) (g : Grows tb Γ₀ Δ) (by_ : Always tb Γ₀ fun P θ => ∃ c, Is P (u.close θ) c)
            (no : Always tb Γ₀ fun P θ => ∀ c, c ∈ alts.named → ¬ Is P (u.close θ) c) : M tb (Walked tb Γ₀ fun θ => .run (σ.env θ) c) := do
          have e : Always tb Γ₀ fun P θ => Le P (others (σ.env θ) alts) (.run (σ.env θ) c) := fun P f θ o =>
            (cases_other ((by_ P f θ o).imp (back P f θ o)) fun c hc k => no P f θ o c hc ((eu P f θ o).1.is (hs θ ▸ k))).2.trans (c_is hc P f θ o)
          match ho : alts.other with
          | some b =>
            return (← walk Δ g n jumps σ b).up fun P f θ o => by
              refine Le.trans ?_ (e P f θ o)
              rw [others_some ho]; exact .refl _
          | Option.none => return .stops Δ g σ .unreach fun _ _ _ _ => .none fun _ => no_unreach
        match maker tb Δ u with
        | some ⟨m, hm⟩ =>
          have is_ : Made tb Γ₀ u m := .back g hm
          match ha : alts.at_ m with
          | some (ys, b) =>
            let ⟨τ, hτ⟩ ← mkFieldsOf tb u σ 0 ys
            return (← walk Δ g n jumps τ b).up fun P f θ o => by
              refine Le.trans ?_ (c_is hc P f θ o)
              refine Le.trans ?_ (cases_eqv (back P f θ o m (is_ P f θ o))).2
              rw [pick_at ha]
              refine .run f.fair fun y _ => (hτ P f θ (is_ P f θ o).has y).2.trans ?_
              refine bind_rel (R := Le P) (fun i _ => ?_) fun _ => .refl _
              rw [Nat.zero_add, ← hs]; exact .proj f.fair (eu P f θ o).2
          | Option.none => other Δ g (fun P f θ o => ⟨m, is_ P f θ o⟩) fun P f θ o d hd k => named_at ha ((is_ P f θ o).one k ▸ hd)
        | Option.none =>
          let stop : M tb (Walked tb Γ₀ fun θ => .run (σ.env θ) c) := do
            let ⟨τ, hτ⟩ ← mkAt x u σ
            return .stops Δ g τ c fun P f θ o => by
              refine .run f.fair fun y _ => ?_
              rw [hτ]
              by_cases ey : y = x
              · rw [ey, show set (σ.env θ) x (u.close θ) x = u.close θ from ite_eq_left rfl, ← hs]; exact (eu P f θ o).2
              · rw [show set (σ.env θ) x (u.close θ) y = σ.env θ y from ite_eq_right ey]; exact .refl _
          match anyOf (tb := tb) Δ u, noneOf (tb := tb) Δ u alts.named with
          | some ⟨by_⟩, some ⟨no⟩ => other Δ g (by_.back g) fun P f θ o c hc => no c hc P f θ (g.2 P f θ o)
          | _, _ => stop
  | .ret x =>
    let ⟨s, hs⟩ ← lookup σ x
    match here tb Γ s with
    | Option.none => throw "a result that has no value"
    | some ⟨h⟩ =>
      return .ends Γ g s (h.back g) fun P f θ o => by
        refine Le.trans ?_ (c_is hc P f θ o)
        show Le P (s.close θ) _
        rw [hs]; exact ret_eqv.2
  | _ => return .stops Γ g σ .unreach fun _ _ _ _ => .none fun _ => no_unreach

/-- Whether the old code came by the same jump. -/
partial def jumped {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a : S) (σ : Ss) (j : Var) (as : List Arg) :
    M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (σ.env θ) (.jmp j as)))) := do
  let ⟨s, hs⟩ ← lookup σ j
  let ⟨ss, len, hss⟩ ← mkArgs σ as
  match hereAll tb Γ ss, here tb Γ a with
  | Option.none, _ => throw "a jump with what has no value"
  | _, Option.none => throw "a value that's lost"
  | some ⟨ha⟩, some ⟨hh⟩ =>
    -- (what comes to the same as `a` is the same)
    let ⟨u, eu⟩ := Γ.tip (tb := tb) a
    let rec go : (l : List S) → M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (σ.env θ) (.jmp j as))))
      | [] => throw "no such jump"
      | J :: l => do
        let ⟨v, ev⟩ := Γ.tip (tb := tb) J
        if hv : u = v then
          have eJ : Same' tb Γ a J := fun P f θ o => (eu P f θ o).trans (hv ▸ (ev P f θ o).symm)
          let one : M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (σ.env θ) (.jmp j as)))) := do
            match hJ : J, has : as with
            | .enter d s', [] =>
              if e : d.bound = s'.bound ∧ s' = s then
                return ⟨fun P f θ o => by
                  refine (eJ P f θ (g.2 P f θ o)).1.trans ?_
                  rw [hJ, S.enter_close e.1, e.2, hs, has]; exact enter_eqv.2⟩
              else throw "another join point"
            | .app d s' bs, a' :: as' =>
              if e : d.bound = max s'.bound bs.bound ∧ s' = s ∧ bs.length = ss.length then
                have hj : Here tb Γ J := Alw.has eJ hh
                have eb : Alw tb Γ₀ (fun θ => J.close θ) fun θ => .app (s.close θ) ss.length (bs.args θ) := .eq fun _ => by
                  rw [hJ, S.app_close e.1, e.2.1, e.2.2]
                let ⟨_, _, q⟩ ← leAll Γ g n 0 bs ss e.2.2 (fun P f θ o => e.2.2 ▸ (app_has (eb.has (hj.back g) P f θ o)).2) (ha.back g)
                return ⟨fun P f θ o => by
                  refine (eJ P f θ (g.2 P f θ o)).1.trans ((eb P f θ o).1.trans ?_)
                  show Le P (.app (s.close θ) ss.length (bs.args θ)) (.run (σ.env θ) (.jmp j as))
                  rw [has]
                  refine Le.trans ?_ jmp_eqv.2
                  have l : ss.length = as'.length + 1 := len.trans (by rw [has]; rfl)
                  rw [hs, ← has, ← hss, ← l]
                  exact .app f.fair (.refl _) fun i hi => q P f θ o i (Nat.zero_le i) (e.2.2 ▸ hi)⟩
              else throw "another join point"
            | _, _ => throw "no jump"
          match ← attempt one with
          | some p => return p
          | Option.none => go l
        else go l
    go (Γ.index.jumps[s]?.getD [])

/-- What new code gives does all that `a` does, which has a value and was followed. -/
partial def prove {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a : S) (σ : Ss) (c : Code) :
    M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (σ.env θ) c))) := do
  tick
  say fun _ => s!"prove {a.show 3}, now {(((Γ.info a).cur.getD a)).show 3} ≤ {c.word}"
  match ← walk Γ g n true σ c with
  | .no h => return ⟨h.absurd⟩
  | .ends Δ g u hu p => match here tb Δ a with
    | Option.none => throw "a value that's lost"
    | some ⟨h⟩ =>
      let ⟨_, _, q⟩ ← le Δ g n a u (h.back g) hu
      return ⟨fun P f θ o => (q P f θ o).trans (p P f θ o)⟩
  | .stops Δ g τ d p =>
    let apart (u : S) (cs : List Glob) : M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (τ.env θ) d))) := match n with
      | 0 => throw "too many cases in each other"
      | n + 1 => split Δ g u cs fun E g => prove E g n a τ d
    say fun _ => s!"  stops at {d.word}"
    -- for each constructor that the old code asks for
    let old : M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (τ.env θ) d))) := match blocker tb Δ a <|> Δ.index.all.reverse.findSome? (blocker tb Δ) with
      | some (u, cs) => apart u cs
      | Option.none => throw "new code that needs what the old code doesn't have"
    let ⟨q⟩ : Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (τ.env θ) d)) ← match hd : d with
      | .jmp j as => do
        match ← attempt (jumped Δ g n a τ j as) with
        | some ⟨q⟩ => pure ⟨hd ▸ q⟩
        | Option.none =>
          -- what the old code has left to do, and the join point's code with these arguments
          let ⟨s, hs⟩ ← lookup τ j
          let ⟨ss, len, hss⟩ ← mkArgs τ as
          let w : { w : S // ∀ P θ, Le P (w.close θ) (.run (τ.env θ) (.jmp j as)) } ← match has : as with
            | [] => do
              let ⟨w, hw⟩ ← mkEnter s
              pure ⟨w, fun P θ => by rw [hw, hs, has]; exact enter_eqv.2⟩
            | a' :: as' => do
              let ⟨w, hw⟩ ← mkApp s ss
              pure ⟨w, fun P θ => by
                have l : ss.length = as'.length + 1 := len.trans (by rw [has]; rfl)
                rw [hw, hs, hss, l, has]; exact jmp_eqv.2⟩
          let ⟨u, eu⟩ := Δ.tip (tb := tb) a
          let ⟨q⟩ ← once Δ u w.1 fun E => do
            let e ← jumpInto E w.1
            let ⟨q⟩ ← start E .refl n u e.σ e.c
            return ⟨fun P f θ o => (q P f θ o).trans (e.p P f θ o)⟩
          pure ⟨hd ▸ fun P f θ o => (eu P f θ (g.2 P f θ o)).1.trans ((q P f θ (g.2 P f θ o)).trans (w.2 P θ))⟩
      | .cases _ x alts => do
        let ⟨s, _⟩ ← lookup τ x
        match anyOf (tb := tb) Δ s with
        | some _ => apart s alts.named
        | Option.none => ask s; old
      | _ => old
    return ⟨fun P f θ o => (q P f θ o).trans (p P f θ o)⟩

/-- New code, and an old term that nobody has followed yet. -/
partial def start {Γ₀ : Known} (Γ : Known) (g : Grows tb Γ₀ Γ) (n : Nat) (a : S) (σ : Ss) (c : Code) :
    M tb (Yes (Always tb Γ₀ fun P θ => Le P (a.close θ) (.run (σ.env θ) c))) := do
  -- if it has no value, there's nothing to be shown
  let Δ := (Γ.learnHas a).note a
  let g' : Grows tb (Γ.learnHas a) Δ := .note
  match here tb Δ a with
  | Option.none => throw "a value that's lost"
  | some ⟨h⟩ =>
    let ⟨p⟩ : Yes (Always tb (Γ.learnHas a) fun P θ => Le P (a.close θ) (.run (σ.env θ) c)) ←
      match ← work Δ g' a (h.back g') with
      | .no h => pure ⟨h.absurd⟩
      | .is Δ g _ _ => prove Δ g n a σ c
    return ⟨.back g (assume_rule p)⟩
end

/-! ### One function -/

/-- What's to be shown of one function: whatever its old code gives, its new code gives. -/
abbrev Right (tb : Tables) (ps : List Var) (b : Code) (ps' : List Var) (b' : Code) : Prop := ∀ P, tb.Fit P → ∀ as : Nat → T, (∀ i, i < ps.length → Has P (as i)) →
  Le P (.run (bind nowhere ps as) b) (.run (bind nowhere ps' as) b')

/-- Whether the new code `b'` does all that `b` does. -/
def compare (tb : Tables) (ps : List Var) (b : Code) (ps' : List Var) (b' : Code) : M tb (Yes (Right tb ps b ps' b')) := do
  if h : ps = ps' ∧ b = b' then return ⟨fun _ _ _ _ => by rw [h.1, h.2]; exact .refl _⟩
  let Γ := Known.empty 0
  let r := ps.length
  let ⟨as, len, has⟩ ← mkRoots 0 r
  let ⟨σ, hσ⟩ ← mkBind .nil ps as
  let ⟨τ, hτ⟩ ← mkBind .nil ps' as
  let ⟨a, ha⟩ ← mkRun σ b
  if h : ps'.length = r then
    let ⟨p⟩ ← start (tb := tb) (Γ₀ := Γ.fresh r) (Γ.fresh r) .refl 100 a τ b'
    return ⟨fun P f θ there => by
      have o : (Γ.fresh r).Ok P θ := Known.there_ok (Known.more_ok (θ := θ) Known.empty_ok fun _ _ => rfl) fun i hi => by
        show Has P (θ (0 + i)); rw [Nat.zero_add]; exact there i hi
      have := p P f θ o
      dsimp only at this
      have e : ∀ {xs : List Var}, xs.length = r → bind nowhere xs (as.args θ) = bind nowhere xs θ := fun l => bind_eq fun i hi => by
        rw [has θ i (l ▸ hi), Nat.zero_add]
      rw [ha, hσ, hτ] at this
      have e1 : bind (Ss.env θ .nil) ps (as.args θ) = bind nowhere ps θ := e rfl
      have e2 : bind (Ss.env θ .nil) ps' (as.args θ) = bind nowhere ps' θ := e h
      rwa [e1, e2] at this⟩
  else throw "another number of parameters"

/-- **A pass is right if each function's code is:** `O` is the program before it, with a look here and there whether something is as its type says
(`Code.typed`), `N` the one after it, with the functions that the pass has made: in `O` nothing comes of their names (`none`). If `compare` has said yes of each function, by tables that are right for `N`, then whatever is seen of a term
in the old program is seen of it in the new one. -/
theorem pass_right {O N : Prog} (same : Same O N) (fair : Fair N)
    (none : ∀ f, O.body f = Option.none → N.body f = Option.none ∨ ∀ as, O.ext f as = .next .none)
    (each : ∀ f ps b, O.ctor f = Option.none → O.body f = some (ps, b) →
      ∃ tb qs c, Tables.Fit tb N ∧ N.body f = some (qs, c) ∧ N.arity f = ps.length ∧ Nonempty (Yes (Right tb ps b qs c)))
    {t d} : Shows O t d → Shows N t d :=
  refines {
    same, fair, none
    body := fun f ps b hc hb => by
      obtain ⟨tb, qs, c, fit, hn, ar, ⟨⟨right⟩⟩⟩ := each f ps b hc hb
      exact ⟨qs, c, hn, fun as there => right N fit _ fun i hi => by
        have hi : i < N.arity f := ar ▸ hi
        rw [show cut (N.arity f) as i = as i from ite_eq_left hi]; exact there i hi⟩ }

#print axioms pass_right

end Lcnf
