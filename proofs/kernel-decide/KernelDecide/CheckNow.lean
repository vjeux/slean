import KernelDecide.CheckCalls
/-! # The maker, once more: `now`, and what's put into the function (`Machine::{now, unfold}`)

| here | in the code | as read |
|---|---|---|
| `now_` | `engines/slean-kernel/src/rules/make.rs` `Machine::now` | `bc5a78c2` |
| `unfoldDef` | `engines/slean-kernel/src/rules/make.rs` `Machine::unfold_definition` | `3a3a1847` |
| `unfoldRule` | `engines/slean-kernel/src/rules/make.rs` `Machine::unfold_rule` | `429ebb95` |
| `Now.part` | `engines/slean-kernel/src/rules/make.rs` `Machine::part` | `a02d9d56` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- One more part of a term is looked at, if there may be one (`part`). -/
def Now.part (c : Now) : Option Now := if c.parts = 0 then none else some { c with parts := c.parts - 1 }

/-- Whether something is an application as it stands there. -/
def isAnApp (B : Book O) : Eye → Bool
  | .term e _ => match B.t.view e with
    | .app .. => true
    | _ => false
  | .slot _ => false

/-- The place after some steps, and that they lead there. -/
structure Stepped (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) where
  at_ : Eye
  ctx' : List Frame
  d : Now
  here : d.pc = c.pc ∧ d.n = c.n ∧ d.left = c.left
  ok : Walk F.B.E F.named (a.up F.B.t) ctx (c.S.up F.B.t) (at_.up F.B.t) ctx' (d.S.up F.B.t)

/-- One step, if one may be made and there's one. -/
def step1 (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) : Stepped F a ctx c × Bool := match h : c.part with
  | none => (⟨a, ctx, c, ⟨rfl, rfl, rfl⟩, .none⟩, false)
  | some d =>
    let r := step_ F a ctx c.S
    have here : d.pc = c.pc ∧ d.n = c.n ∧ d.left = c.left := by
      unfold Now.part at h; split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl⟩
    (⟨r.2.2.1, r.2.2.2, { d with S := r.1 }, here, step_ok F a ctx c.S⟩, r.2.1)

/-- Steps until there's none, or until an application needs a proof in sight (`now`, its loop). -/
def steps_ (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) : Nat → (isNew : Bool) → Stepped F a ctx c → Stepped F a ctx c
  | 0, _, s => s
  | n + 1, isNew, s =>
    let app := isAnApp F.B s.at_
    if isNew && app && F.B.needsAProof F.named s.d.S s.at_ then s
    else match step1 F s.at_ s.ctx' s.d with
    | (t, true) => steps_ F a ctx c n (!app) ⟨t.at_, t.ctx', t.d, ⟨t.here.1.trans s.here.1, t.here.2.1.trans s.here.2.1, t.here.2.2.trans s.here.2.2⟩, s.ok.trans t.ok⟩
    | (t, false) => ⟨t.at_, t.ctx', t.d, ⟨t.here.1.trans s.here.1, t.here.2.1.trans s.here.2.1, t.here.2.2.trans s.here.2.2⟩, s.ok.trans t.ok⟩

/-- `now`: a variable with what `e` is, computed as far as one instruction after the other does it. -/
def now_ (M : Makers F) (e : Nat) (env : List Nat) (c : Now) : Res F (.value (.term (F.B.t.tm e) env) []) c :=
  if c.left then .ok (leaves F _ c)
  else if F.B.t.isClosed e then closed_ F e env c
  else do
    let s := steps_ F (.term e env) [] c (c.parts + 2) true ⟨.term e env, [], c, ⟨rfl, rfl, rfl⟩, .none⟩
    let l ← value_ M s.at_ s.ctx' s.d
    let o ← l.commit
    .ok ⟨o.x, o.d, fun h => o.mono (s.here.2.2 ▸ h), fun st => by
      have m := o.ok st
      have : s.d.place F.B.t = { pc := c.pc, n := c.n, S := s.d.S.up F.B.t } := by simp only [Now.place, s.here.1, s.here.2.1]
      simp only [Fun_.Mk, this] at m
      exact Mk.walk s.ok m⟩

/-- All of them, by one another: `n` calls deep. -/
def makers (F : Fun_ O) : Nat → Makers F
  | 0 => ⟨fun _ _ => .error "too deep", fun _ _ _ => .error "too deep"⟩
  | n + 1 => ⟨fun s c => var_ (makers F n) s c, fun e env c => now_ (makers F n) e env c⟩

/-! ## What's put into the function (`Machine::unfold`) -/

/-- A definition's value with its arguments, `least` or more (`unfold_definition`). -/
def unfoldDef (B : Book O) (n ls least : Nat) (ctx : List Frame) : Option Nat := match B.info n, B.value n ls with
  | some { kind := .defn .., .. }, some v =>
    let k := (B.t.underFuns (v + 1) v).1
    if least ≤ k ∧ k ≤ (argsOf ctx).1.length ∧ B.t.isClosed v then some v else none
  | _, _ => none

omit [DecidableEq O] in
theorem unfoldDef_ok {B : Book O} {n ls least v : Nat} {ctx : List Frame} (h : unfoldDef B n ls least ctx = some v) : B.E.value n ls = some (B.t.tm v) ∧ (B.t.tm v).Closed := by
  unfold unfoldDef at h
  split at h
  · rename_i hv
    dsimp only at h
    split at h
    · rename_i hc; cases h; exact ⟨B.value_ok hv, B.t.closed B.good hc.2.2⟩
    · cases h
  · cases h

/-- The first rule for the constructor `d`: its place, its number of fields, its side at the levels. -/
def ruleOf (B : Book O) (r : Recursor) (c ls d : Nat) : Option (Nat × Nat × Nat) := match r.rules.findIdx? (·.1 = d) with
  | some j => match r.rules[j]?, B.side c j ls with
    | some (d', nf), some side => if d' = d ∧ B.t.isClosed side then some (j, nf, side) else none
    | _, _ => none
  | none => none

omit [DecidableEq O] in
theorem ruleOf_ok {B : Book O} {r : Recursor} {c ls d j nf side : Nat} (h : ruleOf B r c ls d = some (j, nf, side)) : IsRule B.E r c ls d nf (B.t.tm side) := by
  unfold ruleOf at h
  split at h
  · rename_i j' hj
    split at h
    · rename_i d' nf' side' h1 h2
      split at h
      · rename_i hc; cases h; exact ⟨B.t.closed B.good hc.2, _, hj, by rw [h1, hc.1], B.side_ok h2⟩
      · cases h
    · cases h
  · cases h

/-- A recursor on a constructor that stands there (`unfold_rule`). What it finds out of the major premise's slot stays known either way. -/
def unfoldRule (F : Fun_ O) (n ls : Nat) (r : Recursor) (ctx : List Frame) (S : Knows_) : Knows_ × Option (Nat × List Frame) := match (argsOf ctx).1[r.major]? with
  | none => (S, none)
  | some major => match asCon F.B F.B.skip F.named S major with
    | none => (S, none)
    | some (d, its, S') => match ruleOf F.B r n ls d with
      | some (_, nf, side) => if its.length = nf ∧ (F.B.info r.of).isSome = true then (S', some (side, ((argsOf ctx).1.take r.first ++ its).map Frame.arg ++ ctx.drop (r.major + 1))) else (S', none)
      | none => (S', none)

omit [DecidableEq O] in
theorem unfoldRule_ok {F : Fun_ O} {e n ls : Nat} {env : List Nat} {r : Recursor} {ctx : List Frame} {S : Knows_} (hv : F.B.t.view e = .const n ls) (hr : F.B.E.recursor n = some r)
    (nk : r.k = false) : match unfoldRule F n ls r ctx S with
      | (S', none) => Walk F.B.E F.named ((Eye.term e env).up F.B.t) ctx (S.up F.B.t) ((Eye.term e env).up F.B.t) ctx (S'.up F.B.t)
      | (S', some (side, ctx')) => Walk F.B.E F.named ((Eye.term e env).up F.B.t) ctx (S.up F.B.t) ((Eye.term side []).up F.B.t) ctx' (S'.up F.B.t) := by
  unfold unfoldRule
  cases hm : (argsOf ctx).1[r.major]? with
  | none => exact .none
  | some major =>
    dsimp only
    cases hc : asCon F.B F.B.skip F.named S major with
    | none => exact .none
    | some q =>
      obtain ⟨d, its, S'⟩ := q
      dsimp only
      have hc := asCon_ok F.B.skip_ok hc
      cases hr' : ruleOf F.B r n ls d with
      | none => exact .more .none (.look hc)
      | some q =>
        obtain ⟨j, nf, side⟩ := q
        dsimp only
        split
        · rename_i hl
          split at hl
          · cases hl
          · cases hl; exact .more .none (.look hc)
        · rename_i S2 side2 ctx2 hl
          split at hl
          · rename_i len
            have q := Prod.mk.inj hl
            obtain ⟨rfl, q2⟩ := q
            have q := Prod.mk.inj (Option.some.inj q2)
            obtain ⟨rfl, rfl⟩ := q
            obtain ⟨cl, j', h1, h2, h3⟩ := ruleOf_ok hr'
            simp only [Eye.up, view_tm hv]
            exact .more .none (.rule hr nk hm hc h1 h2 len.1 h3 cl)
          · cases hl

end Rules
