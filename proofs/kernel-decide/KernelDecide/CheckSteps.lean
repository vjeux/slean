import KernelDecide.CheckValues
/-! # The maker, once more: steps, and what a constant gives

| here | in the code | as read |
|---|---|---|
| `step_` | `engines/slean-kernel/src/rules/make.rs` `Machine::step` | `0a4bb332` |
| `step_`, `.lam` | `engines/slean-kernel/src/rules/make.rs` `Machine::step_beta` | `a4a17340` |
| `stepSlot` | `engines/slean-kernel/src/rules/make.rs` `Machine::step_field` | `14a59d41` |
| `fieldOf`, `step_`, `.const` | `engines/slean-kernel/src/rules/make.rs` `Machine::step_projection` | `3f58cf08` |
| `asCon` | `engines/slean-kernel/src/rules/make.rs` `Machine::as_con` | `3d93470a` |
| `fieldOf` | `engines/slean-kernel/src/rules/make.rs` `Machine::field_of` | `7a77b259` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-! ## Steps (`Machine::step`) -/

/-- Where a look goes on: from one spot to another, with what's left of the parts. -/
structure Went (F : Fun_ O) (a : Eye) (ctx : List Frame) (S : Knows_) where
  at_ : Eye
  ctx' : List Frame
  S' : Knows_
  ok : Walk F.B.E F.named (a.up F.B.t) ctx (S.up F.B.t) (at_.up F.B.t) ctx' (S'.up F.B.t)

/-- Which field, of which structure, a definition is of its last argument, and how many arguments it takes (`field_of`). -/
def fieldOf (B : Book O) (n ls : Nat) : Option (Nat × Nat × Nat × Nat) := match B.info n, B.value n ls with
  | some { kind := .defn .., .. }, some v =>
    let (k, e) := B.t.underFuns (v + 1) v
    match B.t.view e with
    | .proj s i x => match B.t.view x with
      | .bvar 0 => if B.isNoStructure s then none else if B.t.isClosed v then some (v, i, s, k) else none
      | _ => none
    | _ => none
  | _, _ => none

omit [DecidableEq O] in
theorem fieldOf_ok {B : Book O} {n ls v i s k : Nat} (h : fieldOf B n ls = some (v, i, s, k)) : B.E.value n ls = some (B.t.tm v) ∧ (B.t.tm v).Closed ∧ Under k (B.t.tm v) (.proj s i (.bvar 0)) := by
  unfold fieldOf at h
  split at h
  · rename_i v' _ hv
    dsimp only at h
    split at h
    · rename_i s' i' x he
      split at h
      · rename_i hx
        split at h
        · cases h
        · split at h
          · rename_i hc
            cases h
            refine ⟨B.value_ok hv, B.t.closed B.good hc, ?_⟩
            have u := B.t.under_ok (v + 1) v
            rw [view_tm he] at u
            simp only [Node.tm, view_tm hx] at u
            exact u
          · cases h
      · cases h
    · cases h
  · cases h

/-- One step, whatever it is: `none` where there's none. What was found out of the slots on the way is kept (`step`). -/
def step_ (F : Fun_ O) (a : Eye) (ctx : List Frame) (S : Knows_) : Knows_ × Bool × Eye × List Frame := match a with
  | .slot s => match stepSlot F.B F.B.skip F.named s ctx S with
    | some (_, some n) => (n.S, true, n.at_, n.ctx)
    | some (S', none) => (S', false, a, ctx)
    | none => (S, false, a, ctx)
  | .term e env => match F.B.t.view e, ctx with
    | .data _ b, ctx => (S, true, .term b env, ctx)
    | .app f x, ctx => ((slotFor F.B.t F.named S x env).2, true, .term f env, .arg (slotFor F.B.t F.named S x env).1 :: ctx)
    | .lam _ b, .arg s :: ctx => (S, true, .term b (s :: env), ctx)
    | .letE _ v b, ctx => ((slotFor F.B.t F.named S v env).2, true, .term b ((slotFor F.B.t F.named S v env).1 :: env), ctx)
    | .bvar i, ctx => match slotOf F.named env i with
      | some s => (S, true, .slot s, ctx)
      | none => (S, false, a, ctx)
    | .proj s i x, ctx => if F.B.isNoStructure s then (S, false, a, ctx) else (S, true, .term x env, .proj s i :: ctx)
    | .const n ls, ctx => if F.B.hasOp n then (S, false, a, ctx) else match fieldOf F.B n ls with
      | some (_, i, s, k) => match (argsOf ctx).1[k - 1]? with
        | some last => if 0 < k then (S, true, .slot last, .proj s i :: ctx.drop k) else (S, false, a, ctx)
        | none => (S, false, a, ctx)
      | none => (S, false, a, ctx)
    | _, _ => (S, false, a, ctx)

omit [DecidableEq O] in
theorem step_ok (F : Fun_ O) (a : Eye) (ctx : List Frame) (S : Knows_) :
    Walk F.B.E F.named (a.up F.B.t) ctx (S.up F.B.t) ((step_ F a ctx S).2.2.1.up F.B.t) (step_ F a ctx S).2.2.2 ((step_ F a ctx S).1.up F.B.t) := by
  cases a with
  | slot s =>
    simp only [step_]
    split
    · rename_i S' n h
      have := stepSlot_ok F.B.skip_ok h
      exact this
    · rename_i S' h
      have := stepSlot_ok F.B.skip_ok h
      exact this
    · exact .none
  | term e env =>
    simp only [step_]
    split
    · rename_i h; simp only [Eye.up, view_tm h]; exact .more .none .data
    · rename_i h; simp only [Eye.up, view_tm h]; exact .more .none (.app (slotFor_ok ..))
    · rename_i h; simp only [Eye.up, view_tm h]; exact .more .none .beta
    · rename_i h; simp only [Eye.up, view_tm h]; exact .more .none (.zeta (slotFor_ok ..))
    · rename_i h
      split
      · rename_i s hs; simp only [Eye.up, view_tm h]; exact .more .none (.var hs)
      · exact .none
    · rename_i h
      split
      · exact .none
      · simp only [Eye.up, view_tm h]; exact .more .none .proj
    · rename_i n ls h
      split
      · exact .none
      · split
        · rename_i v i s k hf
          split
          · rename_i last hl
            split
            · rename_i k0
              obtain ⟨hv, hu⟩ := fieldOf_ok hf
              simp only [Eye.up, view_tm h]; exact .more .none (.projection hv hu.1 hu.2 hl k0)
            · exact .none
          · exact .none
        · exact .none
    · exact .none

end Rules
