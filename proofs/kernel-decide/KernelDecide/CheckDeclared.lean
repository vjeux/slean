import KernelDecide.CheckNow
/-! # The maker, once more: what a slot stands for, and what a declaration says (`kind.rs`)

| here | in the code | as read |
|---|---|---|
| `typeOf` | `engines/slean-kernel/src/rules/kind.rs` `Machine::type_of` | `0ab49fc8` |
| `heads` | `engines/slean-kernel/src/rules/kind.rs` `Machine::named` | `ce6f0873` |
| `sortOf` | `engines/slean-kernel/src/rules/kind.rs` `Machine::sort_of` | `59cc0e5b` |
| `declared` | `engines/slean-kernel/src/rules/kind.rs` `Machine::declared` | `23abe247` |
| `stands` | `engines/slean-kernel/src/rules/kind.rs` `Machine::stands_for` | `7e79e905` |
| `saysOf` | `engines/slean-kernel/src/rules/kind.rs` `Machine::says` | `1c9c70d4` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- A term's number for the term. -/
def upIt (t : Table) : (Nat × List Nat) ⊕ Nat → (Tm × List Nat) ⊕ Nat
  | .inl (e, env) => .inl (t.tm e, env)
  | .inr x => .inr x

/-- What a slot's term is behind variables for which slots were put in, or the variable that it is (`stands_for`). `n`: how many looks at most. -/
def standsFor (F : Fun_ O) (S : Knows_) : Nat → Know → Option ((Nat × List Nat) ⊕ Nat)
  | 0, _ => none
  | _ + 1, .var x => some (.inr x)
  | n + 1, .term e env | n + 1, .made e env _ _ => match F.B.t.view e with
    | .bvar i => match slotOf F.named env i with
      | some s => match S.terms[s]? with
        | some w => standsFor F S n w
        | none => none
      | none => none
    | _ => some (.inl (e, env))

omit [DecidableEq O] in
theorem standsFor_ok {F : Fun_ O} {S : Knows_} : ∀ {n : Nat} {v : Know} {r : (Nat × List Nat) ⊕ Nat}, standsFor F S n v = some r → StandsFor F.named (S.up F.B.t) (v.up F.B.t) (upIt F.B.t r) := by
  intro n
  induction n with
  | zero => intro v r h; cases v <;> simp [standsFor] at h
  | succ n ih =>
    have go : ∀ {v : Know} {e : Nat} {env : List Nat} {r : (Nat × List Nat) ⊕ Nat}, (v.up F.B.t).term? = some (F.B.t.tm e, env) →
        (match F.B.t.view e with
          | .bvar i => match slotOf F.named env i with
            | some s => match S.terms[s]? with
              | some w => standsFor F S n w
              | none => none
            | none => none
          | _ => some (.inl (e, env))) = some r → StandsFor F.named (S.up F.B.t) (v.up F.B.t) (upIt F.B.t r) := by
      intro v e env r hv h
      split at h
      · rename_i i he
        rw [view_tm he] at hv
        split at h
        · rename_i s hs
          split at h
          · rename_i w hw; exact .bound hv hs (up_term hw) (ih h)
          · cases h
        · cases h
      · cases h; exact .term hv
    intro v r h
    cases v with
    | var x => simp only [standsFor, Option.some.injEq] at h; subst h; exact .var
    | term e env => exact go (v := .term e env) rfl h
    | made e env c its => exact go (v := .made e env c its) rfl h

/-- (More looks than there are slots can't be needed: a slot's term names older ones.) -/
def stands (F : Fun_ O) (S : Knows_) (v : Know) : Option ((Nat × List Nat) ⊕ Nat) := standsFor F S (S.terms.size + 2) v

/-- A constant with its levels and its arguments' slots (`named`). -/
structure Named_ where
  c : Nat
  ls : Nat
  args : List Nat
  deriving Repr, DecidableEq

/-- The constant that a term is as it stands there; its arguments get slots, the last one first. -/
def heads (F : Fun_ O) : Nat → Nat → List Nat → Knows_ → List Nat → Option (Named_ × Knows_ × Nat)
  | 0, _, _, _, _ => none
  | n + 1, e, env, S, as => match F.B.t.view e with
    | .data _ b => (heads F n b env S as).map fun r => (r.1, r.2.1, r.2.2 + 1)
    | .app f a => (heads F n f env (slotFor F.B.t F.named S a env).2 ((slotFor F.B.t F.named S a env).1 :: as)).map fun r => (r.1, r.2.1, r.2.2 + 1)
    | .const c ls => some (⟨c, ls, as⟩, S, 1)
    | _ => none

omit [DecidableEq O] in
theorem heads_ok {F : Fun_ O} : ∀ {n e : Nat} {env as : List Nat} {S S' : Knows_} {r : Named_} {k : Nat}, heads F n e env S as = some (r, S', k) →
    Heads F.named r.c r.ls (F.B.t.tm e) env (S.up F.B.t) as (S'.up F.B.t) r.args := by
  intro n
  induction n with
  | zero => intro e env as S S' r k h; cases h
  | succ n ih =>
    intro e env as S S' r k h
    simp only [heads] at h
    split at h
    · rename_i hv; obtain ⟨⟨r', S1, k'⟩, h1, h⟩ := Option.map_eq_some_iff.1 h; cases h; rw [view_tm hv]; exact .data (ih h1)
    · rename_i hv; obtain ⟨⟨r', S1, k'⟩, h1, h⟩ := Option.map_eq_some_iff.1 h; cases h; rw [view_tm hv]; exact .app (slotFor_ok ..) (ih h1)
    · rename_i hv; cases h; rw [view_tm hv]; exact .const
    · cases h

/-- What's under the first binder of a type, metadata before it looked through (`under`). -/
theorem under1_ok {t : Table} : ∀ {n e b : Nat}, t.under1 n e = some b → ∀ {k : Nat} {c : Tm}, Binders k (t.tm b) c → Binders (k + 1) (t.tm e) c := by
  intro n
  induction n with
  | zero => intro e b h; simp [Table.under1] at h
  | succ n ih =>
    intro e b h k c hb
    simp only [Table.under1] at h
    split at h
    · rename_i hv; cases h; rw [view_tm hv]; exact .pi hb
    · rename_i hv; rw [view_tm hv]; exact .data (ih h hb)
    · cases h

/-- What's under the first binders of a type, for so many arguments. -/
def bindersOf (t : Table) : Nat → Nat → Option Nat
  | 0, e => some e
  | k + 1, e => (t.under1 (e + 1) e).bind (bindersOf t k)

theorem bindersOf_ok {t : Table} : ∀ {k e b : Nat}, bindersOf t k e = some b → Binders k (t.tm e) (t.tm b) := by
  intro k
  induction k with
  | zero => intro e b h; simp only [bindersOf, Option.some.injEq] at h; subst h; exact .none
  | succ k ih =>
    intro e b h
    obtain ⟨b', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact under1_ok h1 (ih h2)

/-- The declared type of `c` at the levels, under these arguments (`declared`). -/
def declared (B : Book O) (c ls k : Nat) : Option Nat := match B.type c ls with
  | some t => if B.t.isClosed t then bindersOf B.t k t else none
  | none => none

omit [DecidableEq O] in
theorem declared_ok {B : Book O} {c ls b : Nat} {ss : List Nat} (h : declared B c ls ss.length = some b) : Declared B.E c ls ss (B.t.tm b) := by
  unfold declared at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc; exact ⟨_, B.type_ok ht, B.t.closed B.good hc, bindersOf_ok h⟩
    · cases h
  · cases h

/-- Whether there's no metadata on the way to the constant that a term begins with. -/
def Table.isPlain (t : Table) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, e => match t.view e with
    | .const .. => true
    | .app f _ => t.isPlain n f
    | _ => false

theorem isPlain_ok {t : Table} : ∀ {n e : Nat}, t.isPlain n e = true → (t.tm e).plain = true := by
  intro n
  induction n with
  | zero => intro e h; cases h
  | succ n ih =>
    intro e h
    simp only [Table.isPlain] at h
    split at h
    · rename_i hv; rw [view_tm hv]; rfl
    · rename_i hv; rw [view_tm hv]; exact ih h
    · cases h

/-- What the declared type of a proof's constant is (`type_of`), and what's known of the slots then; with the parts that it took. -/
def typeOf (F : Fun_ O) (S : Knows_) (v : Know) : Option (Nat × List Nat × Knows_ × Nat) := match stands F S v with
  | some (.inl (e, env)) => match heads F (e + 1) e env S [] with
    | some (r, S', k) => match declared F.B r.c r.ls r.args.length with
      | some b => some (b, r.args.reverse, S', k + r.args.length)
      | none => none
    | none => none
  | _ => none

omit [DecidableEq O] in
theorem typeOf_ok {F : Fun_ O} {S S' : Knows_} {v : Know} {b k : Nat} {env' : List Nat} (h : typeOf F S v = some (b, env', S', k)) :
    Typed F.B.E F.named (S.up F.B.t) (v.up F.B.t) (F.B.t.tm b) env' (S'.up F.B.t) := by
  unfold typeOf at h
  split at h
  · rename_i e env hs
    split at h
    · rename_i r S1 k1 h1
      split at h
      · rename_i b' h2; cases h; exact .is (standsFor_ok hs) (heads_ok h1) (declared_ok h2)
      · cases h
    · cases h
  · cases h

/-- Whether no rule of the kernel's looks at this constant where two terms are compared. -/
def Book.isStill (B : Book O) (c : Nat) : Bool := (B.info c).isSome && (B.E.recursor c).isNone && !B.E.quot c && c != B.E.bool true

omit [DecidableEq O] in
theorem isStill_ok {B : Book O} {c : Nat} (h : B.isStill c = true) : B.E.Still c := by
  simp only [Book.isStill, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- The type by the declaration of a constant that no rule looks at, without metadata (`says`). -/
def saysOf (F : Fun_ O) (S : Knows_) (v : Know) : Option (Nat × List Nat × Knows_ × Nat) := match stands F S v with
  | some (.inl (e, env)) => if F.B.t.isPlain (e + 1) e then match heads F (e + 1) e env S [] with
      | some (r, S', k) => if F.B.isStill r.c then match declared F.B r.c r.ls r.args.length with
          | some b => some (b, r.args.reverse, S', k + r.args.length)
          | none => none
        else none
      | none => none
    else none
  | _ => none

omit [DecidableEq O] in
theorem saysOf_ok {F : Fun_ O} {S S' : Knows_} {v : Know} {b k : Nat} {env' : List Nat} (h : saysOf F S v = some (b, env', S', k)) :
    Says F.B.E F.named (S.up F.B.t) (v.up F.B.t) (F.B.t.tm b) env' (S'.up F.B.t) := by
  unfold saysOf at h
  split at h
  · rename_i e env hs
    split at h
    · rename_i hp
      split at h
      · rename_i r S1 k1 h1
        split at h
        · rename_i hq
          split at h
          · rename_i b' h2; cases h; exact .is (standsFor_ok hs) (heads_ok h1) (isPlain_ok hp) (isStill_ok hq) (declared_ok h2)
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The constant that a type is as it stands, and the sort that its declaration gives it (`named`, `sort_of`). -/
def sortOf (F : Fun_ O) (S : Knows_) (t : Nat) (env : List Nat) : Option (Named_ × Nat × Knows_ × Nat) := if F.B.t.isPlain (t + 1) t then match heads F (t + 1) t env S [] with
    | some (r, S', k) => match declared F.B r.c r.ls r.args.length with
      | some b => match stands F S' (.term b r.args.reverse) with
        | some (.inl (q, _)) => match F.B.t.view q with
          | .sort l => some (r, l, S', k + r.args.length)
          | _ => none
        | _ => none
      | none => none
    | none => none
  else none

omit [DecidableEq O] in
theorem sortOf_ok {F : Fun_ O} {S S' : Knows_} {t l k : Nat} {env : List Nat} {r : Named_} (h : sortOf F S t env = some (r, l, S', k)) :
    OfSort F.B.E F.named (S.up F.B.t) (F.B.t.tm t) env l (S'.up F.B.t) := by
  unfold sortOf at h
  split at h
  · rename_i hp
    split at h
    · rename_i r1 S1 k1 h1
      split at h
      · rename_i b h2
        split at h
        · rename_i q env' h3
          split at h
          · rename_i l' hl
            cases h
            have so := standsFor_ok h3
            simp only [upIt, view_tm hl, Know.up] at so
            exact .is (heads_ok h1) (isPlain_ok hp) (declared_ok h2) so
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end Rules
