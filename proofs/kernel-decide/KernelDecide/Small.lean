import KernelDecide.Terms
/-!
# The rules don't allow everything

Rules by which every two terms are equal would prove anything of a program, and nobody would see it by the programs that they accept: an earlier form of these had that, since a step under a
binder left a variable without its new number. So here is an environment in which `Bool.true` isn't equal to `Bool.false` (`true_isn't_false`), as a wrong import may give it: it has a
definition whose value is a loose variable.

What it can't show: that `true` isn't `false` in an environment that has recursors, types and proofs. That's asked of official Lean, for terms made at random.
-/
namespace Rules.Small

/-- Constant 0 is `false`, constant 1 is `true`; constant 2 is a definition, and its value is a variable that nothing binds. -/
def world : World Unit where
  value c _ := if c = 2 then some (.bvar 0) else none
  ctor _ := none
  recursor _ := none
  side _ _ _ := none
  op _ := none
  gives _ _ _ := none
  add := ()
  add_gives h := by cases h
  zero := none
  succ := none
  noLevels := 0
  bool b := if b then 1 else 0
  text _ := none
  quot _ := false
  quotient := 0
  type _ _ := none
  firstCtor _ := none
  isZero _ := false
  says _ := none
  grounded := false

theorem no_type {t T : Tm} (h : Ty world t T) : False := by
  induction h with
  | const h _ => cases h
  | app _ _ ih => exact ih
  | data _ ih => exact ih
  | mdata _ ih => exact ih

/-! ## One step in any part of a term, and that its order doesn't matter -/

/-- Some steps at once, each in another part, or in what another one leaves (Tait's and Martin-Löf's). -/
inductive Par : Tm → Tm → Prop where
  | bvar {i} : Par (.bvar i) (.bvar i)
  | sort {l} : Par (.sort l) (.sort l)
  | const {c ls} : Par (.const c ls) (.const c ls)
  | num {n} : Par (.num n) (.num n)
  | str {s} : Par (.str s) (.str s)
  | app {f f' a a'} (h : Par f f') (h' : Par a a') : Par (.app f a) (.app f' a')
  | lam {t t' b b'} (h : Par t t') (h' : Par b b') : Par (.lam t b) (.lam t' b')
  | pi {t t' b b'} (h : Par t t') (h' : Par b b') : Par (.pi t b) (.pi t' b')
  | letE {t t' v v' b b'} (h : Par t t') (h' : Par v v') (h'' : Par b b') : Par (.letE t v b) (.letE t' v' b')
  | proj {s i x x'} (h : Par x x') : Par (.proj s i x) (.proj s i x')
  | data {m x x'} (h : Par x x') : Par (.data m x) (.data m x')
  | beta {t b b' a a'} (cl : (Tm.app (.lam t b) a).Closed) (h : Par b b') (h' : Par a a') : Par (.app (.lam t b) a) (b'.inst (Tm.cons a' .bvar) 0)
  | zeta {t v v' b b'} (cl : (Tm.letE t v b).Closed) (h : Par b b') (h' : Par v v') : Par (.letE t v b) (b'.inst (Tm.cons v' .bvar) 0)
  | mdata {m x x'} (cl : x.Closed) (h : Par x x') : Par (.data m x) x'

theorem Par.refl : ∀ t, Par t t
  | .bvar _ => .bvar | .sort _ => .sort | .const .. => .const | .num _ => .num | .str _ => .str
  | .app f a => .app (refl f) (refl a) | .lam t b => .lam (refl t) (refl b) | .pi t b => .pi (refl t) (refl b)
  | .letE t v b => .letE (refl t) (refl v) (refl b) | .proj _ _ x => .proj (refl x) | .data _ x => .data (refl x)

/-- A step leaves as many loose variables as there were, or fewer. -/
theorem Par.under {t u : Tm} (h : Par t u) : ∀ {d}, t.Below d → u.Below d := by
  induction h with
  | app _ _ ih ih' => intro d b; exact ⟨ih b.1, ih' b.2⟩
  | lam _ _ ih ih' => intro d b; exact ⟨ih b.1, ih' b.2⟩
  | pi _ _ ih ih' => intro d b; exact ⟨ih b.1, ih' b.2⟩
  | letE _ _ _ ih ih' ih'' => intro d b; exact ⟨ih b.1, ih' b.2.1, ih'' b.2.2⟩
  | proj _ ih => intro d b; exact ih b
  | data _ ih => intro d b; exact ih b
  | beta cl _ _ ih ih' => intro d _; exact Tm.below_mono (Nat.zero_le d) (Tm.inst1_closed (ih' cl.2) (ih cl.1.2))
  | zeta cl _ _ ih ih' => intro d _; exact Tm.below_mono (Nat.zero_le d) (Tm.inst1_closed (ih' cl.2.1) (ih cl.2.2))
  | mdata cl _ ih => intro d _; exact Tm.below_mono (Nat.zero_le d) (ih cl)
  | _ => intro _ b; exact b

/-- Closed terms put in for loose variables, and steps in both. -/
theorem Par.inst {t u : Tm} (h : Par t u) : ∀ {ρ ρ' : Nat → Tm} {d : Nat}, (∀ i, Par (ρ i) (ρ' i)) → Par (t.inst ρ d) (u.inst ρ' d) := by
  induction h with
  | @bvar i => intro ρ ρ' d hρ; simp only [Tm.inst]; split; exact .bvar; exact hρ _
  | sort => intros; exact .sort
  | const => intros; exact .const
  | num => intros; exact .num
  | str => intros; exact .str
  | app _ _ ih ih' => intro ρ ρ' d hρ; exact .app (ih hρ) (ih' hρ)
  | lam _ _ ih ih' => intro ρ ρ' d hρ; exact .lam (ih hρ) (ih' hρ)
  | pi _ _ ih ih' => intro ρ ρ' d hρ; exact .pi (ih hρ) (ih' hρ)
  | letE _ _ _ ih ih' ih'' => intro ρ ρ' d hρ; exact .letE (ih hρ) (ih' hρ) (ih'' hρ)
  | proj _ ih => intro ρ ρ' d hρ; exact .proj (ih hρ)
  | data _ ih => intro ρ ρ' d hρ; exact .data (ih hρ)
  | @beta t b b' a a' cl h h' _ _ =>
    intro ρ ρ' d _
    have r := Par.beta cl h h'
    rw [Tm.inst_closed cl, Tm.inst_closed (r.under cl)]; exact r
  | @zeta t v v' b b' cl h h' _ _ =>
    intro ρ ρ' d _
    have r := Par.zeta cl h h'
    rw [Tm.inst_closed cl, Tm.inst_closed (r.under cl)]; exact r
  | @mdata m x x' cl h _ =>
    intro ρ ρ' d _
    have r := Par.mdata (m := m) cl h
    rw [Tm.inst_closed (t := .data m x) cl, Tm.inst_closed (r.under cl)]; exact r

theorem cons_par {a a' : Tm} (h : Par a a') : ∀ i, Par (Tm.cons a .bvar i) (Tm.cons a' .bvar i)
  | 0 => h
  | _ + 1 => .bvar

/-- What two ways of making steps come to, both come to by some more. -/
theorem Par.diamond {t u : Tm} (h : Par t u) : ∀ {v}, Par t v → ∃ w, Par u w ∧ Par v w := by
  induction h with
  | bvar | sort | const | num | str => intro v h'; exact ⟨v, h', .refl _⟩
  | @app f f' a a' h h' ih ih' =>
    intro v k
    cases k with
    | app k k' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, .app w1 x1, .app w2 x2⟩
    | @beta t b b2 _ a2 cl k k' =>
      cases h with
      | @lam _ t1 _ b1 ht hb =>
        obtain ⟨w, w1, w2⟩ := ih (.lam (.refl _) k)
        obtain ⟨x, x1, x2⟩ := ih' k'
        cases w2 with
        | @lam _ t2 _ b3 _ hb2 =>
        cases w1 with
        | lam _ hb1 =>
        exact ⟨_, .beta ((Par.app (.lam ht hb) h').under cl) hb1 x1, hb2.inst (cons_par x2)⟩
  | @lam t t' b b' _ _ ih ih' =>
    intro v k
    cases k with
    | lam k k' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, .lam w1 x1, .lam w2 x2⟩
  | @pi t t' b b' _ _ ih ih' =>
    intro v k
    cases k with
    | pi k k' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, .pi w1 x1, .pi w2 x2⟩
  | @letE t t' v v' b b' h h' h'' ih ih' ih'' =>
    intro u k
    cases k with
    | letE k k' k'' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'; obtain ⟨y, y1, y2⟩ := ih'' k''
      exact ⟨_, .letE w1 x1 y1, .letE w2 x2 y2⟩
    | zeta cl k k' =>
      obtain ⟨x, x1, x2⟩ := ih' k'; obtain ⟨y, y1, y2⟩ := ih'' k
      exact ⟨_, .zeta ((Par.letE h h' h'').under cl) y1 x1, y2.inst (cons_par x2)⟩
  | proj _ ih =>
    intro v k
    cases k with
    | proj k => obtain ⟨w, w1, w2⟩ := ih k; exact ⟨_, .proj w1, .proj w2⟩
  | @data m x x' h ih =>
    intro v k
    cases k with
    | data k => obtain ⟨w, w1, w2⟩ := ih k; exact ⟨_, .data w1, .data w2⟩
    | mdata cl k => obtain ⟨w, w1, w2⟩ := ih k; exact ⟨w, .mdata (h.under cl) w1, w2⟩
  | @beta t b b' a a' cl h h' ih ih' =>
    intro v k
    cases k with
    | app k k' =>
      cases k with
      | lam kt kb =>
        obtain ⟨w, w1, w2⟩ := ih kb; obtain ⟨x, x1, x2⟩ := ih' k'
        exact ⟨_, w1.inst (cons_par x1), .beta ((Par.app (.lam kt kb) k').under cl) w2 x2⟩
    | beta _ k k' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, w1.inst (cons_par x1), w2.inst (cons_par x2)⟩
  | @zeta t v v' b b' cl h h' ih ih' =>
    intro u k
    cases k with
    | letE k k' k'' =>
      obtain ⟨w, w1, w2⟩ := ih k''; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, w1.inst (cons_par x1), .zeta ((Par.letE k k' k'').under cl) w2 x2⟩
    | zeta _ k k' =>
      obtain ⟨w, w1, w2⟩ := ih k; obtain ⟨x, x1, x2⟩ := ih' k'
      exact ⟨_, w1.inst (cons_par x1), w2.inst (cons_par x2)⟩
  | @mdata m x x' cl h ih =>
    intro v k
    cases k with
    | data k => obtain ⟨w, w1, w2⟩ := ih k; exact ⟨w, w1, .mdata (k.under cl) w2⟩
    | mdata _ k => exact ih k

/-- Some steps, one after the other. -/
inductive Star : Tm → Tm → Prop where
  | none {t} : Star t t
  | more {t u v} (h : Par t u) (more : Star u v) : Star t v

theorem Star.trans {t u v : Tm} (h : Star t u) (h' : Star u v) : Star t v := by
  induction h with
  | none => exact h'
  | more h _ ih => exact .more h (ih h')

theorem Star.strip {t u v : Tm} (h : Par t u) (h' : Star t v) : ∃ w, Star u w ∧ Par v w := by
  induction h' generalizing u with
  | none => exact ⟨u, .none, h⟩
  | more k _ ih =>
    obtain ⟨w, w1, w2⟩ := h.diamond k
    obtain ⟨x, x1, x2⟩ := ih w2
    exact ⟨x, .more w1 x1, x2⟩

theorem Star.confluent {t u v : Tm} (h : Star t u) (h' : Star t v) : ∃ w, Star u w ∧ Star v w := by
  induction h generalizing v with
  | none => exact ⟨v, h', .none⟩
  | more k _ ih =>
    obtain ⟨w, w1, w2⟩ := Star.strip k h'
    obtain ⟨x, x1, x2⟩ := ih w1
    exact ⟨x, x1, .more w2 x2⟩

theorem Star.map {f : Tm → Tm} (hf : ∀ {a b}, Par a b → Par (f a) (f b)) {t u : Tm} (h : Star t u) : Star (f t) (f u) := by
  induction h with
  | none => exact .none
  | more k _ ih => exact .more (hf k) ih

/-! ## The kernel's steps are such steps -/

theorem red_par {a b : Tm} {R : Tm → Tm → Prop} (h : Red world R a b) (cl : a.Closed) (cl' : b.Closed) : Par a b := by
  cases h with
  | beta _ => exact .beta cl (.refl _) (.refl _)
  | zeta _ => exact .zeta cl (.refl _) (.refl _)
  | data => exact .mdata cl (.refl _)
  | @delta c ls v h =>
    -- (the variable that nothing binds: this is no step of a closed term's)
    simp only [world] at h
    split at h
    · cases h; exact absurd cl' (Nat.lt_irrefl _)
    · cases h
  | field h _ => cases h
  | rule h => cases h
  | op h => cases h
  | opBit h => cases h
  | zero h => cases h
  | succ h => cases h
  | ruleZero h => cases h
  | ruleSucc h => cases h
  | text h => cases h
  | ruleK h => cases h
  | ruleKv g => cases g

/-- Equal terms come to one term. -/
theorem joins : ∀ {a b : Tm}, Eqv world a b → ∃ w, Star a w ∧ Star b w
  | _, _, .red h c c' => ⟨_, .more (red_par h c c') .none, .none⟩
  | _, _, .refl a => ⟨a, .none, .none⟩
  | _, _, .symm h => let ⟨w, h1, h2⟩ := joins h; ⟨w, h2, h1⟩
  | _, _, .trans h h' =>
    let ⟨_, h1, h2⟩ := joins h
    let ⟨_, k1, k2⟩ := joins h'
    let ⟨w, l1, l2⟩ := h2.confluent k1
    ⟨w, h1.trans l1, k2.trans l2⟩
  | _, _, .app h h' =>
    let ⟨_, h1, h2⟩ := joins h
    let ⟨_, k1, k2⟩ := joins h'
    ⟨_, (h1.map (f := (.app · _)) fun p => .app p (.refl _)).trans (k1.map (f := .app _) fun p => .app (.refl _) p),
      (h2.map (f := (.app · _)) fun p => .app p (.refl _)).trans (k2.map (f := .app _) fun p => .app (.refl _) p)⟩
  | _, _, .lam h h' =>
    let ⟨_, h1, h2⟩ := joins h
    let ⟨_, k1, k2⟩ := joins h'
    ⟨_, (h1.map (f := (.lam · _)) fun p => .lam p (.refl _)).trans (k1.map (f := .lam _) fun p => .lam (.refl _) p),
      (h2.map (f := (.lam · _)) fun p => .lam p (.refl _)).trans (k2.map (f := .lam _) fun p => .lam (.refl _) p)⟩
  | _, _, .pi h h' =>
    let ⟨_, h1, h2⟩ := joins h
    let ⟨_, k1, k2⟩ := joins h'
    ⟨_, (h1.map (f := (.pi · _)) fun p => .pi p (.refl _)).trans (k1.map (f := .pi _) fun p => .pi (.refl _) p),
      (h2.map (f := (.pi · _)) fun p => .pi p (.refl _)).trans (k2.map (f := .pi _) fun p => .pi (.refl _) p)⟩
  | _, _, .letE h h' h'' =>
    let ⟨_, h1, h2⟩ := joins h
    let ⟨_, k1, k2⟩ := joins h'
    let ⟨_, l1, l2⟩ := joins h''
    ⟨_, ((h1.map (f := (.letE · _ _)) fun p => .letE p (.refl _) (.refl _)).trans (k1.map (f := (.letE _ · _)) fun p => .letE (.refl _) p (.refl _))).trans
        (l1.map (f := .letE _ _) fun p => .letE (.refl _) (.refl _) p),
      ((h2.map (f := (.letE · _ _)) fun p => .letE p (.refl _) (.refl _)).trans (k2.map (f := (.letE _ · _)) fun p => .letE (.refl _) p (.refl _))).trans
        (l2.map (f := .letE _ _) fun p => .letE (.refl _) (.refl _) p)⟩
  | _, _, .proj h => let ⟨_, h1, h2⟩ := joins h; ⟨_, h1.map (f := .proj _ _) .proj, h2.map (f := .proj _ _) .proj⟩
  | _, _, .data h => let ⟨_, h1, h2⟩ := joins h; ⟨_, h1.map (f := .data _) .data, h2.map (f := .data _) .data⟩

theorem star_const {c ls : Nat} {u : Tm} (h : Star (.const c ls) u) : u = .const c ls := by
  generalize ht : Tm.const c ls = t at h
  induction h with
  | none => rfl
  | more k _ ih => subst ht; cases k; exact ih rfl

/-- **`true` isn't `false`** for the kernel's steps as they're written down here, in this environment. -/
theorem true_isn't_false : ¬ Eqv world (.const (world.bool true) world.noLevels) (.const (world.bool false) world.noLevels) := fun h => by
  obtain ⟨w, h1, h2⟩ := joins h
  have := (star_const h1).symm.trans (star_const h2)
  cases this

#print axioms true_isn't_false

end Rules.Small
