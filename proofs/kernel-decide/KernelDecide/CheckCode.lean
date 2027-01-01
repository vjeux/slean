import KernelDecide.CheckWays
/-! # The maker, once more: `choose` and `run`

| here | in the code | as read |
|---|---|---|
| `run_` | `engines/slean-kernel/src/rules/make.rs` `Machine::run` | `8a36a9cc` |
| `choose_` | `engines/slean-kernel/src/rules/make.rs` `Machine::choose` | `8b09d513` |
| `beside` | `engines/slean-kernel/src/rules/make.rs` `Machine::text_beside` | `10e521c8` |
| `choice_`, of `K` | `engines/slean-kernel/src/rules/kind.rs` `Machine::unfold_k` | `c1634918` |
| `function_` | `engines/slean-kernel/src/rules/make.rs` `Machine::make_function` | `93ff34b7` |
| `body_` | `engines/slean-kernel/src/rules/make.rs` `Machine::body` | `06d80fed` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- What `run` is called by. -/
abbrev Runner (F : Fun_ O) := (a : Eye) → (ctx : List Frame) → (c : Now) → Err (Way_ F a ctx c)

/-- The ways of the constructors, one after the other. `S`, `n0`: what's known and set before each; `fields`: where their fields go; `at_`: the ways that the instruction says. -/
def ways_ (R : Runner F) (n ls : Nat) (r : Recursor) (ctx : List Frame) (x fields n1 : Nat) (S : Knows_) (at_ : List (Nat × Nat × Nat)) :
    (ws : List (Option (Nat × Nat × Nat))) → (c : Now) → Err (Ways_ F n ls r ctx 0 x fields S at_ ws)
  | [], c => .ok ⟨c, fun _ _ _ _ h => by simp at h⟩
  | none :: ws, c => do
    let r ← ways_ R n ls r ctx x fields n1 S at_ ws c
    .ok ⟨r.d, fun hq d nf side h => r.ok hq d nf side (by simpa using h)⟩
  | some (d, nf, side) :: ws, c => do
    let S' := (S.withFields fields nf).add (.con x d (fieldSlots_ S nf))
    let w ← R (.term side []) (wayCtx ctx r (fieldSlots_ S nf)) { c with S := S' }
    let r' ← ways_ R n ls r ctx x fields n1 S at_ ws w.d
    if h : F.quiet = true ∨ (at_.lookup d = some (c.pc, nf) ∧ fields + nf ≤ c.n ∧ c.n ≤ F.N) then
      .ok ⟨r'.d, fun hq d' nf' side' hm to n' hl => by
        rcases List.mem_cons.1 hm with e | hm
        · cases e
          rcases h with h | h
          · rw [hq] at h; cases h
          · rw [h.1] at hl; cases hl
            refine ⟨rfl, c.n, h.2.1, h.2.2, ?_⟩
            have q := w.ok hq
            have e : (Now.place { c with S := S' } F.B.t) = { pc := c.pc, n := c.n, S := ((S.up F.B.t).withFields fields nf).add (.con x d (fieldSlots (S.up F.B.t) nf)) } := by
              simp only [Now.place, S', up_fieldSlots, ← up_withFields]; rfl
            rw [e, ← up_fieldSlots F.B.t] at q
            exact q
        · exact r'.ok hq d' nf' side' hm to n' hl⟩
    else .error s!"the way of the constructor {d} isn't where the maker has it"

theorem mem_set_none {α : Type} : ∀ {l : List (Option α)} {i : Nat} {a b : α}, some b ∈ l.set i (some a) → b = a ∨ some b ∈ l
  | [], _, _, _, h => by simp at h
  | x :: l, 0, a, b, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with h | h
    · exact .inl (Option.some.inj h)
    · exact .inr (List.mem_cons_of_mem _ h)
  | x :: l, i + 1, a, b, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with h | h
    · exact .inr (h ▸ List.mem_cons_self ..)
    · exact (mem_set_none h).imp id (List.mem_cons_of_mem _)

omit [DecidableEq O] in
/-- Each way is by the first rule with its constructor's name. -/
theorem waysOf_ok {B : Book O} {n ls : Nat} {r : Recursor} {ws : List (Option (Nat × Nat × Nat))} (h : waysOf B n ls r = some ws) :
    r.k = false ∧ ∀ d nf side, some (d, nf, side) ∈ ws → IsRule B.E r n ls d nf (B.t.tm side) := by
  unfold waysOf at h
  split at h
  · cases h
  · rename_i hc
    have nk : r.k = false := by
      cases hk : r.k with
      | false => rfl
      | true => rw [hk] at hc; simp at hc
    refine ⟨nk, ?_⟩
    have : ∀ (rs : List (Nat × Nat)) (ways ws : List (Option (Nat × Nat × Nat))), waysOf.go B n ls r rs ways = some ws →
        (∀ d nf side, some (d, nf, side) ∈ ways → IsRule B.E r n ls d nf (B.t.tm side)) → ∀ d nf side, some (d, nf, side) ∈ ws → IsRule B.E r n ls d nf (B.t.tm side) := by
      intro rs
      induction rs with
      | nil => intro ways ws h q; cases h; exact q
      | cons x rs ih =>
        intro ways ws h q
        obtain ⟨d, k⟩ := x
        simp only [waysOf.go] at h
        split at h
        · split at h
          · cases h
          · split at h
            · exact ih _ _ h q
            · cases h
          · split at h
            · rename_i j nf side hr
              split at h
              · cases h
              · refine ih _ _ h fun d' nf' side' hm => ?_
                rcases mem_set_none hm with e | hm
                · cases e; exact ruleOf_ok hr
                · exact q d' nf' side' hm
            · cases h
        · cases h
    exact this _ _ _ h fun d nf side hm => by
      have := List.eq_of_mem_replicate hm
      cases this

omit [DecidableEq O] in
/-- A choice where each way that the instruction says is right by some rule. -/
theorem Code.cases {E : World O} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat} {c ls : Nat} {env : List Nat} {ctx : List Frame} {r : Recursor}
    {major x : Nat} {ways : List (Nat × Nat × Nat)} {p q : Place} (rec_ : E.recursor c = some r) (nk : r.k = false) (hm : (argsOf ctx).1[r.major]? = some major)
    (m : Mk E P terms fns named N (.var major x) p q) (at_ins : P.code q.pc = some (.case x ways q.n))
    (way : ∀ d to n, ways.lookup d = some (to, n) → ∃ side top, IsRule E r c ls d n side ∧ q.n + n ≤ top ∧ top ≤ N ∧
      Code E P terms fns named N (.term side []) (wayCtx ctx r (fieldSlots q.S n)) { pc := to, n := top, S := (q.S.withFields q.n n).add (.con x d (fieldSlots q.S n)) }) :
    Code E P terms fns named N (.term (.const c ls) env) ctx p := by
  classical
  refine .case rec_ nk hm m at_ins (fun d => if h : ∃ w, ways.lookup d = some w then (way d _ _ h.choose_spec).choose else .sort 0)
    (fun d => if h : ∃ w, ways.lookup d = some w then (way d _ _ h.choose_spec).choose_spec.choose else 0) ?_ ?_
  · intro d to n hl
    have h : ∃ w, ways.lookup d = some w := ⟨_, hl⟩
    have e : h.choose = (to, n) := Option.some.inj (h.choose_spec.symm.trans hl)
    simp only [h, dite_true]
    have q := (way d _ _ h.choose_spec).choose_spec.choose_spec
    rw [show n = h.choose.2 by rw [e]]
    exact ⟨q.1, q.2.1, q.2.2.1⟩
  · intro d to n hl
    have h : ∃ w, ways.lookup d = some w := ⟨_, hl⟩
    have e : h.choose = (to, n) := Option.some.inj (h.choose_spec.symm.trans hl)
    simp only [h, dite_true]
    have q := (way d _ _ h.choose_spec).choose_spec.choose_spec.2.2.2
    rw [show n = h.choose.2 by rw [e], show to = h.choose.1 by rw [e]]
    exact q

/-- What `lookup` finds is in the list. -/
theorem mem_of_lookup {β : Type} {d : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup d = some b → (d, b) ∈ l
  | [], h => by simp at h
  | (d', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; have := eq_of_beq he; subst this; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- What `choose` knows of its recursor: its rules by the constructors' indexes. -/
structure Chosen (F : Fun_ O) (e : Nat) (ctx : List Frame) where
  n : Nat
  ls : Nat
  r : Recursor
  major : Nat
  ws : List (Option (Nat × Nat × Nat))
  hv : F.B.t.view e = .const n ls
  hr : F.B.E.recursor n = some r
  nk : r.k = false
  hm : (argsOf ctx).1[r.major]? = some major
  rules : ∀ d nf side, some (d, nf, side) ∈ ws → IsRule F.B.E r n ls d nf (F.B.t.tm side)

/-- `none`: it's none of the recursors that the maker knows, or lacks arguments. -/
def chosen (F : Fun_ O) (e : Nat) (ctx : List Frame) : Option (Chosen F e ctx) := match hv : F.B.t.view e with
  | .const n ls => match hr : F.B.E.recursor n with
    | none => none
    | some r => match hm : (argsOf ctx).1[r.major]? with
      | none => none
      | some major => match hw : waysOf F.B n ls r with
        | none => none
        | some ws => some { n, ls, r, major, ws, hv, hr, nk := (waysOf_ok hw).1, hm, rules := (waysOf_ok hw).2 }
  | _ => none

/-- `Nat`'s two rules. -/
structure Numbers {F : Fun_ O} {e : Nat} {ctx : List Frame} (q : Chosen F e ctx) where
  z : Nat
  side0 : Nat
  s : Nat
  side1 : Nat
  hz : F.B.E.zero = some z
  hs : F.B.E.succ = some s
  m0 : some (z, 0, side0) ∈ q.ws
  m1 : some (s, 1, side1) ∈ q.ws

/-- `some none`: no recursor of numbers. `none`: one that the maker leaves to the kernel. -/
def numbersOf {F : Fun_ O} {e : Nat} {ctx : List Frame} (q : Chosen F e ctx) : Option (Option (Numbers q)) :=
  let is := fun z : Option Nat => q.ws.any fun w => match w with | some (d, _) => z = some d | none => false
  if is F.B.E.zero || is F.B.E.succ then match hz : q.ws with
    | [some (z, 0, side0), some (s, 1, side1)] =>
      if h : F.B.E.zero = some z ∧ F.B.E.succ = some s then some (some ⟨z, side0, s, side1, h.1, h.2, by rw [hz]; simp, by rw [hz]; simp⟩) else none
    | _ => none
  else some none

/-- The ordinary choice, by a number or by the constructor, once the major premise is in the variable `x`. -/
def choice1 (R : Runner F) (e : Nat) (env : List Nat) (ctx : List Frame) (q : Chosen F e ctx) (nu : Option (Numbers q)) (c : Now) (x : Out F (.var q.major) c) (hl : x.d.left = false) :
    Err (Way_ F (.term e env) ctx c) := match nu with
  | some nu => do
    let k := x.d
    -- a successor first, whose number before goes to a variable of its own
    let w1 ← R (.term nu.side1 []) (wayCtx ctx q.r [k.S.vals.size]) { k with pc := k.pc + 1, n := k.n + 1, S := k.S.push (.var k.n) }
    let w0 ← R (.term nu.side0 []) (wayCtx ctx q.r []) { w1.d with S := k.S }
    if h : F.quiet = true ∨ (F.B.P.code k.pc = some (.nat x.x w1.d.pc k.n) ∧ k.n < F.N ∧ k.n < w1.d.n) then
      .ok ⟨w0.d, fun hq => by
        rcases h with h | h
        · rw [hq] at h; cases h
        have mx := x.ok ⟨hq, hl⟩
        have q1 := w1.ok hq
        have q0 := w0.ok hq
        simp only [Eye.up, view_tm q.hv]
        refine .nat (z := nu.z) (s := nu.s) q.hr q.nk q.hm mx h.1 h.2.1 w1.d.n (k.n + 1) h.2.2 (Nat.lt_succ_self _) nu.hz nu.hs
          (q.rules nu.z 0 nu.side0 nu.m0) (q.rules nu.s 1 nu.side1 nu.m1) q0 ?_
        have e : (Now.place { k with pc := k.pc + 1, n := k.n + 1, S := k.S.push (.var k.n) } F.B.t) =
            { pc := (k.place F.B.t).pc + 1, n := k.n + 1, S := (k.place F.B.t).S.push (.var k.n) } := by simp only [Now.place, up_push]; rfl
        rw [e, ← up_size F.B.t] at q1
        exact q1⟩
    else .error s!"at {k.pc} there's no choice by a number"
  | none => do
    let k := x.d
    let most := q.ws.foldl (fun m w => match w with | some (_, nf, _) => max m nf | none => m) 0
    let at_ := match F.B.P.code k.pc with
      | some (.case _ ways _) => ways
      | _ => []
    let r' ← ways_ R q.n q.ls q.r ctx x.x k.n (k.n + most) k.S at_ q.ws { k with pc := k.pc + 1, n := k.n + most }
    if h : F.quiet = true ∨ (F.B.P.code k.pc = some (.case x.x at_ k.n) ∧ at_.all (fun w => q.ws.any fun v => match v with | some (d, _) => d = w.1 | none => false) = true) then
      .ok ⟨r'.d, fun hq => by
        rcases h with h | h
        · rw [hq] at h; cases h
        have mx := x.ok ⟨hq, hl⟩
        simp only [Eye.up, view_tm q.hv]
        refine Code.cases q.hr q.nk q.hm mx h.1 fun d to n' hl => ?_
        -- (each way that the instruction says is one of the maker's)
        have := List.all_eq_true.1 h.2 _ (mem_of_lookup hl)
        obtain ⟨v, hv, hd⟩ := List.any_eq_true.1 this
        cases v with
        | none => cases hd
        | some v =>
          obtain ⟨d', nf, side⟩ := v
          have hd : d' = d := of_decide_eq_true hd
          subst hd
          obtain ⟨e, top, t1, t2, w⟩ := r'.ok hq _ _ _ hv to n' hl
          subst e
          exact ⟨_, top, q.rules _ _ _ hv, t1, t2, w⟩⟩
    else .error s!"at {k.pc} there's no choice by these constructors"

/-- A text that's known to be taken apart here, the last such one, and the rule for its constructor (`text_beside`). -/
structure Beside {F : Fun_ O} {e : Nat} {ctx : List Frame} (q : Chosen F e ctx) (S : Knows_) where
  y : Nat
  d : Nat
  its : List Nat
  side : Nat
  known : Fact.con y d its ∈ S.facts
  rule : some (d, its.length, side) ∈ q.ws

def beside {F : Fun_ O} {e : Nat} {ctx : List Frame} (q : Chosen F e ctx) (S : Knows_) : Option (Beside q S) :=
  match hf : S.facts.find? fun f => match f with
    | .con _ d _ => match F.B.info d with
      | some { kind := .ctor i .., .. } => F.B.string = some i
      | _ => false
    | .field .. => false with
  | some (.con y d its) => match hw : q.ws.find? fun w => match w with | some (d', nf, _) => d' = d && nf = its.length | none => false with
    | some (some (d', nf, side)) => if h : d' = d ∧ nf = its.length then
        some ⟨y, d, its, side, List.mem_of_find?_eq_some hf, by have := List.mem_of_find?_eq_some hw; rw [h.1, h.2] at this; exact this⟩ else none
    | _ => none
  | _ => none

/-- `choose`: a way for each constructor. `none`: it's none of the recursors that the maker knows, or lacks arguments, and nothing was written. -/
def choose_ (M : Makers F) (R : Runner F) (e : Nat) (env : List Nat) (ctx : List Frame) (c : Now) : Err (Option (Way_ F (.term e env) ctx c)) :=
  match chosen F e ctx with
  | none => .ok none
  | some q => match numbersOf q with
    | none => .ok none
    | some nu => do
      let x ← varNow M q.major c
      if hl : x.d.left = true then .ok (some (← leaveWay F c.pc _ ctx c x.d)) else
      match beside q x.d.S with
      | none => do .ok (some (← choice1 R e env ctx q nu c x (by simpa using hl)))
      | some t => do
        let k := x.d
        let w1 ← R (.term t.side []) (wayCtx ctx q.r t.its) { k with pc := k.pc + 1, S := k.S.add (.con x.x t.d t.its) }
        let c2 : Now := { w1.d with S := k.S, left := false }
        if hx : k.S.vals[q.major]? = some (.var x.x) then do
          let x2 : Out F (.var q.major) c2 := ⟨x.x, c2, id, fun _ => .known (up_get (t := F.B.t) hx)⟩
          let w2 ← choice1 R e env ctx q nu c2 x2 rfl
          if h : F.quiet = true ∨ (F.B.P.code k.pc = some (.twin t.y x.x w1.d.pc) ∧ k.n ≤ w1.d.n) then
            .ok (some ⟨w2.d, fun hq => by
              rcases h with h | h
              · rw [hq] at h; cases h
              have mx := x.ok ⟨hq, by simpa using hl⟩
              have q1 := w1.ok hq
              have q2 := w2.ok hq
              simp only [Eye.up, view_tm q.hv] at q2 ⊢
              exact .twin q.hr q.nk q.hm mx h.1 t.known (q.rules _ _ _ t.rule) q1 h.2 q2⟩)
          else .error s!"at {k.pc} it isn't asked whether two texts are one"
        else .error "the major premise's slot isn't its variable"

/-- `K` was put in: its code goes on. -/
def Way_.behind {a a' : Eye} {ctx ctx' : List Frame} {c d : Now} (w : Way_ F a' ctx' d)
    (ok : F.quiet = false → Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (a'.up F.B.t) ctx' (d.place F.B.t) → Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (a.up F.B.t) ctx (c.place F.B.t)) :
    Way_ F a ctx c := ⟨w.d, fun h => ok h (w.ok h)⟩

/-- The same way, with other counters. -/
def Way_.counted {a : Eye} {ctx : List Frame} {c c' : Now} (w : Way_ F a ctx c') (h : c'.place F.B.t = c.place F.B.t) (choices : Nat) : Way_ F a ctx c :=
  ⟨{ w.d with choices := choices }, fun hq => h ▸ w.ok hq⟩

/-- Where no step is left and nothing is put in: a choice, or the way's end. -/
def choice_ (R : Runner F) (M : Makers F) (from_ : Nat) (a : Eye) (ctx : List Frame) (d : Now) : Err (Way_ F a ctx d) :=
  match a with
  | .slot s => do endWay from_ (.slot s) ctx d (← value_ M true (.slot s) ctx d)
  | .term e env =>
    let rules := match F.B.t.view e with
      | .const n _ => match F.B.E.recursor n with
        | some r => some r.rules.length
        | none => none
      | _ => none
    match rules with
    | some rs =>
      if d.choices > 0 && rs ≤ d.unfolds then do
        let d1 := { d with unfolds := d.unfolds - rs, choices := d.choices - 1 }
        match ← choose_ M R e env ctx d1 with
        | some w => .ok (w.counted rfl d.choices)
        | none => do
          let d2 := { d1 with choices := d.choices }
          let w ← endWay from_ (.term e env) ctx d2 (← value_ M true (.term e env) ctx d2)
          .ok (w.counted rfl w.d.choices)
      else do endWay from_ (.term e env) ctx d (← value_ M true (.term e env) ctx d)
    | none => do endWay from_ (.term e env) ctx d (← value_ M true (.term e env) ctx d)

/-- A way from its beginning on. Where the code there is `Leave`, all that the maker wrote was cut off again: it's gone through without the code, for what's left of the counters. That such a
way is right needs nothing: the kernel answers. -/
def begin_ (F : Fun_ O) (R : (F : Fun_ O) → Nat → Runner F) : Runner F := fun a ctx c =>
  if h : F.quiet = false ∧ F.B.P.code c.pc = some .leave then do
    let w ← R F.off c.pc a ctx c
    if w.d.pc = c.pc + 1 then .ok ⟨w.d, fun _ => .leave h.2⟩
    else .error s!"at {c.pc} there's `Leave`, and the maker doesn't leave"
  else R F c.pc a ctx c

/-- `run`: the code that gives what's looked at after what becomes of it. `n`: more steps than there can be; `k`: how deep calls go. -/
def run_ (F : Fun_ O) (k : Nat) : Nat → (isNew : Bool) → (from_ : Nat) → Runner F
  | 0, _, _, _, _, _ => .error "too long a way"
  | n + 1, isNew, from_, a, ctx, c =>
    let M := makers F k
    let app := isAnApp F.B a
    -- (what needs a proof in sight is unfolded whole: with little left it's a function of its own)
    if isNew && app && c.hasLittle && F.B.needsAProof F.named c.S a then do endWay from_ a ctx c (← value_ M true a ctx c) else
    let isAnother := match a with
      | .term e _ => ctx.isEmpty && F.whole ≠ some e && F.B.t.isClosed e
      | .slot _ => false
    if isAnother then do endWay from_ a ctx c (← value_ M true a ctx c) else
    match step1 F a ctx c with
    | (s, true) => do
      let w ← run_ F k n (!app) from_ s.at_ s.ctx' s.d
      .ok (w.after s.ok ⟨s.here.1, s.here.2.1⟩)
    | (s, false) =>
      if hs : s.at_ = a ∧ s.ctx' = ctx then do
        have w0 : Walk F.B.E F.named (a.up F.B.t) ctx (c.S.up F.B.t) (a.up F.B.t) ctx (s.d.S.up F.B.t) := by have := s.ok; rw [hs.1, hs.2] at this; exact this
        have h0 : s.d.pc = c.pc ∧ s.d.n = c.n := ⟨s.here.1, s.here.2.1⟩
        let u ← unfold_ M a ctx s.d
        match u with
        | .some a' ctx' d here ok => do
          let w ← run_ F k n (!app) from_ a' ctx' d
          .ok (w.after (w0.trans ok) ⟨here.1.trans h0.1, here.2.trans h0.2⟩)
        | .k a' ctx' d _ ok =>
          if hl : d.left = true then leaveWay F from_ a ctx c d else do
          let w ← run_ F k n (!app) from_ a' ctx' d
          let w' : Way_ F a ctx s.d := w.behind fun hq q => ok hq (by simpa using hl) q
          .ok (w'.after w0 h0)
        | .leaves => do
          let w ← leaveWay F from_ a ctx s.d s.d
          .ok (w.after w0 h0)
        | .none d here ok => do
          let w ← choice_ (begin_ F fun F => run_ F k n true) M from_ a ctx d
          .ok (w.after (w0.trans ok) ⟨here.1.trans h0.1, here.2.trans h0.2⟩)
      else .error "a step that's none"

/-! ## A whole function (`make_function`) -/

/-- What a function's code is held against: `Body`, for the code from `pc` on; how far the code goes, and how many variables it has. -/
structure Function_ (B : Book O) (f pc : Nat) where
  next : Nat
  n : Nat
  ok : Body B.E B.P B.terms B.fns f pc

/-- More than any way can take. -/
def deep : Nat := 6000

def vars0 (n : Nat) : Knows_ := ⟨((List.range n).map Know.var).toArray, [], ((List.range n).map Know.var).toArray⟩

theorem up_vars0 (t : Table) (n : Nat) : (vars0 n).up t = ⟨(List.range n).map .var, [], (List.range n).map .var⟩ := by
  simp [vars0, Knows_.up, Know.up, Function.comp_def]

/-- A term's first `fun`s taken off at once, which takes no parts (`body`, its loop). -/
def offFuns (F : Fun_ O) : Nat → Nat → (e : Nat) → (env : List Nat) → (ctx : List Frame) → (c : Now) → Stepped F (.term e env) ctx c
  | 0, _, e, env, ctx, c => ⟨.term e env, ctx, c, ⟨rfl, rfl, rfl⟩, .none⟩
  | _ + 1, 0, e, env, ctx, c => ⟨.term e env, ctx, c, ⟨rfl, rfl, rfl⟩, .none⟩
  | n + 1, k + 1, e, env, ctx, c =>
    -- (a step of any other kind isn't one that the maker takes there)
    let ok : Bool := match F.B.t.view e, ctx with
      | .lam .., .arg _ :: _ => true
      | .data .., _ => true
      | _, _ => false
    if ok = false then ⟨.term e env, ctx, c, ⟨rfl, rfl, rfl⟩, .none⟩ else
    match hr : step_ F (.term e env) ctx c.S with
    | (S, true, .term e' env', ctx') =>
      let k' := match F.B.t.view e with
        | .lam .. => k
        | _ => k + 1
      let r := offFuns F n k' e' env' ctx' { c with S := S }
      ⟨r.at_, r.ctx', r.d, r.here, Walk.trans (by have := step_ok F (.term e env) ctx c.S; rw [hr] at this; exact this) r.ok⟩
    | _ => ⟨.term e env, ctx, c, ⟨rfl, rfl, rfl⟩, .none⟩

/-- A value's body, its first `lams` `fun`s taken off at once (`body`). -/
def body_ (F : Fun_ O) (v lams : Nat) (ctx : List Frame) (d : Now) : Err (Way_ F (.term v []) ctx d) := do
  let s := offFuns F (v + 1) lams v [] ctx d
  let w ← begin_ F (fun F => run_ F deep deep true) s.at_ s.ctx' s.d
  .ok (w.after s.ok ⟨s.here.1, s.here.2.1⟩)

/-- A constant's function: a definition's value, a recursor's choice, or what the constant gives for all its arguments. -/
def constant_ (F : Fun_ O) (e : Nat) (ctx : List Frame) (d : Now) : Err (Way_ F (.term e []) ctx d) := match hv : F.B.t.view e with
  | .const c ls =>
    let M := makers F deep
    let info := if F.B.hasOp c then none else F.B.info c
    match info with
    | some { kind := .defn .., .. } => match hu : F.B.value c ls with
      | some v => if hc : F.B.t.isClosed v = true then do
          have w : Walk F.B.E F.named ((Eye.term e []).up F.B.t) ctx (d.S.up F.B.t) ((Eye.term v []).up F.B.t) ctx (d.S.up F.B.t) := by
            simp only [Eye.up, view_tm hv]; exact .more .none (.delta (F.B.value_ok hu) (F.B.t.closed F.B.good hc))
          if d.n = 0 then
            if hx : ctx = [] then do
              let o ← closed_ F v [] d
              let r ← endWay d.pc (.term v []) [] d (.set o)
              .ok (r.after (hx ▸ w) ⟨rfl, rfl⟩)
            else .error "arguments for a constant"
          else do
            let r ← body_ F v d.n ctx d
            .ok (r.after w ⟨rfl, rfl⟩)
        else leaveWay F d.pc _ ctx d d
      | none => leaveWay F d.pc _ ctx d d
    | some { kind := .recursor .., .. } => do
      match ← choose_ M (begin_ F fun F => run_ F deep deep true) e [] ctx d with
      | some w => .ok w
      | none => leaveWay F d.pc _ ctx d d
    | _ => do endWay d.pc (.term e []) ctx d (← value_ M true (.term e []) ctx d)
  | _ => .error "no constant"

/-- A function's code against its term. `constTerm`: the number of the constant `c` at the levels `ls`, where its term is one of the table's. -/
def function_ (B : Book O) (f pc : Nat) (constTerm : Nat → Nat → Option Nat) : Err (Function_ B f pc) :=
  match hw : B.whose f with
  | none => .error s!"nobody knows what the function {f} is"
  | some (.inr (e, named, lams)) => do
    let n := named.length + lams
    let F : Fun_ O := { B, named, N := B.P.vars f, whole := if n = 0 then some e else none }
    let ctx := (List.range lams).map fun i => Frame.arg (named.length + i)
    let c : Now := { pc, n, S := vars0 n, parts := PARTS, unfolds := UNFOLDS, choices := CHOICES }
    let w ← body_ F e lams ctx c
    .ok ⟨w.d.pc, w.d.n, .term (B.whose_ok hw) (by
      have q := w.ok rfl
      simp only [F, c, n, ctx, Now.place, Eye.up, up_vars0] at q
      exact q)⟩
  | some (.inl (c, ls, n)) => match constTerm c ls with
    | none => if hl : B.P.code pc = some .leave then .ok ⟨pc + 1, n, .leave hl⟩ else .error s!"the constant of the function {f} has no term"
    | some e =>
      if hv : B.t.view e = .const c ls then do
        let F : Fun_ O := { B, named := [], N := B.P.vars f, whole := none }
        let ctx := (List.range n).map Frame.arg
        let d : Now := { pc, n, S := vars0 n, parts := PARTS, unfolds := UNFOLDS, choices := CHOICES }
        let w ← constant_ F e ctx d
        .ok ⟨w.d.pc, w.d.n, .const (B.whose_ok hw) (by
          have q := w.ok rfl
          simp only [F, d, ctx, Now.place, Eye.up, up_vars0, view_tm hv] at q
          exact q)⟩
      else .error "another constant"

end Rules
