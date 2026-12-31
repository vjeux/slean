import KernelDecide.CheckByValues
/-! # The maker, once more: a function's way, and its choices (`Machine::{run, choose, ends}`)

| here | in the code | as read |
|---|---|---|
| `unfold_` | `engines/slean-kernel/src/rules/make.rs` `Machine::unfold` | `e5300d8c` |
| `shared` | `engines/slean-kernel/src/rules/make.rs` `Machine::unfold_shared` | `a10e7ab8` |
| `endWay`, `leaveWay` | `engines/slean-kernel/src/rules/make.rs` `Machine::ends` | `0aff6703` |
-/
namespace Rules
variable {O : Type} [DecidableEq O]

/-- The code of a whole way: where it goes on in the code behind it, how many variables the function has by then, how much is left. It's right if it's no quiet one. -/
structure Way_ (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) where
  d : Now
  ok : F.quiet = false → Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (a.up F.B.t) ctx (c.place F.B.t)

variable {F : Fun_ O}

/-- The same function where what's written is cut off again. -/
def Fun_.off (F : Fun_ O) : Fun_ O := { F with quiet := true }

/-- The way ends with `Leave`, after all that was written since `from_` was cut off (`ends`): a way that began before comparisons of `K`'s is cut off from its beginning on. -/
def leaveWay (F : Fun_ O) (from_ : Nat) (a : Eye) (ctx : List Frame) (c : Now) (d : Now) : Err (Way_ F a ctx c) :=
  if hq : F.quiet = true then .ok ⟨{ d with pc := from_ + 1, left := false }, fun h => by rw [h] at hq; cases hq⟩
  else if h : F.B.P.code c.pc = some .leave then .ok ⟨{ d with pc := c.pc + 1, left := false }, fun _ => .leave h⟩
  else .error s!"at {c.pc} the kernel has to answer, says the maker"

/-- The way ends with what's in a variable, or with its last call (`ends`). -/
def endWay (from_ : Nat) (a : Eye) (ctx : List Frame) (c : Now) : Last F (a.up F.B.t) ctx c → Err (Way_ F a ctx c)
  | .set o =>
    if hl : o.d.left = true then leaveWay F from_ a ctx c o.d else
    if hq : F.quiet = true then .ok ⟨{ o.d with pc := o.d.pc + 1 }, fun h => by rw [h] at hq; cases hq⟩ else
    if h : F.B.P.code o.d.pc = some (.ret o.x) then .ok ⟨{ o.d with pc := o.d.pc + 1 }, fun h0 => .ret (o.ok ⟨h0, by simpa using hl⟩) h⟩
    else .error s!"at {o.d.pc} the function doesn't end with {o.x}"
  | .fn f xs d _ ok =>
    -- (the call's own variable was counted before it was cut off)
    if hl : d.left = true then leaveWay F from_ a ctx c { d with n := d.n + 1 } else
    if hq : F.quiet = true then .ok ⟨{ d with pc := d.pc + 1, n := d.n + 1 }, fun h => by rw [h] at hq; cases hq⟩ else
    if h : F.B.P.code d.pc = some (.goes f xs) then .ok ⟨{ d with pc := d.pc + 1, n := d.n + 1 }, fun h0 => .goes (ok ⟨h0, by simpa using hl⟩) h⟩
    else .error s!"at {d.pc} the function doesn't end with a call of {f}"
  | .app y xs d _ ok =>
    -- (the call's own variable was counted before it was cut off)
    if hl : d.left = true then leaveWay F from_ a ctx c { d with n := d.n + 1 } else
    if hq : F.quiet = true then .ok ⟨{ d with pc := d.pc + 1, n := d.n + 1 }, fun h => by rw [h] at hq; cases hq⟩ else
    if h : F.B.P.code d.pc = some (.gives y xs) then .ok ⟨{ d with pc := d.pc + 1, n := d.n + 1 }, fun h0 => .gives (ok ⟨h0, by simpa using hl⟩) h⟩
    else .error s!"at {d.pc} the function doesn't end with a call of {y}"

/-- A way after some steps. -/
def Way_.after {a a' : Eye} {ctx ctx' : List Frame} {c d : Now} (w : Way_ F a' ctx' d) (st : Walk F.B.E F.named (a.up F.B.t) ctx (c.S.up F.B.t) (a'.up F.B.t) ctx' (d.S.up F.B.t))
    (here : d.pc = c.pc ∧ d.n = c.n) : Way_ F a ctx c := ⟨w.d, fun h => by
      have m := w.ok h
      have : d.place F.B.t = { pc := c.pc, n := c.n, S := d.S.up F.B.t } := by simp only [Now.place, here.1, here.2]
      rw [this] at m
      exact Code.walk st m⟩

/-- `needs_a_proof` with little left (`has_little`), the numbers of `make.rs`. -/
def PARTS : Nat := 1024
def UNFOLDS : Nat := 200
def CHOICES : Nat := 8
def WAYS : Nat := 1024
def Now.hasLittle (c : Now) : Bool := c.parts < PARTS / 4 || c.unfolds < UNFOLDS / 4 || c.choices = 0

/-- What a slot stands for is put in the variable's place (`unfold_shared`). -/
def shared (F : Fun_ O) (s : Nat) (ctx : List Frame) (c : Now) : Option (Nat × List Nat) := match c.S.vals[s]? with
  | some (.term e env) =>
    let b := F.B.t.bare (e + 1) e
    let isFun := (match F.B.t.view b with | .lam .. => true | _ => false) && (match ctx with | .arg _ :: _ => true | _ => false)
    let isAlone := ctx.all fun | .proj .. => true | .arg s => (match c.S.vals[s]? with | some (.var _) => true | _ => false)
    if isFun || isAlone && !F.B.t.isClosed b then some (e, env) else none
  | _ => none

/-- What `unfold` comes to: something is put in, with what's known then; or `K`'s code goes on; or nothing. -/
inductive Unfolded (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) where
  | none (d : Now) (here : d.pc = c.pc ∧ d.n = c.n) (ok : Walk F.B.E F.named (a.up F.B.t) ctx (c.S.up F.B.t) (a.up F.B.t) ctx (d.S.up F.B.t))
  | some (a' : Eye) (ctx' : List Frame) (d : Now) (here : d.pc = c.pc ∧ d.n = c.n)
      (ok : Walk F.B.E F.named (a.up F.B.t) ctx (c.S.up F.B.t) (a'.up F.B.t) ctx' (d.S.up F.B.t))
  /-- `K`: the comparisons are written, and it goes on behind them. -/
  | k (a' : Eye) (ctx' : List Frame) (d : Now) (mono : c.left = true → d.left = true)
      (ok : F.quiet = false → d.left = false → Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (a'.up F.B.t) ctx' (d.place F.B.t) →
        Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (a.up F.B.t) ctx (c.place F.B.t))
  /-- `K` can't be decided here: the kernel has to answer. -/
  | leaves

def unfold_ (M : Makers F) (a : Eye) (ctx : List Frame) (c : Now) : Err (Unfolded F a ctx c) :=
  let stays : {a : Eye} → Err (Unfolded F a ctx c) := .ok (.none c ⟨rfl, rfl⟩ .none)
  if c.unfolds = 0 then stays else
  -- (nobody comes here with something that's the kernel's to answer already)
  if hc : c.left = true then .error "it goes on after what the kernel has to answer" else
  match a with
  | .slot s => match shared F s ctx c, h : c.S.vals[s]? with
    | some _, some (.term e env) =>
      .ok (.some (.term (F.B.t.bare (e + 1) e) env) ctx { c with unfolds := c.unfolds - 1 } ⟨rfl, rfl⟩
        ((Walk.more .none (.shared (up_get (t := F.B.t) h))).trans (bare_walk F.B.t F.B.E F.named _ ctx (e + 1) e env)))
    | _, _ => stays
  | .term e env => match hv : F.B.t.view e with
    | .const n ls => if F.B.hasOp n then stays else match F.B.info n with
      | none => stays
      | some { kind := .defn _ abbrev_, .. } =>
        if abbrev_ || F.B.oneHasAProof c.S (argsOf ctx).1 then match hu : unfoldDef F.B n ls 1 ctx with
          | some v => .ok (.some (.term v []) ctx { c with unfolds := c.unfolds - 1 } ⟨rfl, rfl⟩ (by
              obtain ⟨h1, h2⟩ := unfoldDef_ok hu
              simp only [Eye.up, view_tm hv]
              exact .more .none (.delta h1 h2)))
          | none => stays
        else stays
      | some { kind := .recursor .., .. } => match hr : F.B.E.recursor n with
        | none => .error "a recursor that isn't one"
        | some r => if hk : r.k = true then match hm : (argsOf ctx).1[r.major]? with
            | none => stays
            | some major => match ruleOfK F n ls r major c with
              | none => if hg : F.B.E.grounded = true then do
                  match ← valuesOfK M n ls r ((argsOf ctx).1.take r.major) c with
                  | none => .ok .leaves
                  | some q =>
                    .ok (.k (.term q.side []) (wayCtx ctx r []) { q.d with unfolds := q.d.unfolds - 1 } (fun h => (hc h).elim) fun hq _ w => by
                      have w' : Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (.term (F.B.t.tm q.side) []) (wayCtx ctx r []) (q.d.place F.B.t) := w
                      simp only [Eye.up, view_tm hv]
                      exact .kv hg hr hk hm (q.is_ hq) q.ru w')
                else .ok .leaves
              | some q =>
                .ok (.k (.term q.side []) (wayCtx ctx r []) { q.d with unfolds := q.d.unfolds - 1 } (fun h => q.same.2.2.trans h) fun _ _ w => by
                  have w' : Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (.term (F.B.t.tm q.side) []) (wayCtx ctx r []) (q.d.place F.B.t) := w
                  have : q.d.place F.B.t = { c.place F.B.t with S := q.d.S.up F.B.t } := by simp only [Now.place, q.same.1, q.same.2.1]
                  rw [this] at w'
                  simp only [Eye.up, view_tm hv]
                  exact .k hr hk hm q.is_ q.ru w')
          else
            have nk : r.k = false := by simpa using hk
            match hq : unfoldRule F n ls r ctx c.S with
            | (S', none) => .ok (.none { c with S := S' } ⟨rfl, rfl⟩ (by have q := unfoldRule_ok (env := env) hv hr nk (ctx := ctx) (S := c.S); rw [hq] at q; exact q))
            | (S', some (side, ctx')) => .ok (.some (.term side []) ctx' { c with S := S', unfolds := c.unfolds - 1 } ⟨rfl, rfl⟩ (by
                have q := unfoldRule_ok (env := env) hv hr nk (ctx := ctx) (S := c.S); rw [hq] at q; exact q))
      | _ => stays
    | _ => stays

/-- The ways of a recursor's rules by the constructors' indexes, as the maker makes them: `none` where it's none of those that it knows. -/
def waysOf (B : Book O) (n ls : Nat) (r : Recursor) : Option (List (Option (Nat × Nat × Nat))) :=
  if r.k || r.rules.isEmpty || r.rules.length > WAYS || r.rules.any (·.2 > WAYS) || (B.info r.of).isNone then none else
  let rec go : List (Nat × Nat) → List (Option (Nat × Nat × Nat)) → Option (List (Option (Nat × Nat × Nat)))
    | [], ways => some ways
    | (d, _) :: rs, ways => match B.info d with
      | some { kind := .ctor ind cidx _ _, .. } => match ways[cidx]? with
        | none => none
        | some (some (d', _)) => if d' = d then go rs ways else none
        | some none => match ruleOf B r n ls d with
          | some (_, nf, side) => if B.isProp ind then none else go rs (ways.set cidx (some (d, nf, side)))
          | none => none
      | _ => none
  go r.rules (List.replicate r.rules.length none)

/-- A walk of the maker's by itself. -/
structure Ways_ (F : Fun_ O) (n ls : Nat) (r : Recursor) (ctx : List Frame) (major x fields : Nat) (S : Knows_) (at_ : List (Nat × Nat × Nat)) (ws : List (Option (Nat × Nat × Nat))) where
  d : Now
  ok : F.quiet = false → ∀ d nf side, some (d, nf, side) ∈ ws → ∀ to n', at_.lookup d = some (to, n') → n' = nf ∧ ∃ top, fields + nf ≤ top ∧ top ≤ F.N ∧
    Rules.Code F.B.E F.B.P F.B.terms F.B.fns F.named F.N (.term (F.B.t.tm side) []) (wayCtx ctx r (fieldSlots (S.up F.B.t) nf))
      { pc := to, n := top, S := ((S.up F.B.t).withFields fields nf).add (.con x d (fieldSlots (S.up F.B.t) nf)) }

theorem up_facts (t : Table) (S : Knows_) : (S.up t).facts = S.facts := rfl

/-- New slots for the fields. -/
def Knows_.withFields (S : Knows_) (x n : Nat) : Knows_ := { S with vals := S.vals ++ ((List.range n).map fun i => Know.var (x + i)).toArray, terms := S.terms ++ ((List.range n).map fun i => Know.var (x + i)).toArray }

theorem up_withFields (t : Table) (S : Knows_) (x n : Nat) : (S.withFields x n).up t = (S.up t).withFields x n := by
  simp [Knows_.up, Knows_.withFields, Slots.withFields, Know.up, Function.comp_def]

def fieldSlots_ (S : Knows_) (n : Nat) : List Nat := (List.range n).map (S.vals.size + ·)

theorem up_fieldSlots (t : Table) (S : Knows_) (n : Nat) : fieldSlots (S.up t) n = fieldSlots_ S n := by simp only [fieldSlots, fieldSlots_, up_size]

end Rules
