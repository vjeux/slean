import KernelDecide.CheckDeclared
/-! # The maker, once more: a type's steps, (`comes_to_a_type`)

| here | in the code | as read |
|---|---|---|
| `comesToType` | `engines/slean-kernel/src/rules/kind.rs` `Machine::comes_to_a_type` | `461b9212` |
| `lookThrough` | `engines/slean-kernel/src/rules/kind.rs` `Machine::look_through` | `17041fc6` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

omit [DecidableEq O] in
theorem MSteps.trans {E : World O} {named : List Nat} {a a' a'' : Look_} {c c' c'' : List Frame} {S S' S'' : Slots} (h : MSteps E named a c S a' c' S') (h' : MSteps E named a' c' S' a'' c'' S'') :
    MSteps E named a c S a'' c'' S'' := by
  induction h with
  | none => exact h'
  | more s _ ih => exact .more s (ih h')
  | aside h1 h2 _ _ ih => exact .aside h1 h2 (ih h')
  | through h1 h2 h3 _ _ ih => exact .through h1 h2 h3 (ih h')

omit [DecidableEq O] in
theorem Walk.steps {E : World O} {named : List Nat} {a a' : Look_} {c c' : List Frame} {S S' : Slots} (w : Walk E named a c S a' c' S') : MSteps E named a c S a' c' S' := by
  induction w with
  | none => exact .none
  | more _ h ih => exact ih.trans (.more h .none)

/-- Where some steps lead, for a type (`comes_to_a_type`). -/
structure Leads (F : Fun_ O) (a : Eye) (ctx : List Frame) (S : Knows_) where
  at_ : Eye
  ctx' : List Frame
  /-- (what's known, and how much may still be looked at) -/
  d : Now
  ok : MSteps F.B.E F.named (a.up F.B.t) ctx (S.up F.B.t) (at_.up F.B.t) ctx' (d.S.up F.B.t)

def Leads.then {a : Eye} {ctx : List Frame} {S : Knows_} (l : Leads F a ctx S) (r : Leads F l.at_ l.ctx' l.d.S) : Leads F a ctx S := ⟨r.at_, r.ctx', r.d, l.ok.trans r.ok⟩

/-- One step (`step`). -/
def lstep (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) : Leads F a ctx c.S × Bool :=
  let r := step1 F a ctx c
  (⟨r.1.at_, r.1.ctx', r.1.d, r.1.ok.steps⟩, r.2)

/-- Steps until there's none. -/
def lsteps (F : Fun_ O) (a : Eye) (ctx : List Frame) (S : Knows_) : Nat → Leads F a ctx S → Leads F a ctx S
  | 0, l => l
  | n + 1, l => match lstep F l.at_ l.ctx' l.d with
    | (r, true) => lsteps F a ctx S n (l.then r)
    | (r, false) => l.then r

/-- Where the term of `s` comes to a variable by steps, `s` is that one (`look_through`). The slots afterwards, whatever is looked at. -/
def lookThrough (F : Fun_ O) (s : Nat) (a : Eye) (ctx : List Frame) (c : Now) : Leads F a ctx c.S := match h : c.S.vals[s]? with
  | some (.term e env) =>
    let l := lsteps F (.term e env) [] c.S (c.parts + 1) ⟨.term e env, [], c, .none⟩
    let kept : Leads F a ctx c.S := ⟨a, ctx, l.d, .aside (up_get (t := F.B.t) h) l.ok .none⟩
    match hs : l.at_, hc : l.ctx' with
    | .slot t, [] => match hx : l.d.S.vals[t]? with
      | some (.var x) => ⟨a, ctx, { l.d with S := l.d.S.set s (.var x) }, by
          have ok := l.ok
          rw [hs, hc] at ok
          refine .through (up_get (t := F.B.t) h) ok (up_get hx) ?_
          have := up_set F.B.t l.d.S s (.var x)
          simp only [Know.up] at this
          rw [this]; exact .none⟩
      | _ => kept
    | _, _ => kept
  | _ => ⟨a, ctx, c, .none⟩

/-- How many parts it takes to put a type's definition in. -/
def defnTakes : Nat := 1

/-- What a definition's value is, or a rule's side, in its place: `none` where nothing is put in (`unfold`, as `comes_to_a_type` asks it). -/
def lunfold (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) : Option (Leads F a ctx c.S) := match a with
  | .slot _ => none
  | .term e env => match hv : F.B.t.view e with
    | .const n ls => match F.B.info n with
      | some { kind := .defn .., .. } => match hu : unfoldDef F.B n ls 0 ctx with
        | some v => some ⟨.term v [], ctx, { c with parts := c.parts - defnTakes }, by
            obtain ⟨h1, h2⟩ := unfoldDef_ok hu
            simp only [Eye.up, view_tm hv]
            exact .more (.delta h1 h2) .none⟩
        | none => none
      | some { kind := .recursor .., .. } => match hr : F.B.E.recursor n with
        | some r => if nk : r.k = false then
            if c.unfolds = 0 then none else
            match (argsOf ctx).1[r.major]? with
            | none => none
            | some major =>
              let l := lookThrough F major (.term e env) ctx c
              if hl : l.at_ = .term e env ∧ l.ctx' = ctx then
                match hq : unfoldRule F n ls r ctx l.d.S with
                | (S', some (side, ctx')) => some ⟨.term side [], ctx', { l.d with S := S', unfolds := l.d.unfolds - 1 }, by
                    have q := unfoldRule_ok (env := env) hv hr nk (ctx := ctx) (S := l.d.S)
                    rw [hq] at q
                    have ok := l.ok
                    rw [hl.1, hl.2] at ok
                    exact ok.trans q.steps⟩
                | (_, none) => none
              else none
          else none
        | none => none
      | _ => none
    | _ => none

/-- A slot's term in the slot's place. -/
def lshared (F : Fun_ O) (a : Eye) (ctx : List Frame) (c : Now) : Option (Leads F a ctx c.S) := match a with
  | .slot s => match h : c.S.vals[s]? with
    | some (.term e env) => some ⟨.term e env, ctx, c, .more (.shared (up_get (t := F.B.t) h)) .none⟩
    | _ => none
  | .term .. => none

/-- What a type comes to by steps: the inductive type at its head (`comes_to_a_type`). `first`: no field may be taken on the way. -/
def comesTo (F : Fun_ O) (first : Bool) (a : Eye) (ctx : List Frame) (S : Knows_) : Nat → (l : Leads F a ctx S) → Option (Named_ × Leads F a ctx S)
  | 0, _ => none
  | n + 1, l =>
    let head := match l.at_ with
      | .term e _ => match F.B.t.view e with
        | .const c ls => some (c, ls)
        | _ => none
      | .slot _ => none
    let isType := match head with
      | some (c, _) => match F.B.info c with
        | some { kind := .induct _, .. } => true
        | _ => false
      | none => false
    -- (a name that isn't there ends it)
    if (match head with | some (c, _) => (F.B.info c).isNone | none => false) then none
    else if isType then
      if (argsOf l.ctx').2.isEmpty then head.map fun (c, ls) => (⟨c, ls, (argsOf l.ctx').1⟩, l) else none
    else match lstep F l.at_ l.ctx' l.d with
    | (r, true) => if first && (match r.ctx' with | .proj .. :: _ => true | _ => false) then none else comesTo F first a ctx S n (l.then r)
    | (r, false) =>
      let l := l.then r
      match lshared F l.at_ l.ctx' l.d with
      | some r => comesTo F first a ctx S n (l.then r)
      | none => match lunfold F l.at_ l.ctx' l.d with
        | some r => comesTo F first a ctx S n (l.then r)
        | none => none

/-- That it comes to that type. -/
def Comes_ (F : Fun_ O) (e : Nat) (env : List Nat) (c : Now) (T : Named_) (d : Now) : Prop :=
  Comes F.B.E F.named (.term (F.B.t.tm e) env) (c.S.up F.B.t) ⟨T.c, T.ls, T.args⟩ (d.S.up F.B.t)

def comesToType (F : Fun_ O) (first : Bool) (e : Nat) (env : List Nat) (c : Now) : Option { r : Named_ × Now // Comes_ F e env c r.1 r.2 } :=
  match comesTo F first (.term e env) [] c.S (4 * c.parts + c.unfolds + 8) ⟨.term e env, [], c, .none⟩ with
  | some (T, l) =>
    match ha : l.at_ with
    | .term e' env' =>
      if h : F.B.t.view e' = .const T.c T.ls ∧ l.ctx' = T.args.map .arg then
        some ⟨(T, l.d), ⟨F.B.t.tm e', env', by have ok := l.ok; rw [ha, h.2] at ok; exact ok, by rw [view_tm h.1]; rfl⟩⟩
      else none
    | .slot _ => none
  | none => none

end Rules
