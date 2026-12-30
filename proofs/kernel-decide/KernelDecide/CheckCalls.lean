import KernelDecide.CheckSteps
/-! # The maker, once more: values (`Machine::{call, value, now}`)

| here | in the code | as read |
|---|---|---|
| `call_` | `engines/slean-kernel/src/rules/make.rs` `Machine::call` | `7b68a47c` |
| `value_`, `head_`, `tail_` | `engines/slean-kernel/src/rules/make.rs` `Machine::value` | `5f3a90ee` |
| `varsBy` | `engines/slean-kernel/src/rules/make.rs` `Machine::vars` | `750dbfe5` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- A piece of what becomes of it: some arguments, or a field. -/
theorem ctx_args (ctx : List Frame) : ctx = (argsOf ctx).1.map .arg ++ (argsOf ctx).2 := argsOf_eq ctx

theorem argsOf_length : ∀ ctx : List Frame, (argsOf ctx).2.length ≤ ctx.length
  | [] => Nat.le_refl _
  | .proj .. :: _ => Nat.le_refl _
  | .arg _ :: ctx => Nat.le_succ_of_le (argsOf_length ctx)

/-- What a part of the maker's comes to, but for its last instruction if that's a call: it's written as one (`commit`), or as the function's end. -/
inductive Last (F : Fun_ O) (a : Look_) (ctx : List Frame) (c : Now) where
  | set (o : Out F (.value a ctx) c)
  | fn (f : Nat) (xs : List Nat) (d : Now) (mono : c.left = true → d.left = true) (ok : F.Stays d → F.Mk (.fn a ctx f xs) c d)
  | app (y : Nat) (xs : List Nat) (d : Now) (mono : c.left = true → d.left = true) (ok : F.Stays d → F.Mk (.app a ctx y xs) c d)

def Last.commit {a : Look_} {ctx : List Frame} {c : Now} : Last F a ctx c → Res F (.value a ctx) c
  | .set o => .ok o
  | .fn f xs d mono ok => do
    let ⟨h⟩ ← F.puts d (.call d.n f xs)
    .ok ⟨d.n, d.done, mono, fun st => .call (ok st) (h st).1 (h st).2⟩
  | .app y xs d mono ok => do
    let ⟨h⟩ ← F.puts d (.apply d.n y xs)
    .ok ⟨d.n, d.done, mono, fun st => .apply (ok st) (h st).1 (h st).2⟩

def Last.to {a : Look_} {ctx ctx' : List Frame} {c : Now} (l : Last F a ctx c) (h : ctx = ctx') : Last F a ctx' c := h ▸ l

/-- What the constant gives for the first of its arguments, and how many of them (`call`). -/
structure Called_ (F : Fun_ O) (at_ : Eye) (ctx : List Frame) (c : Now) where
  k : Nat
  last : Last F (at_.up F.B.t) (ctx.take k) c

theorem take_args {ctx : List Frame} {k : Nat} (h : k ≤ (argsOf ctx).1.length) : ctx.take k = ((argsOf ctx).1.take k).map .arg := by
  have := split_args h
  have l : (((argsOf ctx).1.take k).map Frame.arg).length = k := by simp; omega
  conv => lhs; rw [this]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem take_two_ : ∀ {as : List Nat} (h : 2 ≤ as.length), (as.take 2).map Frame.arg = [.arg as[0], .arg as[1]]
  | _ :: _ :: _, _ => rfl

theorem take_one_ : ∀ {as : List Nat} (h : 1 ≤ as.length), (as.take 1).map Frame.arg = [.arg as[0]]
  | _ :: _, _ => rfl

theorem take_one {ctx : List Frame} (h : 1 ≤ (argsOf ctx).1.length) : ctx.take 1 = [.arg (argsOf ctx).1[0]] := (take_args h).trans (take_one_ h)
theorem take_two {ctx : List Frame} (h : 2 ≤ (argsOf ctx).1.length) : ctx.take 2 = [.arg (argsOf ctx).1[0], .arg (argsOf ctx).1[1]] := (take_args h).trans (take_two_ h)

/-- The first `k + 1` arguments, the parameters taken off. -/
theorem take_split {ctx : List Frame} {k np : Nat} (h : k + 1 ≤ (argsOf ctx).1.length) :
    ctx.take (k + 1) = ((((argsOf ctx).1.take (k + 1)).take np) ++ (((argsOf ctx).1.take (k + 1)).drop np)).map .arg := by
  rw [take_args h, List.take_append_drop]

/-- `call`. `e`: the constant's own term. -/
def call_ (M : Makers F) (e : Nat) (env : List Nat) (ctx : List Frame) (c : Now) : Err (Called_ F (.term e env) ctx c) :=
  match hv : F.B.t.view e with
  | .const n ls => do
    let as := (argsOf ctx).1
    if F.B.E.zero = some n ∧ ls = F.B.E.noLevels then
      let o ← closed_ F e env c
      .ok ⟨0, .set ⟨o.x, o.d, o.mono, o.ok⟩⟩
    else match F.B.arity n with
    | none => .ok ⟨0, .set (leaves F _ c)⟩
    | some 0 => do
      let o ← closed_ F e env c
      .ok ⟨0, .set ⟨o.x, o.d, o.mono, o.ok⟩⟩
    | some (k + 1) =>
      if hk : as.length < k + 1 then do
        -- (too few arguments: a function that waits for more)
        let os ← varsBy M as c
        match F.B.constFun n ls with
        | none => .error "no function for a constant"
        | some f => match hw : F.B.whose f with
          | some (.inl (n', ls', m)) =>
            if h : n' = n ∧ ls' = ls ∧ m = k + 1 then do
              let ⟨i⟩ ← F.puts os.d (.closure os.d.n f os.xs)
              .ok ⟨as.length, .set ⟨os.d.n, os.d.done, os.mono, fun st => by
                have fn := F.B.whose_ok hw
                simp only [h.1, h.2.1, h.2.2] at fn
                rw [take_args (Nat.le_refl _), List.take_length]
                simp only [Eye.up, view_tm hv]
                exact .few fn hk (os.ok st) (i st).1 (i st).2⟩⟩
            else .error s!"the function {f} is another constant's"
          | _ => .error s!"the function {f} is no constant's"
      else
        have hk : k + 1 ≤ as.length := Nat.le_of_not_lt hk
        match hop : F.B.E.op n with
        | some o =>
          if hl : ls = F.B.E.noLevels then match k, hk with
            | 1, hk => do
              let a := as[0]
              let b := as[1]
              let x ← varNow M a c
              let y ← varNow M b x.d
              let ⟨i⟩ ← F.puts y.d (.op y.d.n o x.x y.x)
              .ok ⟨2, .set ⟨y.d.n, y.d.done, fun h => y.mono (x.mono h), fun st => by
                rw [take_two hk]
                simp only [Eye.up, view_tm hv, hl]
                exact .op hop (.cons (x.ok (st.before y.mono)) (.cons (y.ok st) .nil)) (i st).1 (i st).2⟩⟩
            | _, _ => .error "an operation has two arguments"
          else .ok ⟨0, .set (leaves F _ c)⟩
        | none => match F.B.info n with
          | some { kind := .ctor _ _ p nf, .. } =>
            if hs : F.B.E.succ = some n ∧ ls = F.B.E.noLevels then match k, hk with
              | 0, hk => do
                let x ← varNow M as[0] c
                let ⟨i⟩ ← F.puts x.d (.word x.d.n (.num 1))
                let ⟨j⟩ ← F.puts x.d.done (.op x.d.done.n F.B.E.add x.x x.d.n)
                .ok ⟨1, .set ⟨x.d.done.n, x.d.done.done, x.mono, fun st => by
                  rw [take_one hk]
                  simp only [Eye.up, view_tm hv, hs.2]
                  exact .succ hs.1 (x.ok st) (i st).1 (j st).1 (j st).2⟩⟩
              | _, _ => .error "a successor has one argument"
            else match hc : F.B.E.ctor n with
              | some (t, np, nf') =>
                if h : np = p ∧ np + nf' = k + 1 then do
                  let os ← varsBy M ((as.take (k + 1)).drop np) c
                  let ⟨i⟩ ← F.puts os.d (.con os.d.n n os.xs)
                  .ok ⟨k + 1, .set ⟨os.d.n, os.d.done, os.mono, fun st => by
                    have l : ((argsOf ctx).1.take (k + 1)).length = k + 1 := by rw [List.length_take]; exact Nat.min_eq_left hk
                    rw [take_split (np := np) hk]
                    simp only [Eye.up, view_tm hv]
                    exact .con hc hs (by rw [List.length_take, l]; omega) (by rw [List.length_drop, l]; omega) (os.ok st) (i st).1 (i st).2⟩⟩
                else .error "a constructor with other numbers"
              | none => .error "no such constructor"
          | _ => do
            let os ← varsBy M (as.take (k + 1)) c
            match F.B.constFun n ls with
            | none => .error "no function for a constant"
            | some f => match hw : F.B.whose f with
              | some (.inl (n', ls', m)) =>
                if h : n' = n ∧ ls' = ls ∧ m = k + 1 then do
                  .ok ⟨k + 1, .fn f os.xs os.d os.mono fun st => by
                    have fn := F.B.whose_ok hw
                    simp only [h.1, h.2.1, h.2.2] at fn
                    rw [take_args hk]
                    simp only [Eye.up, view_tm hv]
                    refine .all ?_ (os.ok st)
                    rw [fn]
                    have : ((argsOf ctx).1.take (k + 1)).length = k + 1 := by rw [List.length_take]; exact Nat.min_eq_left hk
                    rw [this]⟩
                else .error s!"the function {f} is another constant's"
              | _ => .error s!"the function {f} is no constant's"
  | _ => .error "no constant"

/-! ## The value of what's looked at -/

/-- The first of what's looked at, without what becomes of it, or with a constant's arguments (`value`, its head). -/
def head_ (M : Makers F) (a : Eye) (ctx : List Frame) (c : Now) : Err (Called_ F a ctx c) := match a with
  | .slot s => do
    let o ← varNow M s c
    .ok ⟨0, .set ⟨o.x, o.d, o.mono, fun st => by simpa [Eye.up] using Rules.Mk.slot (o.ok st)⟩⟩
  | .term e env => match hv : F.B.t.view e with
    | .const .. => call_ M e env ctx c
    | v =>
      if F.B.t.isClosed e ∧ F.whole ≠ some e then do
        let o ← closed_ F e env c
        .ok ⟨0, .set ⟨o.x, o.d, o.mono, o.ok⟩⟩
      else match v with
      | .lam .. => do
        let n := (F.B.t.underFuns (e + 1) e).1
        let l ← lift_ M e n env c
        let ⟨i⟩ ← F.puts l.d (.closure l.d.n l.f l.xs)
        if hn : 0 < n then
          .ok ⟨0, .set ⟨l.d.n, l.d.done, l.mono, fun st => by obtain ⟨inner, ss, h1, h2, h3, m⟩ := l.ok st; exact .lam h1 h2 h3 m hn (i st).1 (i st).2⟩⟩
        else .error "no function"
      | .pi .. => do
        let o ← F.one (w := .value ((Eye.term e env).up F.B.t) []) c (.word c.n .hole) fun h l => Rules.Mk.hole (p := c.place F.B.t) h l
        .ok ⟨0, .set ⟨o.x, o.d, o.mono, o.ok⟩⟩
      | v =>
        if c.parts = 0 ∨ (match v with | .app .. => true | _ => false) = true then do
          let l ← lift_ M e 0 env c
          .ok ⟨0, .fn l.f l.xs l.d l.mono fun st => by obtain ⟨inner, ss, h1, h2, h3, m⟩ := l.ok st; exact .lift h1 h2 h3 m⟩
        else .ok ⟨0, .set (leaves F _ c)⟩

/-- What becomes of it: fields, and calls with all the arguments that come next (`value`, its loop). `did`: what's there with the first frames. -/
def tail_ (M : Makers F) (a : Eye) (c : Now) : (n : Nat) → (did : List Frame) → (left : List Frame) → Last F (a.up F.B.t) did c → Err (Last F (a.up F.B.t) (did ++ left) c)
  | 0, _, _, _ => .error "too much becomes of it"
  | n + 1, did, [], l => .ok (l.to (List.append_nil did).symm)
  | n + 1, did, .proj t i :: left, l => do
    let o ← l.commit
    if hl : o.d.left = true then .ok (.set ⟨0, o.d, o.mono, fun st => by rw [st.2] at hl; cases hl⟩) else do
    let ⟨h⟩ ← F.puts o.d (.proj o.d.n o.x t i)
    let r ← tail_ M a c n (did ++ [.proj t i]) left (.set ⟨o.d.n, o.d.done.fact (.field o.x i t o.d.n), o.mono, fun st => .proj (o.ok st) (h st).1 (h st).2⟩)
    .ok (r.to (by rw [List.append_assoc]; rfl))
  | n + 1, did, .arg s :: left, l => do
    let o ← l.commit
    if hl : o.d.left = true then .ok (.set ⟨0, o.d, o.mono, fun st => by rw [st.2] at hl; cases hl⟩) else do
    let as := (argsOf (.arg s :: left)).1
    let os ← varsBy M as o.d
    let r ← tail_ M a c n (did ++ as.map .arg) (argsOf (.arg s :: left)).2
      (.app o.x os.xs os.d (fun h => os.mono (o.mono h)) fun st => .args (o.ok (st.before os.mono)) (os.ok st))
    .ok (r.to (by rw [List.append_assoc, ← argsOf_eq (.arg s :: left)]))

/-- `value`: the variable with what's looked at after what becomes of it, without another step; its last call not yet written. -/
def value_ (M : Makers F) (a : Eye) (ctx : List Frame) (c : Now) : Err (Last F (a.up F.B.t) ctx c) := do
  let h ← head_ M a ctx c
  let r ← tail_ M a c (ctx.length + 1) (ctx.take h.k) (ctx.drop h.k) h.last
  .ok (r.to (List.take_append_drop _ _))

end Rules
