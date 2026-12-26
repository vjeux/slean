import Lcnf.Rules

/-!
# Terms with places for what isn't known

`S` is a term as the comparison has it: `root r` stands for something that isn't known, a parameter. `S.close θ` is the term that it is where
`θ` says what the roots are.
-/

namespace Lcnf

/-- What a node keeps beside its parts, so that nobody has to go through them: a hash, and a number that all its roots are below. (A node whose
number is wrong means nothing. Nothing hangs on the rest.) -/
structure Data where
  hash : UInt64
  bound : Nat
  /-- Whether some of its parts is code that couldn't be worked out to the end when the node was made. -/
  loose : Bool
  deriving DecidableEq, Repr, Inhabited

mutual
inductive S where
  | root (r : Nat)
  | lit (l : Lit)
  | erased
  | proj (d : Data) (i : Nat) (s : S)
  | const (d : Data) (f : Glob) (as : Ss)
  | app (d : Data) (s : S) (as : Ss)
  | enter (d : Data) (s : S)
  | clo (d : Data) (σ : Ss) (ps : List Var) (b : Code)
  | run (d : Data) (σ : Ss) (c : Code)
/-- Arguments, or what variables stand for, the last one bound first. -/
inductive Ss where
  | nil
  | cons (d : Data) (x : Var) (s : S) (rest : Ss)
end

instance : Inhabited S := ⟨.erased⟩
instance : Inhabited Ss := ⟨.nil⟩

mutual
/-- Two terms are seen to be one where they are one object. -/
def S.eq (a b : S) : Decidable (a = b) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
  match a with
  | .root r => match b with
    | .root s => decidable_of_iff (r = s) ⟨congrArg _, S.root.inj⟩
    | .lit _ | .erased | .proj .. | .const .. | .app .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .lit r => match b with
    | .lit s => decidable_of_iff (r = s) ⟨congrArg _, S.lit.inj⟩
    | .root _ | .erased | .proj .. | .const .. | .app .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .erased => match b with
    | .erased => .isTrue rfl
    | .root _ | .lit _ | .proj .. | .const .. | .app .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .proj d i s => match b with
    | .proj e j t => if h : d = e ∧ i = j then match S.eq s t with
        | .isTrue k => .isTrue (by rw [h.1, h.2, k])
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
    | .root _ | .lit _ | .erased | .const .. | .app .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .const d f s => match b with
    | .const e g t => if h : d = e ∧ f = g then match Ss.eq s t with
        | .isTrue k => .isTrue (by rw [h.1, h.2, k])
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
    | .root _ | .lit _ | .erased | .proj .. | .app .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .app d s as => match b with
    | .app e t bs => if h : d = e then match S.eq s t with
        | .isTrue k => match Ss.eq as bs with
          | .isTrue k' => .isTrue (by rw [h, k, k'])
          | .isFalse k' => .isFalse fun e => by cases e; exact k' rfl
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h rfl
    | .root _ | .lit _ | .erased | .proj .. | .const .. | .enter .. | .clo .. | .run .. => .isFalse nofun
  | .enter d s => match b with
    | .enter e t => if h : d = e then match S.eq s t with
        | .isTrue k => .isTrue (by rw [h, k])
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h rfl
    | .root _ | .lit _ | .erased | .proj .. | .const .. | .app .. | .clo .. | .run .. => .isFalse nofun
  | .clo d s ps b' => match b with
    | .clo e t qs c => if h : d = e then match Ss.eq s t with
        | .isTrue k => if h' : ps = qs then
            match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) b' c fun _ => decEq b' c with
            | .isTrue k' => .isTrue (by rw [h, k, h', k'])
            | .isFalse k' => .isFalse fun e => by cases e; exact k' rfl
          else .isFalse fun e => by cases e; exact h' rfl
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h rfl
    | .root _ | .lit _ | .erased | .proj .. | .const .. | .app .. | .enter .. | .run .. => .isFalse nofun
  | .run d s b' => match b with
    | .run e t c => if h : d = e then match Ss.eq s t with
        | .isTrue k => match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) b' c fun _ => decEq b' c with
          | .isTrue k' => .isTrue (by rw [h, k, k'])
          | .isFalse k' => .isFalse fun e => by cases e; exact k' rfl
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h rfl
    | .root _ | .lit _ | .erased | .proj .. | .const .. | .app .. | .enter .. | .clo .. => .isFalse nofun
def Ss.eq (a b : Ss) : Decidable (a = b) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
  match a with
  | .nil => match b with
    | .nil => .isTrue rfl
    | .cons .. => .isFalse nofun
  | .cons d x s r => match b with
    | .cons e y t q => if h : d = e ∧ x = y then match S.eq s t with
        | .isTrue k => match Ss.eq r q with
          | .isTrue k' => .isTrue (by rw [h.1, h.2, k, k'])
          | .isFalse k' => .isFalse fun e => by cases e; exact k' rfl
        | .isFalse k => .isFalse fun e => by cases e; exact k rfl
      else .isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
    | .nil => .isFalse nofun
end

instance : DecidableEq S := S.eq
instance : DecidableEq Ss := Ss.eq

def S.bound : S → Nat
  | .root r => r + 1
  | .lit _ | .erased => 0
  | .proj d .. | .const d .. | .app d .. | .enter d .. | .clo d .. | .run d .. => d.bound

def Ss.bound : Ss → Nat
  | .nil => 0
  | .cons d .. => d.bound

def Ss.length : Ss → Nat
  | .nil => 0
  | .cons _ _ _ r => r.length + 1

/-- `t`, and then these. -/
def first (t : T) (as : Nat → T) : Nat → T
  | 0 => t
  | i + 1 => as i

mutual
def S.close (θ : Nat → T) : S → T
  | .root r => θ r
  | .lit l => .lit l
  | .erased => .erased
  | .proj d i s => if d.bound = s.bound then .proj i (s.close θ) else .none
  | .const d f as => if d.bound = as.bound then .const f as.length (as.args θ) else .none
  | .app d s as => if d.bound = max s.bound as.bound then .app (s.close θ) as.length (as.args θ) else .none
  | .enter d s => if d.bound = s.bound then .enter (s.close θ) else .none
  | .clo d σ ps b => if d.bound = σ.bound then .clo (σ.env θ) ps b else .none
  | .run d σ c => if d.bound = σ.bound then .run (σ.env θ) c else .none
def Ss.args (θ : Nat → T) : Ss → Nat → T
  | .nil => fun _ => .none
  | .cons d _ s r => if d.bound = max s.bound r.bound then first (s.close θ) (r.args θ) else fun _ => .none
def Ss.env (θ : Nat → T) : Ss → Var → T
  | .nil => nowhere
  | .cons d x s r => if d.bound = max s.bound r.bound then set (r.env θ) x (s.close θ) else nowhere
end

mutual
/-- A term doesn't change with roots that aren't in it. -/
theorem S.close_eq {θ η : Nat → T} {m : Nat} (h : ∀ r, r < m → θ r = η r) : ∀ s : S, s.bound ≤ m → s.close θ = s.close η
  | .root r, hb => h r hb
  | .lit _, _ => rfl
  | .erased, _ => rfl
  | .proj d i s, hb => by
    unfold S.close; split
    · next e => rw [S.close_eq h s (e ▸ hb)]
    · rfl
  | .const d f as, hb => by
    unfold S.close; split
    · next e => rw [Ss.args_eq h as (e ▸ hb)]
    · rfl
  | .app d s as, hb => by
    unfold S.close; split
    · next e =>
      have hb : max s.bound as.bound ≤ m := e ▸ hb
      rw [S.close_eq h s (by omega), Ss.args_eq h as (by omega)]
    · rfl
  | .enter d s, hb => by
    unfold S.close; split
    · next e => rw [S.close_eq h s (e ▸ hb)]
    · rfl
  | .clo d σ ps b, hb => by
    unfold S.close; split
    · next e => rw [Ss.env_eq h σ (e ▸ hb)]
    · rfl
  | .run d σ c, hb => by
    unfold S.close; split
    · next e => rw [Ss.env_eq h σ (e ▸ hb)]
    · rfl
theorem Ss.args_eq {θ η : Nat → T} {m : Nat} (h : ∀ r, r < m → θ r = η r) : ∀ s : Ss, s.bound ≤ m → s.args θ = s.args η
  | .nil, _ => rfl
  | .cons d x s r, hb => by
    unfold Ss.args; split
    · next e =>
      have hb : max s.bound r.bound ≤ m := e ▸ hb
      rw [S.close_eq h s (by omega), Ss.args_eq h r (by omega)]
    · rfl
theorem Ss.env_eq {θ η : Nat → T} {m : Nat} (h : ∀ r, r < m → θ r = η r) : ∀ s : Ss, s.bound ≤ m → s.env θ = s.env η
  | .nil, _ => rfl
  | .cons d x s r, hb => by
    unfold Ss.env; split
    · next e =>
      have hb : max s.bound r.bound ≤ m := e ▸ hb
      rw [S.close_eq h s (by omega), Ss.env_eq h r (by omega)]
    · rfl
end

/-- What a piece of code begins with, for somebody to read. -/
def Code.word : Code → String
  | .let_ x .. => s!"let {x}"
  | .func _ x .. => s!"fun {x}"
  | .jmp j _ => s!"jmp {j}"
  | .cases _ x _ => s!"cases {x}"
  | .ret x => s!"ret {x}"
  | .unreach => "unreach"
  | .alt .. | .rest _ | .none => "alternatives"

/-! ### Making terms -/

def S.hash : S → UInt64
  | .root r => mixHash 3 r.toUInt64
  | .lit l => mixHash 5 (Hashable.hash l)
  | .erased => 7
  | .proj d .. | .const d .. | .app d .. | .enter d .. | .clo d .. | .run d .. => d.hash

def Ss.hash : Ss → UInt64
  | .nil => 11
  | .cons d .. => d.hash

instance : Hashable S := ⟨S.hash⟩

def S.loose : S → Bool
  | .proj d .. | .const d .. | .app d .. | .enter d .. => d.loose
  | .run .. => true
  | _ => false
def Ss.loose : Ss → Bool
  | .nil => false
  | .cons d .. => d.loose

/-- (Not all of the code: two of one place nearly always are one.) -/
def Code.tag : Code → UInt64
  | .let_ x .. => mixHash 1 x.toUInt64
  | .func _ x .. => mixHash 2 x.toUInt64
  | .jmp j _ => mixHash 3 j.toUInt64
  | .cases _ x _ => mixHash 4 x.toUInt64
  | .ret x => mixHash 5 x.toUInt64
  | .unreach => 6
  | .alt c .. => mixHash 7 c.toUInt64
  | .rest _ => 8
  | .none => 9

def S.proj' (i : Nat) (s : S) : S := .proj ⟨mixHash 13 (mixHash i.toUInt64 s.hash), s.bound, s.loose⟩ i s
def S.const' (f : Glob) (as : Ss) : S := .const ⟨mixHash 17 (mixHash f.toUInt64 as.hash), as.bound, as.loose⟩ f as
def S.app' (s : S) (as : Ss) : S := .app ⟨mixHash 19 (mixHash s.hash as.hash), max s.bound as.bound, s.loose || as.loose⟩ s as
def S.enter' (s : S) : S := .enter ⟨mixHash 23 s.hash, s.bound, s.loose⟩ s
def S.clo' (σ : Ss) (ps : List Var) (b : Code) : S := .clo ⟨mixHash 29 (mixHash σ.hash b.tag), σ.bound, false⟩ σ ps b
def S.run' (σ : Ss) (c : Code) : S := .run ⟨mixHash 31 (mixHash σ.hash c.tag), σ.bound, true⟩ σ c
def Ss.cons' (x : Var) (s : S) (r : Ss) : Ss := .cons ⟨mixHash x.toUInt64 (mixHash s.hash r.hash), max s.bound r.bound, s.loose || r.loose⟩ x s r

variable {θ : Nat → T}

@[simp] theorem S.close_proj {i s} : (S.proj' i s).close θ = .proj i (s.close θ) :=
  (ite_eq_left rfl : (if s.bound = s.bound then T.proj i (s.close θ) else .none) = _)
@[simp] theorem S.close_const {f as} : (S.const' f as).close θ = .const f as.length (as.args θ) :=
  (ite_eq_left rfl : (if as.bound = as.bound then T.const f as.length (as.args θ) else .none) = _)
@[simp] theorem S.close_app {s as} : (S.app' s as).close θ = .app (s.close θ) as.length (as.args θ) :=
  (ite_eq_left rfl : (if max s.bound as.bound = max s.bound as.bound then T.app (s.close θ) as.length (as.args θ) else .none) = _)
@[simp] theorem S.close_enter {s} : (S.enter' s).close θ = .enter (s.close θ) :=
  (ite_eq_left rfl : (if s.bound = s.bound then T.enter (s.close θ) else .none) = _)
@[simp] theorem S.close_clo {σ ps b} : (S.clo' σ ps b).close θ = .clo (σ.env θ) ps b :=
  (ite_eq_left rfl : (if σ.bound = σ.bound then T.clo (σ.env θ) ps b else .none) = _)
@[simp] theorem S.close_run {σ c} : (S.run' σ c).close θ = .run (σ.env θ) c :=
  (ite_eq_left rfl : (if σ.bound = σ.bound then T.run (σ.env θ) c else .none) = _)
theorem Ss.env_of {d x s r} (e : d.bound = max s.bound r.bound) : (Ss.cons d x s r).env θ = set (r.env θ) x (s.close θ) :=
  (ite_eq_left e : (if d.bound = max s.bound r.bound then set (r.env θ) x (s.close θ) else nowhere) = _)
theorem Ss.args_of {d x s r} (e : d.bound = max s.bound r.bound) : (Ss.cons d x s r).args θ = first (s.close θ) (r.args θ) :=
  (ite_eq_left e : (if d.bound = max s.bound r.bound then first (s.close θ) (r.args θ) else fun _ => .none) = _)
@[simp] theorem Ss.env_cons {x s r} : (Ss.cons' x s r).env θ = set (r.env θ) x (s.close θ) := Ss.env_of rfl
@[simp] theorem Ss.length_cons {x s r} : (Ss.cons' x s r).length = r.length + 1 := rfl
theorem Ss.args_cons {x s r} : (Ss.cons' x s r).args θ = first (s.close θ) (r.args θ) := Ss.args_of rfl

/-- What the variable `x` stands for. -/
def Ss.get (x : Var) : Ss → Option S
  | .nil => Option.none
  | .cons d y s r => if d.bound = max s.bound r.bound then if x = y then some s else r.get x else Option.none

theorem Ss.get_env {x s} : ∀ {σ : Ss}, σ.get x = some s → σ.env θ x = s.close θ
  | .nil, h => by cases h
  | .cons d y t r, h => by
    unfold Ss.get at h
    split at h
    · next e =>
      rw [Ss.env_of e]
      unfold set
      split at h
      · next e' => cases h; exact ite_eq_left e'
      · next e' => rw [ite_eq_right e']; exact Ss.get_env h
    · cases h

def argS (σ : Ss) : Arg → Option S
  | .var x => σ.get x
  | .erased => some .erased

def argsS (σ : Ss) : List Arg → Option Ss
  | [] => some .nil
  | a :: as => do return .cons' 0 (← argS σ a) (← argsS σ as)

theorem argS_close {σ a s} (h : argS σ a = some s) : arg (σ.env θ) a = s.close θ := by
  cases a with
  | var x => exact Ss.get_env h
  | erased => cases h; rfl

theorem argsS_close {σ : Ss} : ∀ {as ss}, argsS σ as = some ss → ss.length = as.length ∧ ss.args θ = args (σ.env θ) as
  | [], _, h => by cases h; exact ⟨rfl, by funext i; cases i <;> rfl⟩
  | a :: as, ss, h => by
    unfold argsS at h
    cases ha : argS σ a with
    | none => rw [ha] at h; cases h
    | some s =>
      cases has : argsS σ as with
      | none => rw [ha, has] at h; cases h
      | some r =>
        rw [ha, has] at h; cases h
        have ⟨len, e⟩ := argsS_close has
        refine ⟨congrArg (· + 1) len, ?_⟩
        rw [Ss.args_cons]
        funext i
        cases i with
        | zero => exact (argS_close ha).symm
        | succ i => exact congrFun e i

/-- The term of a `let`'s value. -/
def valS (σ : Ss) : Val → Option S
  | .lit l => some (.lit l)
  | .erased => some .erased
  | .proj i x => (σ.get x).map (.proj' i)
  | .const f as => (argsS σ as).map (.const' f)
  | .app x as => do return .app' (← σ.get x) (← argsS σ as)

theorem valS_close {σ v s} (h : valS σ v = some s) : val (σ.env θ) v = s.close θ := by
  cases v with
  | lit l => cases h; rfl
  | erased => cases h; rfl
  | proj i x =>
    change (σ.get x).map (.proj' i) = some s at h
    cases hx : σ.get x with
    | none => rw [hx] at h; cases h
    | some t => rw [hx] at h; cases h; rw [S.close_proj, ← Ss.get_env hx]; rfl
  | const f as =>
    change (argsS σ as).map (.const' f) = some s at h
    cases hs : argsS σ as with
    | none => rw [hs] at h; cases h
    | some ss =>
      rw [hs] at h; cases h
      have ⟨len, e⟩ := argsS_close (θ := θ) hs
      rw [S.close_const, len, e]; rfl
  | app x as =>
    change (do return S.app' (← σ.get x) (← argsS σ as)) = some s at h
    cases hx : σ.get x with
    | none => rw [hx] at h; cases h
    | some t => cases hs : argsS σ as with
      | none => rw [hx, hs] at h; cases h
      | some ss =>
        rw [hx, hs] at h; cases h
        have ⟨len, e⟩ := argsS_close (θ := θ) hs
        rw [S.close_app, len, e, ← Ss.get_env hx]; rfl

/-- `σ` with these variables standing for these terms; none where there are fewer terms. -/
def bindS (σ : Ss) : List Var → Ss → Option Ss
  | [], _ => some σ
  | _ :: _, .nil => Option.none
  | x :: xs, .cons d _ s r => if d.bound = max s.bound r.bound then bindS (.cons' x s σ) xs r else Option.none

theorem bindS_env : ∀ {xs : List Var} {σ as τ}, bindS σ xs as = some τ → τ.env θ = bind (σ.env θ) xs (as.args θ)
  | [], _, as, _, h => by cases as <;> (cases h; rfl)
  | _ :: _, _, .nil, _, h => by cases h
  | x :: xs, σ, .cons d y s r, τ, h => by
    unfold bindS at h
    split at h
    · next e =>
      rw [bindS_env h, Ss.env_cons, Ss.args_of e]; rfl
    · cases h

/-- `σ` with these variables standing for the fields of `s` from the `i`th on. -/
def fieldsS (σ : Ss) (s : S) (i : Nat) : List Var → Ss
  | [] => σ
  | x :: xs => fieldsS (.cons' x (.proj' i s) σ) s (i + 1) xs

theorem fieldsS_env : ∀ {xs : List Var} {σ : Ss} {s i}, (fieldsS σ s i xs).env θ = bind (σ.env θ) xs fun j => .proj (i + j) (s.close θ)
  | [], _, _, _ => rfl
  | x :: xs, σ, s, i => by
    unfold fieldsS
    rw [fieldsS_env, Ss.env_cons, S.close_proj]
    show _ = bind (set (σ.env θ) x (.proj (i + 0) (s.close θ))) xs fun j => .proj (i + (j + 1)) (s.close θ)
    congr 1
    funext j; congr 1; omega

mutual
/-- A term for somebody to read, so many levels of it. -/
def S.show : Nat → S → String
  | 0, _ => "…"
  | n + 1, s => match s with
    | .root r => s!"#{r}"
    | .lit (.nat n) => s!"{n}"
    | .lit (.str s) => s!"{repr s}"
    | .lit (.num t n) => s!"{n}:{t}"
    | .erased => "◾"
    | .proj _ i s => s!"{s.show n}.{i}"
    | .const _ f as => s!"c{f}({as.showArgs n})"
    | .app _ s as => s!"{s.show n}({as.showArgs n})"
    | .enter _ s => s!"{s.show n}()"
    | .clo _ σ ps b => s!"fun{ps}[{σ.showEnv n}]{b.word}"
    | .run _ σ c => s!"run[{σ.showEnv n}]{c.word}"
def Ss.showArgs : Nat → Ss → String
  | 0, _ => "…"
  | n + 1, as => match as with
    | .nil => ""
    | .cons _ _ s .nil => s.show n
    | .cons _ _ s r => s!"{s.show n}, {r.showArgs n}"
def Ss.showEnv : Nat → Ss → String
  | 0, _ => "…"
  | n + 1, as => match as with
    | .nil => ""
    | .cons _ x s r => s!"{x}:={s.show n} {r.showEnv n}"
end

end Lcnf
