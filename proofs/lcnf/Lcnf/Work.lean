import Lcnf.Memo

/-!
# Working out what the old code has worked out

The old code ends: that's given. So each term that it has worked out on its way has a value, and `work` follows it from there, as far as it
goes: through calls whose code is in the tables, fields, and `cases` on what's known. On its way it learns which terms have values.
-/

namespace Lcnf

/-! ### Terms that are made once -/

instance : Hashable Ss := ⟨Ss.hash⟩

structure St (tb : Tables) where
  /-- Each term and list that was made, so that two equal ones are one object. -/
  terms : Std.HashMap S S := {}
  lists : Std.HashMap Ss Ss := {}
  /-- What's left to be spent. -/
  left : Nat
  /-- What a variable is a copy of: where to look first, nothing hangs on it. -/
  copies : Std.HashMap Var Var := {}
  /-- The variables that are applied somewhere: a local function that isn't needs no look before it's given away. -/
  called : Std.HashSet Var := {}
  /-- Functions that didn't compare, and what was known then (`Index.now`): with more they might. -/
  no : Std.HashMap (S × S) (Nat × Option (Array S)) := {}
  /-- Pairs that were shown on some way through the code, and what of them was shown for every way that knows as much. -/
  once : Std.HashSet (S × S) := {}
  shown : Std.HashMap (S × S) (List (Shown tb)) := {}
  /-- Pairs of which what's known of the two alone isn't enough. -/
  more : Std.HashSet (S × S) := {}
  /-- The functions whose code one is in. -/
  inside : List Glob := []
  /-- Whether the old code's calls stay calls, of functions whose code comes back to them. -/
  shut : Bool := false
  /-- What the variables' types say, which ones stood for a term, and of which one would have had to know it. -/
  looks : Std.HashMap Var Look := {}
  whose : Std.HashMap S (List Var) := {}
  asked : Std.HashSet Var := {}
  /-- The variables whose type is a class. -/
  insts : Std.HashSet Var := {}
  /-- And the constants without arguments that one would have had to know to be there. -/
  wanted : Std.HashSet Glob := {}
  /-- How often something was learned about a constructor. -/
  learned : Nat := 0
  /-- Whether somebody reads along. -/
  loud : Bool := false

abbrev M (tb : Tables) := EStateM String (St tb)
variable {tb : Tables}

def tick : M tb Unit := do
  let st ← get
  if st.left = 0 then throw "too much work"
  modify fun st => { st with left := st.left - 1 }

/-- In the code of `f`. -/
def within {α : Type} (f : Glob) (m : M tb α) : M tb α := do
  let was := (← get).inside
  modify fun st => { st with inside := f :: was }
  let r ← m
  modify fun st => { st with inside := was }
  return r

/-- For somebody who reads along. -/
def say (s : Unit → String) : M tb Unit := do
  if (← get).loud then dbg_trace (s ()); return

/-- One would have to know that `s` is a function. -/
def ask (s : S) : M tb Unit := modify fun st => { st with asked := (st.whose[s]?.getD []).foldl (·.insert ·) st.asked }

/-- Whether `a` and `b` didn't compare before, and nothing was learned since of what's in them. -/
def failed (Γ : Known) (a b : S) : M tb Bool := do
  match (← get).no[(a, b)]? with
  | some (n, some us) => return n = Γ.index.now || us.all fun u => (Γ.index.since[u]?.getD 0) ≤ n
  | some (n, Option.none) => return n = Γ.index.now
  | Option.none => return false

/-- They don't compare, by what's known now. -/
def fails (Γ : Known) (a b : S) : M tb Unit := modify fun st => { st with no := st.no.insert (a, b) (Γ.index.now, Γ.named tb [a, b]) }

/-- For something to be tried: what it gives, or nothing. -/
def attempt {α : Type} (m : M tb α) : M tb (Option α) := do
  let st ← get
  if st.left = 0 then throw "too much work"
  tryCatch (some <$> m) fun e => do
    say fun _ => s!"  no: {e}"
    modify fun s => { s with inside := st.inside }
    return Option.none

/-- The one object for `s`. -/
def keep (s : S) : M tb { t : S // t = s } := do
  match (← modifyGet fun st => (st.terms[s]?, st)) with
  | some t => if h : t = s then return ⟨t, h⟩ else return ⟨s, rfl⟩
  | Option.none => modifyGet fun st => (⟨s, rfl⟩, { st with terms := st.terms.insert s s })

def keepAll (s : Ss) : M tb { t : Ss // t = s } := do
  match (← modifyGet fun st => (st.lists[s]?, st)) with
  | some t => if h : t = s then return ⟨t, h⟩ else return ⟨s, rfl⟩
  | Option.none => modifyGet fun st => (⟨s, rfl⟩, { st with lists := st.lists.insert s s })

/-- A term that is this one, whatever the roots stand for. -/
structure Tm (f : (Nat → T) → T) where
  s : S
  eq : ∀ θ, s.close θ = f θ

/-- An environment that is this one. -/
structure En (f : (Nat → T) → Var → T) where
  σ : Ss
  eq : ∀ θ, σ.env θ = f θ

/-- So many arguments, these. -/
structure Ar (n : Nat) (f : (Nat → T) → Nat → T) where
  as : Ss
  len : as.length = n
  eq : ∀ θ, as.args θ = f θ

def Tm.of (s : S) : Tm fun θ => s.close θ := ⟨s, fun _ => rfl⟩
def Ar.of (as : Ss) : Ar as.length fun θ => as.args θ := ⟨as, rfl, fun _ => rfl⟩

def mkProj (i : Nat) (s : S) : M tb (Tm fun θ => .proj i (s.close θ)) := do
  let ⟨t, h⟩ ← keep (.proj' i s); return ⟨t, fun _ => h ▸ S.close_proj⟩
def mkConst (f : Glob) (as : Ss) : M tb (Tm fun θ => .const f as.length (as.args θ)) := do
  let ⟨t, h⟩ ← keep (.const' f as); return ⟨t, fun _ => h ▸ S.close_const⟩
def mkApp (s : S) (as : Ss) : M tb (Tm fun θ => .app (s.close θ) as.length (as.args θ)) := do
  let ⟨t, h⟩ ← keep (.app' s as); return ⟨t, fun _ => h ▸ S.close_app⟩
def mkEnter (s : S) : M tb (Tm fun θ => .enter (s.close θ)) := do
  let ⟨t, h⟩ ← keep (.enter' s); return ⟨t, fun _ => h ▸ S.close_enter⟩
def mkClo (σ : Ss) (ps : List Var) (b : Code) : M tb (Tm fun θ => .clo (σ.env θ) ps b) := do
  let ⟨t, h⟩ ← keep (.clo' σ ps b); return ⟨t, fun _ => h ▸ S.close_clo⟩
def mkRun (σ : Ss) (c : Code) : M tb (Tm fun θ => .run (σ.env θ) c) := do
  let ⟨t, h⟩ ← keep (.run' σ c); return ⟨t, fun _ => h ▸ S.close_run⟩

/-- `σ` with `x` standing for `s`. -/
def mkSet (σ : Ss) (x : Var) (s : S) : M tb (En fun θ => set (σ.env θ) x (s.close θ)) := do
  if (← get).looks.contains x then
    modify fun st => { st with whose := st.whose.alter s fun l => some (let l := l.getD []; if l.contains x then l else x :: l) }
  let ⟨t, h⟩ ← keepAll (.cons' x s σ); return ⟨t, fun _ => h ▸ Ss.env_cons⟩

/-- `σ` with `x`, which it has already, standing for `u`. -/
def mkAt (x : Var) (u : S) : (σ : Ss) → M tb (En fun θ => set (σ.env θ) x (u.close θ))
  | .nil => mkSet .nil x u
  | .cons d y s r => if e : d.bound = max s.bound r.bound then
      if h : y = x then do
        let ⟨τ, k⟩ ← mkSet r x u
        return ⟨τ, fun θ => by
          rw [k, Ss.env_of e, h]; funext z; unfold set
          by_cases hz : z = x
          · rw [ite_eq_left hz, ite_eq_left hz]
          · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]⟩
      else do
        let ⟨τ, k⟩ ← mkAt x u r
        let ⟨υ, l⟩ ← mkSet τ y s
        return ⟨υ, fun θ => by
          rw [l, k, Ss.env_of e]; funext z; unfold set
          by_cases hz : z = y
          · rw [ite_eq_left hz, ite_eq_right (hz ▸ h), ite_eq_left hz]
          · rw [ite_eq_right hz, ite_eq_right hz]⟩
    else throw "an environment that isn't one"

def mkFirst (s : S) (as : Ss) : M tb (Ar (as.length + 1) fun θ => first (s.close θ) (as.args θ)) := do
  let ⟨t, h⟩ ← keepAll (.cons' 0 s as); return ⟨t, h ▸ Ss.length_cons, fun _ => h ▸ Ss.args_cons⟩

/-- `true` or `false`, as a comparison gives it. -/
def mkTruth (N : Truth) (dec v : Bool) : M tb { u : S // ∀ P, Fair P → ∀ θ, Eqv P (N.term dec v) (u.close θ) } := do
  let ⟨w, hw⟩ ← mkConst (if v then N.yes else N.no) .nil
  have ew : ∀ P, Fair P → ∀ θ, Eqv P (w.close θ) (N.bool v) := fun P f θ => by
    rw [hw]; exact .const f fun i hi => absurd hi (Nat.not_lt_zero i)
  match hd : dec, hi : N.intro with
  | true, some c =>
    let ⟨as0, l0, e0⟩ ← mkFirst .erased .nil
    let ⟨as1, l1, e1⟩ ← mkFirst w as0
    let ⟨as2, l2, e2⟩ ← mkFirst .erased as1
    let ⟨u, hu⟩ ← mkConst c as2
    return ⟨u, fun P f θ => by
      rw [hu, show as2.length = 3 by rw [l2, l1, l0]; rfl]
      unfold Truth.term; rw [hd, hi]
      refine .const f fun i hi => ?_
      rw [e2]
      match i, hi with
      | 0, _ => exact .refl _
      | 1, _ => show Eqv P _ (as1.args θ 0); rw [e1]; exact (ew P f θ).symm
      | 2, _ => show Eqv P _ (as1.args θ 1); rw [e1]; show Eqv P _ (as0.args θ 0); rw [e0]; exact .refl _⟩
  | true, Option.none => return ⟨w, fun P f θ => by unfold Truth.term; rw [hd, hi]; exact (ew P f θ).symm⟩
  | false, _ => return ⟨w, fun P f θ => by unfold Truth.term; rw [hd]; exact (ew P f θ).symm⟩

/-- The term that a variable stands for. -/
def lookup (σ : Ss) (x : Var) : M tb (Tm fun θ => σ.env θ x) := match h : σ.get x with
  | some s => return ⟨s, fun _ => (Ss.get_env h).symm⟩
  | Option.none => throw s!"the variable {x} stands for nothing"

def mkArg (σ : Ss) : (a : Arg) → M tb (Tm fun θ => arg (σ.env θ) a)
  | .var x => do let ⟨s, h⟩ ← lookup σ x; return ⟨s, h⟩
  | .erased => return ⟨.erased, fun _ => rfl⟩

def mkArgs (σ : Ss) : (as : List Arg) → M tb (Ar as.length fun θ => args (σ.env θ) as)
  | [] => return ⟨.nil, rfl, fun _ => by funext i; cases i <;> rfl⟩
  | a :: as => do
    let ⟨s, hs⟩ ← mkArg σ a
    let ⟨ss, len, h⟩ ← mkArgs σ as
    let ⟨t, l, ht⟩ ← mkFirst s ss
    return ⟨t, by rw [l, len]; rfl, fun θ => by
      rw [ht, hs, h]; funext i; cases i <;> rfl⟩

/-- The term of a `let`'s value. -/
def mkVal (σ : Ss) : (v : Val) → M tb (Tm fun θ => val (σ.env θ) v)
  | .lit l => return ⟨.lit l, fun _ => rfl⟩
  | .erased => return ⟨.erased, fun _ => rfl⟩
  | .proj i x => do
    let ⟨s, h⟩ ← lookup σ x
    let ⟨t, e⟩ ← mkProj i s
    return ⟨t, fun θ => by rw [e, h]; rfl⟩
  | .const f as => do
    let ⟨ss, len, h⟩ ← mkArgs σ as
    let ⟨t, e⟩ ← mkConst f ss
    return ⟨t, fun θ => by rw [e, h, len]; rfl⟩
  | .app x as => do
    let ⟨s, hs⟩ ← lookup σ x
    let ⟨ss, len, h⟩ ← mkArgs σ as
    let ⟨t, e⟩ ← mkApp s ss
    return ⟨t, fun θ => by rw [e, h, hs, len]; rfl⟩

/-- `σ` with these variables standing for the arguments. -/
def mkBind : (σ : Ss) → (xs : List Var) → (as : Ss) → M tb (En fun θ => bind (σ.env θ) xs (as.args θ))
  | σ, [], _ => return ⟨σ, fun _ => rfl⟩
  | σ, x :: xs, .cons d _ s r => if e : d.bound = max s.bound r.bound then do
      let ⟨τ, h⟩ ← mkSet σ x s
      let ⟨υ, k⟩ ← mkBind τ xs r
      return ⟨υ, fun θ => by rw [k, h, Ss.args_of e]; rfl⟩
    else throw "a list that isn't one"
  | _, _ :: _, .nil => throw "too few arguments"

/-- `σ` with these variables standing for the fields of `s`, from the `i`th on. -/
def mkFields (s : S) : (σ : Ss) → (i : Nat) → (xs : List Var) → M tb (En fun θ => bind (σ.env θ) xs fun j => .proj (i + j) (s.close θ))
  | σ, _, [] => return ⟨σ, fun _ => rfl⟩
  | σ, i, x :: xs => do
    let ⟨t, h⟩ ← mkProj i s
    let ⟨τ, k⟩ ← mkSet σ x t
    let ⟨υ, l⟩ ← mkFields s τ (i + 1) xs
    return ⟨υ, fun θ => by
      rw [l, k, h]
      show _ = bind (set (σ.env θ) x (.proj (i + 0) (s.close θ))) xs fun j => .proj (i + (j + 1)) (s.close θ)
      congr 1; funext j; congr 1; omega⟩

/-- These arguments, and then those. -/
def mkMore : (as bs : Ss) → M tb (Ar (as.length + bs.length) fun θ => more as.length (as.args θ) (bs.args θ))
  | .nil, bs => return ⟨bs, (Nat.zero_add _).symm, fun _ => by funext i; exact (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | .cons d x s r, bs => if e : d.bound = max s.bound r.bound then do
      let ⟨cs, len, h⟩ ← mkMore r bs
      let ⟨ds, l, k⟩ ← mkFirst s cs
      return ⟨ds, by rw [l, len]; show _ = r.length + 1 + bs.length; omega, fun θ => by
        rw [k, h, Ss.args_of e]; funext i
        cases i with
        | zero => exact (ite_eq_left (Nat.succ_pos _)).symm
        | succ i =>
          show more r.length (r.args θ) (bs.args θ) i = more (r.length + 1) (first (s.close θ) (r.args θ)) (bs.args θ) (i + 1)
          unfold more
          by_cases hi : i < r.length
          · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]; rfl
          · rw [ite_eq_right hi, ite_eq_right (by omega), show i + 1 - (r.length + 1) = i - r.length by omega]⟩
    else throw "a list that isn't one"

/-- The first `n` arguments and the others. -/
structure Parted (n : Nat) (as : Ss) where
  fst : Ss
  snd : Ss
  len : fst.length = n
  all : as.length = n + snd.length
  eq : ∀ θ i, more n (fst.args θ) (snd.args θ) i = as.args θ i

def mkParted : (n : Nat) → (as : Ss) → M tb (Parted n as)
  | 0, as => return ⟨.nil, as, rfl, (Nat.zero_add _).symm, fun _ i => ite_eq_right (Nat.not_lt_zero i)⟩
  | n + 1, .cons d x s r => if e : d.bound = max s.bound r.bound then do
      let ⟨fst, snd, len, all, h⟩ ← mkParted n r
      let ⟨t, l, k⟩ ← mkFirst s fst
      return ⟨t, snd, by rw [l, len], by show r.length + 1 = _; omega, fun θ i => by
        rw [Ss.args_of e, k]
        cases i with
        | zero => exact ite_eq_left (Nat.succ_pos _)
        | succ i =>
          refine Eq.trans ?_ (h θ i)
          unfold more
          by_cases hi : i < n
          · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]; rfl
          · rw [ite_eq_right hi, ite_eq_right (by omega), show i + 1 - (n + 1) = i - n by omega]⟩
    else throw "a list that isn't one"
  | _ + 1, .nil => throw "too few arguments"

/-! ### Local functions, with what their code needs -/

def seeArgs (m : Std.HashSet Var) : List Arg → Std.HashSet Var
  | [] => m
  | .var x :: as => seeArgs (m.insert x) as
  | .erased :: as => seeArgs m as

def Val.vars (m : Std.HashSet Var) : Val → Std.HashSet Var
  | .lit _ | .erased => m
  | .proj _ x => m.insert x
  | .const _ as => seeArgs m as
  | .app x as => seeArgs (m.insert x) as

/-- Every variable that is named in the code, and those of `m`. -/
def Code.vars : Code → Std.HashSet Var → Std.HashSet Var
  | .let_ _ v k, m => k.vars (v.vars m)
  | .func _ _ _ b k, m => k.vars (b.vars m)
  | .jmp j as, m => seeArgs (m.insert j) as
  | .cases _ x alts, m => alts.vars (m.insert x)
  | .ret x, m => m.insert x
  | .unreach, m | .none, m => m
  | .alt _ _ b r, m => r.vars (b.vars m)
  | .rest b, m => b.vars m

section vars
variable {x : Var}

theorem seeArgs_keeps : ∀ {as : List Arg} {m : Std.HashSet Var}, x ∈ m → x ∈ seeArgs m as
  | [], _, h => h
  | .var y :: as, m, h => seeArgs_keeps (as := as) (m := m.insert y) (Std.HashSet.mem_insert.mpr (.inr h))
  | .erased :: as, m, h => seeArgs_keeps (as := as) (m := m) h

theorem seeArgs_sees : ∀ {as : List Arg} {m : Std.HashSet Var}, .var x ∈ as → x ∈ seeArgs m as
  | .var y :: as, _, h => by
    unfold seeArgs
    rcases List.mem_cons.mp h with e | h
    · cases e; exact seeArgs_keeps Std.HashSet.mem_insert_self
    · exact seeArgs_sees h
  | .erased :: as, _, h => by
    unfold seeArgs
    rcases List.mem_cons.mp h with e | h
    · cases e
    · exact seeArgs_sees h

theorem Val.vars_keeps {v : Val} {m : Std.HashSet Var} (h : x ∈ m) : x ∈ v.vars m := by
  cases v with
  | lit | erased => exact h
  | proj => exact Std.HashSet.mem_insert.mpr (.inr h)
  | const => exact seeArgs_keeps h
  | app => exact seeArgs_keeps (Std.HashSet.mem_insert.mpr (.inr h))

theorem Val.vars_sees {v : Val} {m : Std.HashSet Var} (h : v.uses x) : x ∈ v.vars m := by
  cases v with
  | lit | erased => exact h.elim
  | proj i y => cases (h : x = y); exact Std.HashSet.mem_insert_self
  | const => exact seeArgs_sees h
  | app y as =>
    rcases h with h | h
    · cases h; exact seeArgs_keeps Std.HashSet.mem_insert_self
    · exact seeArgs_sees h

theorem Code.vars_keeps {c : Code} : ∀ {m : Std.HashSet Var}, x ∈ m → x ∈ c.vars m := by
  induction c with
  | let_ y v k ih => exact fun h => ih (Val.vars_keeps h)
  | func _ _ _ b k ib ik => exact fun h => ik (ib h)
  | jmp j as => exact fun h => seeArgs_keeps (Std.HashSet.mem_insert.mpr (.inr h))
  | cases _ y alts ih => exact fun h => ih (Std.HashSet.mem_insert.mpr (.inr h))
  | ret y => exact fun h => Std.HashSet.mem_insert.mpr (.inr h)
  | unreach | none => exact fun h => h
  | alt _ _ b r ib ir => exact fun h => ir (ib h)
  | rest b ih => exact fun h => ih h

theorem Code.vars_sees {c : Code} : ∀ {m : Std.HashSet Var}, c.uses x → x ∈ c.vars m := by
  induction c with
  | let_ y v k ih => exact fun h => h.elim (fun h => vars_keeps (c := k) (Val.vars_sees h)) fun h => ih h.2
  | func _ _ _ b k ib ik => exact fun h => h.elim (fun h => vars_keeps (c := k) (ib h.2)) fun h => ik h.2
  | jmp j as => exact fun h => h.elim (fun h => by cases h; exact seeArgs_keeps Std.HashSet.mem_insert_self) seeArgs_sees
  | cases _ y alts ih => exact fun h => h.elim (fun h => by cases h; exact vars_keeps (c := alts) Std.HashSet.mem_insert_self) ih
  | ret y => exact fun h => by cases (h : x = y); exact Std.HashSet.mem_insert_self
  | unreach | none => exact fun h => h.elim
  | alt _ _ b r ib ir => exact fun h => h.elim (fun h => vars_keeps (c := r) (ib h.2)) ir
  | rest b ih => exact ih

end vars

/-- `σ` for these variables alone. -/
def mkPart (m : Std.HashSet Var) : (σ : Ss) → M tb { τ : Ss // ∀ θ x, x ∈ m → τ.env θ x = σ.env θ x }
  | .nil => return ⟨.nil, fun _ _ _ => rfl⟩
  | .cons d y s r => if e : d.bound = max s.bound r.bound then do
      let ⟨τ, h⟩ ← mkPart m r
      if hy : y ∈ m then
        let ⟨υ, k⟩ ← mkSet τ y s
        return ⟨υ, fun θ x hx => by
          rw [k, Ss.env_of e]; unfold set; split
          · rfl
          · exact h θ x hx⟩
      else return ⟨τ, fun θ x hx => by
        have ne : x ≠ y := fun e => hy (e ▸ hx)
        rw [Ss.env_of e, h θ x hx]; exact (ite_eq_right ne).symm⟩
    else throw "an environment that isn't one"

/-- A local function. -/
def mkFn (σ : Ss) (ps : List Var) (b : Code) : M tb { t : S // ∀ P, Fair P → ∀ θ, Eqv P (.clo (σ.env θ) ps b) (t.close θ) } := do
  let ⟨τ, h⟩ ← mkPart (b.vars {}) σ
  let ⟨t, e⟩ ← mkClo τ ps b
  return ⟨t, fun P f θ => by
    rw [e]; refine .clo f fun x _ hx => ?_
    rw [h θ x (Code.vars_sees hx)]; exact .refl _⟩

/-- Code that goes no further. -/
def mkStuck (σ : Ss) (c : Code) : M tb { t : S // ∀ P, Fair P → ∀ θ, Eqv P (.run (σ.env θ) c) (t.close θ) } := do
  let ⟨τ, h⟩ ← mkPart (c.vars {}) σ
  let ⟨t, e⟩ ← mkRun τ c
  return ⟨t, fun P f θ => by
    rw [e]; refine .run f fun x hx => ?_
    rw [h θ x (Code.vars_sees hx)]; exact .refl _⟩

/-! ### Fields -/

variable {tb : Tables} {Γ : Known} {P : Prog} {θ : Nat → T}

/-- The field `i` of `u`, if one sees it. -/
def fieldOf (tb : Tables) (u : S) (i : Nat) :
    Option { v : S // ∀ P, tb.Fit P → ∀ θ, Has P (u.close θ) → Eqv P (.proj i (u.close θ)) (v.close θ) } := match u with
  | .const d c as => if hd : d.bound = as.bound then match hc : tb.ctor[c]? with
      | some (p, k) => if hi : i < k ∧ as.length = p + k then match hn : as.nth (p + i) with
          | some v => some ⟨v, fun P f θ h => by
              rw [S.const_close hd] at h ⊢
              rw [← Ss.nth_args hn]
              exact proj_ctor (f.ctor hc) hi.2 (call_has h) hi.1⟩
          | Option.none => Option.none
        else Option.none
      | Option.none => if hs : tb.succ = some c ∧ as.length = 1 ∧ i = 0 then match hn : as.nth 0 with
          | some v => some ⟨v, fun P f θ h => by
              rw [S.const_close hd, hs.2.1, ← f.succ hs.1] at h ⊢
              obtain ⟨n, h0, h1⟩ := succ_value f h
              rw [Ss.nth_args hn] at h0
              rw [hs.2.2]
              exact (gives_proj.mpr ⟨_, h1, lit_self⟩).same h0⟩
          | Option.none => Option.none
        else Option.none
    else Option.none
  | .lit (.nat (n + 1)) => if hi : i = 0 then some ⟨.lit (.nat n), fun _ _ _ _ => by subst hi; exact proj_nat⟩ else Option.none
  | .erased => some ⟨.erased, fun _ _ _ _ => proj_erased⟩
  | _ => Option.none

/-- The field `i` of `u`. -/
def mkField (tb : Tables) (u : S) (i : Nat) :
    M tb { v : S // ∀ P, tb.Fit P → ∀ θ, Has P (u.close θ) → Eqv P (.proj i (u.close θ)) (v.close θ) } := match fieldOf tb u i with
  | some v => return v
  | Option.none => do
    let ⟨v, h⟩ ← mkProj i u
    return ⟨v, fun _ _ _ _ => h _ ▸ .refl _⟩

/-- `σ` with these variables standing for the fields of `u`, from the `i`th on. -/
def mkFieldsOf (tb : Tables) (u : S) : (σ : Ss) → (i : Nat) → (xs : List Var) → M tb { τ : Ss // ∀ P, tb.Fit P → ∀ θ, Has P (u.close θ) →
    ∀ y, Eqv P (bind (σ.env θ) xs (fun j => .proj (i + j) (u.close θ)) y) (τ.env θ y) }
  | σ, _, [] => return ⟨σ, fun _ _ _ _ _ => .refl _⟩
  | σ, i, x :: xs => do
    let ⟨v, hv⟩ ← mkField tb u i
    let ⟨τ, hτ⟩ ← mkSet σ x v
    let ⟨υ, h⟩ ← mkFieldsOf tb u τ (i + 1) xs
    return ⟨υ, fun P f θ hu y => by
      refine Eqv.trans ?_ (h P f θ hu y)
      rw [hτ]
      show Eqv P (bind (set (σ.env θ) x (.proj (i + 0) (u.close θ))) xs (fun j => .proj (i + (j + 1)) (u.close θ)) y) _
      refine bind_rel (R := Eqv P) (fun j _ => ?_) fun _ => set_rel (hv P f θ hu) fun _ => .refl _
      rw [show i + (j + 1) = i + 1 + j by omega]; exact .refl _⟩

/-- Fields from the `i`th on, `k` of them. -/
def mkProjs (u : S) (i : Nat) : (k : Nat) → M tb { as : Ss // as.length = k ∧ ∀ θ j, j < k → as.args θ j = .proj (i + j) (u.close θ) }
  | 0 => return ⟨.nil, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => do
    let ⟨as, len, h⟩ ← mkProjs u (i + 1) k
    let ⟨t, ht⟩ ← mkProj i u
    let ⟨bs, l, e⟩ ← mkFirst t as
    return ⟨bs, by rw [l, len], fun θ j hj => by
      rw [e]
      cases j with
      | zero => exact ht θ
      | succ j => exact (h θ j (by omega)).trans (by rw [show i + 1 + j = i + (j + 1) by omega])⟩

def mkErased (as : Ss) : (p : Nat) → M tb { bs : Ss // bs.length = p + as.length ∧ ∀ θ i, bs.args θ i = more p (fun _ => .erased) (as.args θ) i }
  | 0 => return ⟨as, (Nat.zero_add _).symm, fun _ i => (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | p + 1 => do
    let ⟨bs, len, h⟩ ← mkErased as p
    let ⟨cs, l, e⟩ ← mkFirst .erased bs
    return ⟨cs, by rw [l, len]; omega, fun θ i => by
      rw [e]
      cases i with
      | zero => exact (ite_eq_left (Nat.succ_pos _)).symm
      | succ i =>
        refine (h θ i).trans ?_
        unfold more
        by_cases hi : i < p
        · rw [ite_eq_left hi, ite_eq_left (Nat.succ_lt_succ hi)]
        · rw [ite_eq_right hi, ite_eq_right (by omega), show i + 1 - (p + 1) = i - p by omega]⟩

/-- What `c` made, as that constructor with its fields. -/
def mkEta (tb : Tables) (u : S) (c : Glob) : M tb (Option { v : S // ∀ P, tb.Fit P → ∀ θ, Is P (u.close θ) c → Eqv P (u.close θ) (v.close θ) }) :=
  match hc : tb.ctor[c]? with
  | some (p, k) => do
    let ⟨as, len, h⟩ ← mkProjs u 0 k
    let ⟨bs, l, h'⟩ ← mkErased as p
    let ⟨t, ht⟩ ← mkConst c bs
    return some ⟨t, fun P f θ is => by
      refine (ctor_eta f.nats (f.ctor hc) is (ps := fun _ => .erased) fun _ _ => has_erased).trans ?_
      rw [ht, l, len]
      refine .const f.fair fun i hi => ?_
      rw [h']
      unfold more
      split
      · exact .refl _
      · next e => rw [h θ _ (by omega), Nat.zero_add]; exact .refl _⟩
  | Option.none => if hz : tb.zero = some c then
      return some ⟨.lit (.nat 0), fun P f θ is => Is.zero f.nats (f.zero hz ▸ is) f.diff⟩
    else return Option.none

end Lcnf
