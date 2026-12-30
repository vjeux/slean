import KernelDecide.CheckTypes
/-! # The maker, once more: one term, and two proofs (`kind.rs`: `is_one`, `are_proofs_of_one`, `is_that`)

| here | in the code | as read |
|---|---|---|
| `isOne` | `engines/slean-kernel/src/rules/kind.rs` `Machine::is_one` | `63147d76` |
| `areProofs` | `engines/slean-kernel/src/rules/kind.rs` `Machine::are_proofs_of_one` | `7fb882cb` |
| `areSame` | `engines/slean-kernel/src/rules/kind.rs` `Machine::is_that` | `31da8810` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- So many parts were looked at: `none` where there aren't as many. -/
def Now.takes (c : Now) (k : Nat) : Option Now := if k ≤ c.parts then some { c with parts := c.parts - k } else none

/-- Another place where nothing but what's known, and how much may be looked at, is something else. -/
def Now.Same (d c : Now) : Prop := d.pc = c.pc ∧ d.n = c.n ∧ d.left = c.left

instance {d c : Now} : Decidable (d.Same c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem takes_S {c d : Now} {k : Nat} (h : c.takes k = some d) : d.S = c.S ∧ d.Same c := by
  unfold Now.takes at h; split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

theorem Now.Same.trans {a b c : Now} (h : a.Same b) (h' : b.Same c) : a.Same c := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

/-- Whether two are one term (`is_one`), and the parts that are left then: the last argument first, as the maker has them. `n`: no more calls than there are parts. -/
def isOne (F : Fun_ O) (S : Knows_) : Nat → (a b : Know) → Nat → Nat × Option (PLift (IsOne F.named (S.up F.B.t) (a.up F.B.t) (b.up F.B.t)))
  | 0, _, _, p => (p, none)
  | _ + 1, _, _, 0 => (0, none)
  | n + 1, a, b, p + 1 => match ha : stands F S a, hb : stands F S b with
    | some (.inr x), some (.inr y) => if h : x = y then (p, some ⟨.var (standsFor_ok ha) (h ▸ standsFor_ok hb)⟩) else (p, none)
    | some (.inl (e, env)), some (.inl (f, env')) =>
      if h : e = f ∧ (env = env' ∨ F.B.t.isClosed e = true) then
        (p, some ⟨.same (standsFor_ok ha) (h.1 ▸ standsFor_ok hb) (h.2.imp id fun h => F.B.t.closed F.B.good h)⟩)
      else match hv : F.B.t.view e, hw : F.B.t.view f with
        | .app g x, .app g' y => match isOne F S n (.term x env) (.term y env') p with
          | (p, some ⟨h2⟩) => match isOne F S n (.term g env) (.term g' env') p with
            | (p, some ⟨h1⟩) => (p, some ⟨by
                have qa := standsFor_ok ha
                have qb := standsFor_ok hb
                simp only [upIt, view_tm hv, view_tm hw] at qa qb
                exact .app qa qb h1 h2⟩)
            | (p, none) => (p, none)
          | (p, none) => (p, none)
        | .data m x, .data m' y => if hm : m = m' then match isOne F S n (.term x env) (.term y env') p with
            | (p, some ⟨h⟩) => (p, some ⟨by
                have qa := standsFor_ok ha
                have qb := standsFor_ok hb
                simp only [upIt, view_tm hv, view_tm hw] at qa qb
                exact .data qa (hm ▸ qb) h⟩)
            | (p, none) => (p, none)
          else (p, none)
        | .proj s i x, .proj s' i' y => if hm : s = s' ∧ i = i' then match isOne F S n (.term x env) (.term y env') p with
            | (p, some ⟨h⟩) => (p, some ⟨by
                have qa := standsFor_ok ha
                have qb := standsFor_ok hb
                simp only [upIt, view_tm hv, view_tm hw, ← hm.1, ← hm.2] at qa qb
                exact .proj qa qb h⟩)
            | (p, none) => (p, none)
          else (p, none)
        | _, _ => (p, none)
    | _, _ => (p, none)

/-- `is_one`, with as much as may still be looked at. -/
def isOne_ (F : Fun_ O) (a b : Know) (c : Now) : Now × Option (PLift (IsOne F.named (c.S.up F.B.t) (a.up F.B.t) (b.up F.B.t))) :=
  let r := isOne F c.S (c.parts + 1) a b c.parts
  ({ c with parts := r.1 }, r.2)

omit [DecidableEq O] in
theorem isOne_S {F : Fun_ O} {a b : Know} {c d : Now} {q} (h : isOne_ F a b c = (d, q)) : d.S = c.S ∧ d.Same c := by
  have : d = (isOne_ F a b c).1 := by rw [h]
  rw [this]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each two of these slots, by what they stand for. -/
def allOne (F : Fun_ O) : (as bs : List Nat) → (c : Now) → Option { d : Now // AllOne F.named (c.S.up F.B.t) as bs ∧ d.S = c.S ∧ d.Same c }
  | [], [], c => some ⟨c, .nil, rfl, rfl, rfl, rfl⟩
  | a :: as, b :: bs, c => match hv : c.S.terms[a]?, hw : c.S.terms[b]? with
    | some v, some w => match hr : isOne_ F v w c with
      | (d, some ⟨h⟩) => have e := isOne_S hr
        (allOne F as bs d).map fun ⟨d', q, e', s⟩ => ⟨d', .cons ⟨_, _, up_term hv, up_term hw, h⟩ (e.1 ▸ q), e'.trans e.1, s.trans e.2⟩
      | (_, none) => none
    | _, _ => none
  | _, _, _ => none

/-- Two proofs of one proposition (`are_proofs_of_one`), and the place then. -/
structure OneProp_ (F : Fun_ O) (a b : Know) (c : Now) where
  d : Now
  same : d.Same c
  ok : OneProp F.B.E F.named (c.S.up F.B.t) (a.up F.B.t) (b.up F.B.t) (d.S.up F.B.t)

def isType_ (B : Book O) (c : Nat) : Bool := match B.info c with
  | some { kind := .induct _, .. } => true
  | _ => false

def isDefn_ (B : Book O) (c : Nat) : Bool := match B.info c with
  | some { kind := .defn .., .. } => true
  | _ => false

/-- The second way: the first one's type, unfolded, is the second one's word for word. -/
def unfoldedProp (F : Fun_ O) (a b : Know) (c c3 : Now) (T : Nat) (envT : List Nat) (r : Named_) (U : Nat) (envU : List Nat)
    (go : ∀ {n ls xs ys S4 S5}, Heads F.named n ls (F.B.t.tm U) envU (c3.S.up F.B.t) [] S4 ys → (F.B.t.tm U).plain = true → Comes F.B.E F.named (.term (F.B.t.tm T) envT) S4 ⟨n, ls, xs⟩ S5 →
      AllOne F.named S5 xs ys → OneProp F.B.E F.named (c.S.up F.B.t) (a.up F.B.t) (b.up F.B.t) S5) (s3 : c3.Same c) : Option (OneProp_ F a b c) :=
  if hp : F.B.t.isPlain (U + 1) U = true then match hh : heads F (U + 1) U envU c3.S [] with
    | none => none
    | some (u, S4, k) => match hd : ({ c3 with S := S4 } : Now).takes k with
      | none => none
      | some c4 => if !(isType_ F.B u.c && isDefn_ F.B r.c) then none else match comesToType F true T envT c4 with
        | none => none
        | some ⟨(x, c5), hx⟩ => if h : x.c = u.c ∧ x.ls = u.ls ∧ c5.Same c4 then match allOne F x.args u.args c5 with
            | none => none
            | some ⟨d, q, e, s⟩ => some ⟨d, s.trans (h.2.2.trans ((takes_S hd).2.trans s3)), by
                have hx : Comes .. := hx
                rw [(takes_S hd).1, h.1, h.2.1] at hx
                rw [e]
                exact go (heads_ok hh) (isPlain_ok hp) hx q⟩
          else none
  else none

def areProofs (F : Fun_ O) (a b : Know) (c : Now) : Option (OneProp_ F a b c) := match h1 : saysOf F c.S a with
  | none => none
  | some (T, envT, S1, k1) => match h2 : sortOf F S1 T envT with
    | none => none
    | some (r, l, S2, k2) => if hl : F.B.E.isZero l = true then match h3 : saysOf F S2 b with
        | none => none
        | some (U, envU, S3, k3) => match hd : ({ c with S := S3 } : Now).takes (k1 + k2 + k3) with
          | none => none
          | some c3 =>
            have s3 : c3.Same c := (takes_S hd).2
            have e3 : c3.S = S3 := (takes_S hd).1
            match hr : isOne_ F (.term T envT) (.term U envU) c3 with
            | (d, some ⟨h⟩) => some ⟨d, (isOne_S hr).2.trans s3, by
                have e : d.S = S3 := (isOne_S hr).1.trans e3
                rw [e3] at h; rw [e]
                exact .one (saysOf_ok h1) (sortOf_ok h2) hl (saysOf_ok h3) h⟩
            | (d, none) => unfoldedProp F a b c d T envT r U envU (fun h4 p h5 h => by
                have e : d.S = S3 := (isOne_S hr).1.trans e3
                rw [e] at h4
                exact .unfolded (saysOf_ok h1) (sortOf_ok h2) hl (saysOf_ok h3) h4 p h5 h) ((isOne_S hr).2.trans s3)
      else none

/-- Each two of these are one term or two proofs of one proposition (`is_that`). `proofs`: whether there were such. -/
structure AreSame_ (F : Fun_ O) (as bs : List Nat) (c : Now) where
  d : Now
  same : d.Same c
  proofs : Bool
  ok : AreSame F.B.E F.named as bs (c.S.up F.B.t) (d.S.up F.B.t) proofs

def areSame (F : Fun_ O) : (as bs : List Nat) → (c : Now) → Option (AreSame_ F as bs c)
  | [], [], c => some ⟨c, ⟨rfl, rfl, rfl⟩, false, .nil⟩
  | a :: as, b :: bs, c => match hv : c.S.terms[a]?, hw : c.S.terms[b]? with
    | some v, some w => match hr : isOne_ F v w c with
      | (d, some ⟨h⟩) => have e := isOne_S hr
        (areSame F as bs d).map fun r => ⟨r.d, r.same.trans e.2, r.proofs, .one (up_term hv) (up_term hw) h (e.1 ▸ r.ok)⟩
      | (d, none) => have e := isOne_S hr
        match areProofs F v w d with
        | none => none
        | some p => (areSame F as bs p.d).map fun r => ⟨r.d, r.same.trans (p.same.trans e.2), true, .proofs (up_term hv) (up_term hw) (e.1 ▸ p.ok) r.ok⟩
    | _, _ => none
  | _, _, _ => none

end Rules
