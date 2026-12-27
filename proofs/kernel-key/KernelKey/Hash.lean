import KernelKey.KeyOK
/-!
# The hash of a value is the hash of its term

`Vk::hash_value` and what it calls, step by step, and what is kept on the way: `term_hashes` for the session, by the value or by the term
of the store with its substitution; `Binders::done` for the values that may name a variable bound around the place; `Walk::done` for a
closure's terms. That a hash is its term's, whatever was kept before, is `Tables.WF.hash_ok`; that terms of one hash are as high is
`Hashing.height`. So a hash can't keep two values of one term apart, and a comparison asks for keys of lower terms alone.
-/

namespace KernelKey

/-! ## The hash of a term -/

/-- `slean_base::hash::mix2`: nothing is asked of it. -/
abbrev Mix := UInt64 → UInt64 → UInt64

/-- `leaf`: 32 bits. -/
def Mix.leaf (m : Mix) (tag : UInt64) (a b : UInt64) : UInt64 := m (a + tag <<< 32) b >>> 32

/-- `mix`: above 32 bits the term's height, one more than its higher part's. -/
def Mix.node (m : Mix) (tag : UInt64) (a b : UInt64) : UInt64 := (max (a >>> 32) (b >>> 32) + 1) <<< 32 ||| m.leaf tag a b

/-- `u64::from(x)` of a number that the code has as one of 32 bits, or of 64. -/
abbrev word (n : Nat) : UInt64 := UInt64.ofNat n

variable (m : Mix) (tb : Tables)

/-- What a term without parts hashes to: a big number by its digits. -/
def Tables.leafHash : Leaf → UInt64
  | .sort l => m.leaf 1 (word l) 0
  | .const c ls => m.leaf 2 (word c) (word ls)
  | .nat n => m.leaf 3 (word n) 0
  | .natBig i => m.leaf 3 (tb.bigHash i) 1
  | .str s => m.leaf 4 (word s) 0
  | .bytes s => m.leaf 4 (word s) 1

/-- The number of a free variable's value. -/
def Tables.fvarOf (v : V) : Nat := match tb.node v with | .fvar i => i | _ => 0

def Kind.tag : Kind → UInt64 | .lam => 9 | .pi => 10

/-- **The hash of a term.** -/
def Tables.hashOf : Tm → UInt64
  | .bvar i => m.leaf 6 (word i) 0
  | .fvar x => m.leaf 5 (word (tb.fvarOf x)) 0
  | .hole => 0
  | .leaf l => tb.leafHash m l
  | .app f a => m.node 7 (hashOf f) (hashOf a)
  | .binder k t b => m.node k.tag (hashOf t) (hashOf b)
  | .letE _ t v b => m.node 11 (m.node 11 (hashOf t) (hashOf v)) (hashOf b)
  | .proj s i x => m.node 8 (m.leaf 8 (word s) (word i)) (hashOf x)
  | .data d x => m.node 12 (m.leaf 12 (word d) 0) (hashOf x)

theorem Mix.leaf_lt (tag a b : UInt64) : (m.leaf tag a b).toNat < 2 ^ 32 := by
  simp only [Mix.leaf, UInt64.toNat_shiftRight]
  have := (m (a + tag <<< 32) b).toNat_lt
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by simpa using this)

/-- The number above the 32 bits of a node's hash. -/
theorem Mix.node_height (tag a b : UInt64) (h : max (a >>> 32).toNat (b >>> 32).toNat + 1 < 2 ^ 32) :
    (m.node tag a b >>> 32).toNat = max (a >>> 32).toNat (b >>> 32).toNat + 1 := by
  have hl := m.leaf_lt tag a b
  have hmax : (max (a >>> 32) (b >>> 32)).toNat = max (a >>> 32).toNat (b >>> 32).toNat := by
    simp only [Max.max, UInt64.le_iff_toNat_le]
    split <;> rfl
  have h1 : (max (a >>> 32) (b >>> 32) + 1).toNat = max (a >>> 32).toNat (b >>> 32).toNat + 1 := by
    rw [UInt64.toNat_add, hmax]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  have h2 : ((max (a >>> 32) (b >>> 32) + 1) <<< 32).toNat = 2 ^ 32 * (max (a >>> 32).toNat (b >>> 32).toNat + 1) := by
    rw [UInt64.toNat_shiftLeft, h1]
    have : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [this, Nat.shiftLeft_eq, Nat.mul_comm]
    refine Nat.mod_eq_of_lt ?_
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2 ^ 64 := by decide
  have h3 : (m.node tag a b).toNat = 2 ^ 32 * (max (a >>> 32).toNat (b >>> 32).toNat + 1) + (m.leaf tag a b).toNat := by
    rw [Mix.node, UInt64.toNat_or, h2, Nat.two_pow_add_eq_or_of_lt hl]
  have h4 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_shiftRight, h3, h4, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hl, Nat.add_zero]

theorem Mix.leaf_height (tag a b : UInt64) : (m.leaf tag a b >>> 32).toNat = 0 := by
  have := m.leaf_lt tag a b
  simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (by simpa using this)

theorem Tables.leafHash_height (l : Leaf) : (tb.leafHash m l >>> 32).toNat = 0 := by
  cases l <;> exact m.leaf_height _ _ _

/-- A term's hash says how high it is. -/
theorem Tables.hashOf_height : ∀ t : Tm, t.height < 2 ^ 32 → (tb.hashOf m t >>> 32).toNat = t.height
  | .bvar _, _ | .fvar _, _ => m.leaf_height _ _ _
  | .hole, _ => by simp only [Tables.hashOf, Tm.height]; decide
  | .leaf l, _ => tb.leafHash_height m l
  | .app f a, h => by
    simp only [Tm.height] at h
    have hf := hashOf_height f (by omega)
    have ha := hashOf_height a (by omega)
    simp only [Tables.hashOf, Tm.height]
    rw [m.node_height _ _ _ (by rw [hf, ha]; omega), hf, ha]
  | .binder _ t b, h => by
    simp only [Tm.height] at h
    have ht := hashOf_height t (by omega)
    have hb := hashOf_height b (by omega)
    simp only [Tables.hashOf, Tm.height]
    rw [m.node_height _ _ _ (by rw [ht, hb]; omega), ht, hb]
  | .letE _ t v b, h => by
    simp only [Tm.height] at h
    have ht := hashOf_height t (by omega)
    have hv := hashOf_height v (by omega)
    have hb := hashOf_height b (by omega)
    have htv := m.node_height 11 (tb.hashOf m t) (tb.hashOf m v) (by rw [ht, hv]; omega)
    rw [ht, hv] at htv
    simp only [Tables.hashOf, Tm.height]
    rw [m.node_height _ _ _ (by rw [htv, hb]; omega), htv, hb]
  | .proj _ _ x, h => by
    simp only [Tm.height] at h
    have hx := hashOf_height x (by omega)
    simp only [Tables.hashOf, Tm.height]
    rw [m.node_height _ _ _ (by rw [hx, m.leaf_height]; omega), hx, m.leaf_height]
    omega
  | .data _ x, h => by
    simp only [Tm.height] at h
    have hx := hashOf_height x (by omega)
    simp only [Tables.hashOf, Tm.height]
    rw [m.node_height _ _ _ (by rw [hx, m.leaf_height]; omega), hx, m.leaf_height]
    omega

/-! ## The code's steps -/

/-- A closure being read (`Walk`): its environment and substitution, how many binders are around it, and what its terms met so far hash
to, by the binders of the closure around them. -/
structure Walk where
  env : EnvId
  sub : SubId
  depth : Nat
  steps : Nat := 0
  done : Std.HashMap (ExprId × Nat) UInt64 := {}

/-- `Vk::term_hashes`: a value's hash under 0, a term's of the store under its substitution and one. -/
abbrev Hashes := Std.HashMap (Nat × Nat) UInt64

/-- What a reading has: the hashes of the session, the binders with a variable around the place, and what the values that may name one of
those hash to, by the binders around the place (`Binders::done`). -/
structure Read where
  kept : Hashes
  b : Binders := {}
  done : Std.HashMap (V × Nat × Nat) UInt64 := {}


abbrev HashValue := V → Nat → Read → Option (UInt64 × Read)
abbrev HashTerm := ExprId → Nat → Walk → Read → Option (UInt64 × Walk × Read)
abbrev HashFixed := ExprId → SubId → Hashes → Option (UInt64 × Hashes)

/-- `kept_hash`. -/
def Tables.keptHash (v : V) (depth : Nat) (st : Read) : Option UInt64 :=
  if st.b.mayBeIn v (tb.isOpen v) then st.done[(v, depth, st.b.now)]? else st.kept[(v, 0)]?

/-- `keep_hash`. -/
def Tables.keepHash (v : V) (depth : Nat) (h : UInt64) (st : Read) : Read :=
  if st.b.mayBeIn v (tb.isOpen v) then { st with done := st.done.insert (v, depth, st.b.now) h }
  else { st with kept := st.kept.insert (v, 0) h }

/-- The hash of an application to `args`, on from `h`. -/
def hashArgs (value : HashValue) (depth : Nat) : List V → UInt64 → Read → Option (UInt64 × Read)
  | [], h, st => some (h, st)
  | a :: as, h, st => (value a depth st).bind fun (x, st) => hashArgs value depth as (m.node 7 h x) st

/-- The first loop of `hash_long_app`: the parts that have no hash yet, the last one last, and the hash of the one before them, if one
has it. -/
def Tables.hashFrom (depth : Nat) (st : Read) : Nat → V → List V → Option (Option UInt64 × List V)
  | 0, _, _ => none
  | n + 1, p, parts => match tb.node p with
    | .app _ (some before) _ _ => match tb.keptHash before depth st with
      | some h => some (some h, parts)
      | none => Tables.hashFrom depth st n before (before :: parts)
    | _ => some (none, parts)

/-- Its second loop: the hash of `v`, whose last parts these are. -/
def Tables.hashParts (value : HashValue) (v : V) (depth : Nat) : List V → UInt64 → Read → Option (UInt64 × Read)
  | [], h, st => some (h, st)
  | p :: ps, h, st => match tb.node p with
    | .app _ _ own _ => (hashArgs m value depth own h st).bind fun (h, st) =>
      Tables.hashParts value v depth ps h (if p = v then st else tb.keepHash p depth h st)
    | _ => none

/-- `hash_under`. -/
def hashUnder (value : HashValue) (x : Option V) (t : V) (depth : Nat) (st : Read) : Option (UInt64 × Read) :=
  match x with
  | none => value t (depth + 1) st
  | some x => (value t (depth + 1) { st with b := st.b.enter x depth }).map fun (h, st') => (h, { st' with b := st'.b.leave st.b.now })

/-- What `hash_value` works out from a value's parts, with at most `n` parts of an application before `v`. -/
def Tables.hashOfParts (value : HashValue) (term : HashTerm) (n : Nat) : HashValue := fun v depth st =>
  match tb.node v with
  | .app hd (some _) _ _ => (tb.hashFrom depth st n v [v]).bind fun (h, parts) =>
    (match h with | some h => some (h, st) | none => value hd depth st).bind fun (h, st) =>
    tb.hashParts m value v depth parts h st
  | .app hd none own _ => (value hd depth st).bind fun (h, st) => hashArgs m value depth own h st
  | .proj s i x => (value x depth st).map fun (h, st) => (m.node 8 (m.leaf 8 (word s) (word i)) h, st)
  | .data d x => (value x depth st).map fun (h, st) => (m.node 12 (m.leaf 12 (word d) 0) h, st)
  | .closure e env sub => (term e 0 { env, sub, depth } st).map fun (h, _, st) => (h, st)
  | .typed k x dom body => (value dom depth st).bind fun (d, st) =>
    (hashUnder value x body depth st).map fun (t, st) => (m.node k.tag d t, st)
  | .letTyped x ty val body => (value ty depth st).bind fun (t, st) => (value val depth st).bind fun (w, st) =>
    (hashUnder value (some x) body depth st).map fun (b, st) => (m.node 11 (m.node 11 t w) b, st)
  | .leaf _ | .fvar _ | .unread => none

/-- `hash_value`. -/
def Tables.hashValueStep (value : HashValue) (term : HashTerm) (n : Nat) : HashValue := fun v depth st =>
  match tb.node v with
  | .leaf l => some (tb.leafHash m l, st)
  | .unread => none
  | .fvar i => match st.b.binds v with
    | some c => some (m.leaf 6 (word (depth - 1 - c.outside)) 0, st)
    | none => some (m.leaf 5 (word i) 0, st)
  | _ => match tb.keptHash v depth st with
    | some h => some (h, st)
    | none => (tb.hashOfParts m value term n v depth st).map fun (h, st) => (h, tb.keepHash v depth h st)

/-- What an application of a closure's is applied to, down to the first part that names none of the variables from `d` on. -/
def Tables.spine (d : Nat) : Nat → ExprId → List ExprId → Option (ExprId × List ExprId)
  | 0, _, _ => none
  | n + 1, e, args => match tb.shape e with
    | .app f a => if tb.range e ≤ d then some (e, args) else Tables.spine d n f (a :: args)
    | _ => some (e, args)

def hashTermArgs (term : HashTerm) (d : Nat) : List ExprId → UInt64 → Walk → Read → Option (UInt64 × Walk × Read)
  | [], h, w, st => some (h, w, st)
  | a :: as, h, w, st => (term a d w st).bind fun (x, w, st) => hashTermArgs term d as (m.node 7 h x) w st

/-- What `hash_term` works out from a term's parts. -/
def Tables.hashTermParts (term : HashTerm) (n : Nat) : HashTerm := fun e d w st =>
  match tb.shape e with
  | .app .. => (tb.spine d n e []).bind fun (f, args) => (term f d w st).bind fun (h, w, st) => hashTermArgs m term d args h w st
  | .binder k t b => (term t d w st).bind fun (t, w, st) => (term b (d + 1) w st).map fun (b, w, st) => (m.node k.tag t b, w, st)
  | .letE _ t v b => (term t d w st).bind fun (t, w, st) => (term v d w st).bind fun (v, w, st) =>
    (term b (d + 1) w st).map fun (b, w, st) => (m.node 11 (m.node 11 t v) b, w, st)
  | .proj s i x => (term x d w st).map fun (h, w, st) => (m.node 8 (m.leaf 8 (word s) (word i)) h, w, st)
  | .data k x => (term x d w st).map fun (h, w, st) => (m.node 12 (m.leaf 12 (word (tb.canon k)) 0) h, w, st)
  | .bvar _ | .leaf _ => none

/-- What `hash_term` has for a term that names variables of the closure and isn't one, `w` counting it already: what's kept of it, or
what its parts give, which is kept once the closure has many. -/
def Tables.hashTermMet (term : HashTerm) (n : Nat) : HashTerm := fun e d w st =>
  match if tb.keepsFrom < w.steps then w.done[(e, d)]? else none with
  | some h => some (h, w, st)
  | none => (tb.hashTermParts m term n e d w st).map fun (h, w', st) =>
    (h, if tb.keepsFrom < w.steps then { w' with done := w'.done.insert (e, d) h } else w', st)

/-- `hash_term`. -/
def Tables.hashTermStep (value : HashValue) (term : HashTerm) (fixed : HashFixed) (n : Nat) : HashTerm := fun e d w st =>
  if tb.range e ≤ d then (fixed e w.sub st.kept).map fun (h, kept) => (h, w, { st with kept })
  else match tb.shape e with
  | .bvar i => (tb.env w.env (i - d)).bind fun v => (value v (w.depth + d) st).map fun (h, st) => (h, w, st)
  | _ => tb.hashTermMet m term n e d { w with steps := w.steps + 1 } st

/-- What `hash_fixed` works out from a term's parts. (A big number and a string have a value there, which says what they are: here
it's the leaf itself.) -/
def Tables.hashFixedParts (fixed : HashFixed) : HashFixed := fun e sub kept =>
  match tb.shape e with
  | .app f a => (fixed f sub kept).bind fun (f, kept) => (fixed a sub kept).map fun (a, kept) => (m.node 7 f a, kept)
  | .binder k t b => (fixed t sub kept).bind fun (t, kept) => (fixed b sub kept).map fun (b, kept) => (m.node k.tag t b, kept)
  | .letE _ t v b => (fixed t sub kept).bind fun (t, kept) => (fixed v sub kept).bind fun (v, kept) =>
    (fixed b sub kept).map fun (b, kept) => (m.node 11 (m.node 11 t v) b, kept)
  | .proj s i x => (fixed x sub kept).map fun (h, kept) => (m.node 8 (m.leaf 8 (word s) (word i)) h, kept)
  | .data k x => (fixed x sub kept).map fun (h, kept) => (m.node 12 (m.leaf 12 (word (tb.canon k)) 0) h, kept)
  | .leaf l => some (tb.leafHash m (tb.subst sub l), kept)
  | .bvar i => some (m.leaf 6 (word i) 0, kept)

/-- Whether nothing is kept of a term's hash: a variable, a sort, a constant or a small number. -/
def Tables.isPlain (e : ExprId) : Bool := match tb.shape e with
  | .bvar _ | .leaf (.sort _) | .leaf (.const ..) | .leaf (.nat _) => true
  | _ => false

/-- `hash_fixed`. -/
def Tables.hashFixedStep (fixed : HashFixed) : HashFixed := fun e sub kept =>
  if tb.isPlain e then tb.hashFixedParts m fixed e sub kept
  else
    let sub := if tb.params e then sub else 0
    match kept[(e, sub + 1)]? with
    | some h => some (h, kept)
    | none => (tb.hashFixedParts m fixed e sub kept).map fun (h, kept) => (h, kept.insert (e, sub + 1) h)

/-- With at most `n` calls inside one another. -/
def Tables.hashFixed : Nat → HashFixed
  | 0 => fun _ _ _ => none
  | n + 1 => tb.hashFixedStep m (Tables.hashFixed n)

mutual
def Tables.hashValue : Nat → HashValue
  | 0 => fun _ _ _ => none
  | n + 1 => tb.hashValueStep m (Tables.hashValue n) (Tables.hashTerm n) n

def Tables.hashTerm : Nat → HashTerm
  | 0 => fun _ _ _ _ => none
  | n + 1 => tb.hashTermStep m (Tables.hashValue n) (Tables.hashTerm n) (tb.hashFixed m n) n
end

/-- `closure_key`'s hash of a value: no binders are around it. -/
def Tables.hash (n : Nat) (v : V) (kept : Hashes) : Option (UInt64 × Hashes) :=
  (tb.hashValue m n v 0 { kept }).map fun (h, st) => (h, st.kept)

end KernelKey
