import KernelKey.HashOK
/-!
# Whether a session's tables are what the proof asks

`Dump` is what the kernel writes down of a session (`the_key_is_the_proved_one` in `same.rs`). `Dump.check` looks at all of it, and
`Dump.check_right` proves that a yes is `Tables.Right`, so that `the_key_iff` holds of the session. What isn't in the dump counts as what
nothing there can name: a value that's a variable of its own, a term that's a number.
-/

namespace KernelKey

deriving instance Hashable for Leaf, Kind, Node

/-- A term of the store, with its `loose_bvar_range` and its `has_level_param`. -/
structure Entry where
  shape : Shape
  range : Nat
  params : Bool
  deriving Repr, Inhabited

/-- What the kernel wrote down. -/
structure Dump where
  nodes : Array Node := #[]
  opens : Array Bool := #[]
  binds : Array Bool := #[]
  exprs : Std.HashMap ExprId Entry := {}
  envs : Std.HashMap EnvId (Array (Option V)) := {}
  /-- What a substitution makes of a sort's level and of a constant's. -/
  substs : Std.HashMap (SubId × Leaf) Leaf := {}
  canon : Std.HashMap Nat Nat := {}
  big : Array UInt64 := #[]
  keepsFrom : Nat := 64

/-- What is worked out of a dump to look at it; none of it is believed. -/
structure Aid where
  /-- The free variables that each value may name. -/
  names : Array (List V) := #[]
  /-- The value of each content. -/
  valueOf : Std.HashMap Node V := {}
  /-- How high a term of the store, and a value's term, is at most. -/
  high : Std.HashMap ExprId Nat := {}
  highV : Array Nat := #[]

variable (d : Dump) (a : Aid)

/-- The number of a variable that no value of a session is. -/
def beyond : Nat := 2 ^ 64

def Dump.node (v : V) : Node := (d.nodes[v]?).getD (.fvar (beyond + v))

def Dump.entry (e : ExprId) : Entry := (d.exprs[e]?).getD ⟨.leaf (.nat 0), 0, false⟩

/-- The first map met that's like the map `m`. -/
def Dump.first (m : Nat) : Nat := (d.canon[m]?).getD m

def Aid.of (v : V) : List V := (a.names[v]?).getD []

/-- Whether `v` may name `x`. -/
def Dump.mayName (v x : V) : Bool := if v < d.nodes.size then (a.of v).contains x else x == v

/-- **The tables of the session.** -/
def Dump.tables : Tables where
  node := d.node
  isOpen v := (d.opens[v]?).getD false
  shape e := (d.entry e).shape
  range e := (d.entry e).range
  params e := (d.entry e).params
  env i j := ((d.envs[i]?).bind (·[j]?)).join
  subst s l := if s = 0 then l else (d.substs[(s, l)]?).getD l
  canon := d.first
  binds v := (d.binds[v]?).getD false
  bigHash i := (d.big[i]?).getD 0
  keepsFrom := d.keepsFrom
  findApp f args :=
    -- (the head's own arguments, or on from an application)
    match d.node f with
    | .app h _ _ n => a.valueOf[Node.app h (some f) args (n + args.length)]?
    | _ => a.valueOf[Node.app f none args args.length]?
  findProj s i x := a.valueOf[Node.proj s i x]?
  findData m x := a.valueOf[Node.data m x]?
  findLeaf l := a.valueOf[Node.leaf l]?
  findClosure e s := a.valueOf[Node.closure e 0 s]?
  names := d.mayName a

/-! ## The terms of the store -/

/-- Whether a leaf stays what it is under every substitution. -/
def Dump.keeps (l : Leaf) : Bool := d.substs.toList.all fun ((_, l'), r) => l' != l || r == l

def Dump.entryOK (e : ExprId) (n : Entry) : Bool :=
  let has (f : ExprId) (under : Nat) : Bool :=
    decide (f < e) && decide ((d.entry f).range ≤ n.range + under) && (n.params || !(d.entry f).params)
  match n.shape with
  | .bvar i => n.range == i + 1
  | .leaf l => n.range == 0 && (n.params || d.keeps l)
  | .app f x => has f 0 && has x 0
  | .binder _ t b => has t 0 && has b 1
  | .letE _ t v b => has t 0 && has v 0 && has b 1
  | .proj _ _ x | .data _ x => has x 0

def Dump.exprsOK : Bool := d.keeps (.nat 0) && d.exprs.toList.all fun (e, n) => d.entryOK e n

theorem Dump.keeps_ok {l : Leaf} (h : d.keeps l = true) (s : SubId) : (d.tables a).subst s l = l := by
  simp only [Dump.tables]
  split
  · rfl
  · cases hs : d.substs[(s, l)]? with
    | none => rfl
    | some r =>
      have := (List.all_eq_true.1 h) ((s, l), r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hs)
      simpa using this

theorem Dump.exprsOK_ok (h : d.exprsOK = true) (e : ExprId) : (d.tables a).ShapeOK e := by
  simp only [Dump.exprsOK, Bool.and_eq_true] at h
  obtain ⟨h₀, h⟩ := h
  have key : d.entryOK e (d.entry e) = true := by
    cases he : d.exprs[e]? with
    | none => simp only [Dump.entry, he, Option.getD_none, Dump.entryOK, h₀]; rfl
    | some n =>
      have := (List.all_eq_true.1 h) (e, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 he)
      simpa only [Dump.entry, he, Option.getD_some] using this
  have hs : (d.tables a).shape e = (d.entry e).shape := rfl
  simp only [Tables.ShapeOK, hs]
  simp only [Dump.entryOK] at key
  have hp : ∀ {f}, ((d.entry e).params || !(d.entry f).params) = true → (d.tables a).params e = false → (d.tables a).params f = false := by
    intro f h he
    simp only [Dump.tables] at he ⊢
    simpa [he] using h
  split at key <;> rename_i hk <;> simp only [hk]
  · exact beq_iff_eq.1 key
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at key
    refine ⟨key.1, fun he => d.keeps_ok a (key.2.resolve_left ?_)⟩
    simpa [Dump.tables] using he
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1.1, key.2.1.1, key.1.1.2, key.2.1.2, fun he => ⟨hp key.1.2 he, hp key.2.2 he⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1.1, key.2.1.1, key.1.1.2, key.2.1.2, fun he => ⟨hp key.1.2 he, hp key.2.2 he⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1.1.1, key.1.2.1.1, key.2.1.1, key.1.1.1.2, key.1.2.1.2, key.2.1.2,
      fun he => ⟨hp key.1.1.2 he, hp key.1.2.2 he, hp key.2.2 he⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1, key.1.2, hp key.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1, key.1.2, hp key.2⟩

/-! ## The values -/

/-- Whether whatever the value `x` may name, `v` may too, or it's `but`. -/
def Aid.within (x v : V) (but : Option V) : Bool := (a.of x).all fun y => but == some y || (a.of v).contains y

def Dump.isOpen (v : V) : Bool := (d.opens[v]?).getD false
def Dump.isBinds (v : V) : Bool := (d.binds[v]?).getD false


/-- Whether `x` is a free variable of the session that says it's open. -/
def Dump.isVar (x : V) : Bool := decide (x < d.nodes.size) && d.isOpen x && match d.node x with | .fvar _ => true | _ => false

def Dump.isApp (h : V) : Bool := match d.node h with | .app .. => true | _ => false

/-- Whether `v` is an application of `h` to `n` arguments. -/
def Dump.isAppOf (v h : V) (n : Nat) : Bool := match d.node v with | .app h' _ _ n' => h' == h && n' == n | _ => false

/-- Whether the term `e` is a binder's or a `let`. -/
def Dump.isBinder (e : ExprId) : Bool := match (d.entry e).shape with | .binder .. | .letE .. => true | _ => false

def Dump.around (env : EnvId) (i : Nat) : Option V := ((d.envs[env]?).bind (·[i]?)).join

/-- What the value `v` has to say of its parts, but for how high its term is. -/
def Dump.valueOK (v : V) : Bool :=
  let has (x : V) : Bool := decide (x < v) && a.within x v none
  let node := d.node v
  (node.isBinder || a.valueOf[node]? == some v) &&
  ((a.of v).all fun x => decide (x ≤ v) && (!d.isOpen x || d.isOpen v)) &&
  match node with
  | .leaf _ | .unread => !d.isBinds v
  | .fvar i => !d.isBinds v && decide (i < beyond) && d.mayName a v v
  | .app h before own n => decide (h < v) && own != [] && own.all has && !d.isApp h && own.length == ownArgs n &&
      (d.isBinds v || !d.isBinds (before.getD h) && own.all fun x => !d.isBinds x) &&
      match before with
      | none => decide (n ≤ spinePart) && n == own.length && has h
      | some b => !decide (n ≤ spinePart) && decide (own.length < n) && has b && d.isAppOf b h (n - own.length)
  | .proj _ _ x => has x && (d.isBinds v || !d.isBinds x)
  | .data m x => has x && (d.isBinds v || d.first m == m && !d.isBinds x)
  | .closure e env _ => d.isBinds v && d.isBinder e && (List.range (d.entry e).range).all fun i => match d.around env i with
      | some x => has x
      | none => true
  | .typed _ x dom body => d.isBinds v && has dom && decide (body < v) && match x with
      | some x => a.within body v (some x) && d.isVar x
      | none => a.within body v none
  | .letTyped x ty val body => d.isBinds v && has ty && has val && decide (body < v) && a.within body v (some x) && d.isVar x

/-- Whether each map's first one is its own first one. -/
def Dump.firstsOK : Bool := d.canon.toList.all fun (_, n) => d.first n == n

def Dump.valuesOK : Bool := (List.range d.nodes.size).all (d.valueOK a)

/-! ### How high the terms are -/

def Aid.hi (e : ExprId) : Nat := (a.high[e]?).getD 0
def Aid.hv (v : V) : Nat := (a.highV[v]?).getD 0

/-- Whether the term `e` of the store is no higher than its parts are said to be, and one more. -/
def Aid.exprHigh (e : ExprId) (n : Entry) : Bool := match n.shape with
  | .bvar _ | .leaf _ => true
  | .app f x | .binder _ f x => decide (max (a.hi f) (a.hi x) + 1 ≤ a.hi e)
  | .letE _ t v b => decide (max (max (a.hi t) (a.hi v) + 1) (a.hi b) + 1 ≤ a.hi e)
  | .proj _ _ x | .data _ x => decide (a.hi x + 1 ≤ a.hi e)

/-- The same of the value `v`, and whether its height fits above a hash's 32 bits. -/
def Dump.valueHigh (v : V) : Bool := decide (a.hv v < 2 ^ 32) && match d.node v with
  | .leaf _ | .fvar _ | .unread => true
  | .app h before own _ => (before.getD h :: own).all fun x => decide (a.hv x + own.length ≤ a.hv v)
  | .proj _ _ x | .data _ x => decide (a.hv x + 1 ≤ a.hv v)
  | .closure e env _ => decide (a.hi e ≤ a.hv v) && (List.range (d.entry e).range).all fun i => match d.around env i with
      | some x => decide (a.hi e + a.hv x ≤ a.hv v)
      | none => true
  | .typed _ _ dom body => decide (max (a.hv dom) (a.hv body) + 1 ≤ a.hv v)
  | .letTyped _ ty val body => decide (max (max (a.hv ty) (a.hv val) + 1) (a.hv body) + 1 ≤ a.hv v)

def Dump.highOK : Bool :=
  (d.exprs.toList.all fun (e, n) => a.exprHigh e n) && (List.range d.nodes.size).all (d.valueHigh a)

/-- **All that is asked of a session's tables.** -/
def Dump.check : Bool := d.exprsOK && d.valuesOK a && d.firstsOK && d.binds.size == d.nodes.size && d.highOK a

variable {d a}

theorem Dump.node_beyond {v : V} (h : ¬ v < d.nodes.size) : d.node v = .fvar (beyond + v) := by
  simp [Dump.node, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem Dump.mayName_lt {v x : V} (h : v < d.nodes.size) : d.mayName a v x = true ↔ x ∈ a.of v := by simp [Dump.mayName, h]

theorem Dump.names_but {x v : V} {z : Option V} (hx : x < d.nodes.size) (hv : v < d.nodes.size) (h : a.within x v z = true) (y : V)
    (hy : d.mayName a x y = true) : z = some y ∨ d.mayName a v y = true := by
  have := (List.all_eq_true.1 h) y ((Dump.mayName_lt hx).1 hy)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  exact this.imp id (Dump.mayName_lt hv).2

theorem Dump.names_within {x v : V} (hx : x < d.nodes.size) (hv : v < d.nodes.size) (h : a.within x v none = true) (y : V)
    (hy : d.mayName a x y = true) : d.mayName a v y = true := (Dump.names_but hx hv h y hy).resolve_left (by simp)

theorem Dump.value_ok (h : d.valuesOK a = true) {v : V} (hv : v < d.nodes.size) : d.valueOK a v = true :=
  (List.all_eq_true.1 h) v (List.mem_range.2 hv)

/-- A value that isn't a binder's is the one of its content. -/
theorem Dump.once_ok (h : d.valuesOK a = true) (v w : V) (hb : (d.node v).isBinder = false) (e : d.node v = d.node w) : v = w := by
  have of {v : V} (hv : v < d.nodes.size) (hb : (d.node v).isBinder = false) : a.valueOf[d.node v]? = some v := by
    have := Dump.value_ok h hv
    simp only [Dump.valueOK, Bool.and_eq_true, hb, Bool.false_or, beq_iff_eq] at this
    exact this.1.1
  have small {v : V} {i : Nat} (hv : v < d.nodes.size) (e : d.node v = .fvar i) : i < beyond := by
    have := Dump.value_ok h hv
    simp only [Dump.valueOK, e, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.1.2
  by_cases hv : v < d.nodes.size <;> by_cases hw : w < d.nodes.size
  · have := of hv hb
    rw [e, of hw (e ▸ hb)] at this
    exact (Option.some.inj this).symm
  · have := small hv (e.trans (Dump.node_beyond hw))
    omega
  · have := small hw (e.symm.trans (Dump.node_beyond hv))
    omega
  · rw [Dump.node_beyond hv, Dump.node_beyond hw] at e
    simpa using e

theorem Dump.isVar_ok {x : V} (h : d.isVar x = true) : (d.tables a).isOpen x = true ∧ ∃ i, (d.tables a).node x = .fvar i := by
  simp only [Dump.isVar, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2, ?_⟩
  have := h.2
  split at this
  · next i hi => exact ⟨i, hi⟩
  · simp at this

theorem Dump.nodes_ok (h : d.valuesOK a = true) (v : V) : (d.tables a).NodeOK v := by
  have hs : (d.tables a).node v = d.node v := rfl
  simp only [Tables.NodeOK, hs]
  by_cases hv : v < d.nodes.size
  case neg =>
    have e := Dump.node_beyond hv
    simp only [e]
    refine ⟨by simp [Dump.tables, Dump.mayName, hv], fun w hw => ?_⟩
    exact Dump.once_ok h w v (by rw [show d.node w = _ from hw]; rfl) ((show d.node w = _ from hw).trans e.symm)
  have key := Dump.value_ok h hv
  simp only [Dump.valueOK, Bool.and_eq_true] at key
  obtain ⟨-, key⟩ := key
  have part {x : V} (hx : x < v) (hw : a.within x v none = true) :
      ∀ y, (d.tables a).names x y = true → (d.tables a).names v y = true := Dump.names_within (Nat.lt_trans hx hv) hv hw
  have but {x z : V} (hx : x < v) (hw : a.within x v (some z) = true) (y : V) (hy : (d.tables a).names x y = true) :
      z = y ∨ (d.tables a).names v y = true :=
    (Dump.names_but (Nat.lt_trans hx hv) hv hw y hy).imp Option.some.inj id
  split at key <;> rename_i hk <;> simp only [hk]
  · simp only [Bool.and_eq_true] at key
    exact ⟨key.2, fun w hw => Dump.once_ok h w v (by rw [show d.node w = _ from hw]; rfl) ((show d.node w = _ from hw).trans hk.symm)⟩
  · next hd before own n =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true] at key
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩ := key
    refine ⟨h1, h2, fun x hx => ⟨(h3 x hx).1, part (h3 x hx).1 (h3 x hx).2⟩, ?_⟩
    cases before with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h7
      exact ⟨h7.1.2, part h7.2.1 h7.2.2⟩
    | some b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      exact ⟨h7.1.2.1, h7.1.1.2, part h7.1.2.1 h7.1.2.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1, part key.1.1 key.1.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    exact ⟨key.1.1, part key.1.1 key.1.2⟩
  · next e env sub =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at key
    refine ⟨fun i hi => ?_, fun i x hi hx => ?_⟩
    · have := key.1.2
      simp only [Dump.isBinder, show (d.entry e).shape = _ from hi] at this
      simp at this
    · have := key.2 i hi
      simp only [show d.around env i = _ from hx, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1, part this.1 this.2⟩
  · next k x dom body =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := key
    refine ⟨h1.1, h2, part h1.1 h1.2, fun y hy => ?_, fun y hy => ?_⟩
    · cases x with
      | none => exact .inr (part h2 h3 y hy)
      | some x =>
        simp only [Bool.and_eq_true] at h3
        exact (but h2 h3.1 y hy).imp (fun e => by rw [e]) id
    · subst hy
      simp only [Bool.and_eq_true] at h3
      exact Dump.isVar_ok h3.2
  · next x ty val body =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := key
    exact ⟨h1.1, h2.1, h3, part h1.1 h1.2, part h2.1 h2.2, but h3 h4, Dump.isVar_ok h5⟩

theorem Dump.first_ok (h : d.firstsOK = true) (m : Nat) : d.first (d.first m) = d.first m := by
  cases hm : d.canon[m]? with
  | none => have : d.first m = m := by simp [Dump.first, hm]
            rw [this, this]
  | some n =>
    have hn : d.first m = n := by simp [Dump.first, hm]
    have := (List.all_eq_true.1 h) (m, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm)
    rw [hn]
    simpa using this

theorem Dump.wf_ok (he : d.exprsOK = true) (h : d.valuesOK a = true) (hf : d.firstsOK = true) : (d.tables a).WF where
  canon_canon := Dump.first_ok hf
  shapes := d.exprsOK_ok a he
  nodes := Dump.nodes_ok h
  open_of_names v x hx := by
    by_cases hv : v < d.nodes.size
    case neg =>
      simp only [Dump.tables, Dump.mayName, hv, ite_false, beq_iff_eq] at hx
      subst hx
      exact ⟨Nat.le_refl _, id⟩
    have key := Dump.value_ok h hv
    simp only [Dump.valueOK, Bool.and_eq_true] at key
    have := (List.all_eq_true.1 key.1.2) x ((Dump.mayName_lt hv).1 hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, fun ho => this.2.resolve_left (by simp [show d.isOpen x = true from ho])⟩
  subst_id l := by simp [Dump.tables]

theorem Dump.once_of (h : d.valuesOK a = true) (hb : d.binds.size = d.nodes.size) : (d.tables a).Once where
  one := Dump.once_ok h
  binds v hbi := by
    have hs : (d.tables a).node v = d.node v := rfl
    rw [hs]
    by_cases hv : v < d.nodes.size
    case neg => rw [Dump.node_beyond hv]; trivial
    have key := Dump.value_ok h hv
    simp only [Dump.valueOK, Bool.and_eq_true] at key
    have key := key.2
    have hbi : d.isBinds v = false := hbi
    split at key <;> rename_i hk <;> simp only [hk]
    · next hd before own n =>
      simp only [Bool.and_eq_true, hbi, Bool.false_or, Bool.not_eq_true', List.all_eq_true] at key
      exact key.1.2
    · simp only [Bool.and_eq_true, hbi, Bool.false_or, Bool.not_eq_true'] at key
      exact key.2
    · simp only [Bool.and_eq_true, hbi, Bool.false_or, Bool.not_eq_true', beq_iff_eq] at key
      exact key.2
    all_goals simp [hbi] at key
  leaves v hbi := by
    have hv : v < d.nodes.size := by
      rw [← hb]
      refine Nat.lt_of_not_le fun hle => ?_
      simp [Dump.tables, Array.getElem?_eq_none hle] at hbi
    have key := Dump.value_ok h hv
    simp only [Dump.valueOK, Bool.and_eq_true] at key
    have key := key.2
    have hbi : d.isBinds v = true := hbi
    have hs : (d.tables a).node v = d.node v := rfl
    rw [hs]
    refine ⟨fun l hl => ?_, fun i hi => ?_, fun hu => ?_⟩
    · simp [hl, hbi] at key
    · simp [hi, hbi] at key
    · simp [hu, hbi] at key
  apps v hd before own n hv' := by
    have hv' : d.node v = .app hd before own n := hv'
    have hv : v < d.nodes.size := Nat.lt_of_not_le fun hle => by
      rw [Dump.node_beyond (Nat.not_lt.2 hle)] at hv'
      simp at hv'
    have key := Dump.value_ok h hv
    simp only [Dump.valueOK, hv', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at key
    obtain ⟨-, ⟨⟨⟨⟨-, h4⟩, h5⟩, -⟩, h7⟩⟩ := key
    refine ⟨fun h' b' o' n' e => ?_, h5, ?_, fun b hb' => ?_⟩
    · simp [Dump.isApp, show d.node hd = _ from e] at h4
    · cases before with
      | none => simp only [Bool.and_eq_true, decide_eq_true_eq] at h7; simp [h7.1.1]
      | some b => simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h7; simp [h7.1.1.1]
    · subst hb'
      simp only [Bool.and_eq_true] at h7
      have := h7.2
      simp only [Dump.isAppOf] at this
      split at this
      · next h' b' o' n' hb' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact ⟨b', o', by rw [show (d.tables a).node b = d.node b from rfl, hb', this.1, this.2]⟩
      · simp at this
  closures v e env sub hv' := by
    have hv' : d.node v = .closure e env sub := hv'
    have hv : v < d.nodes.size := Nat.lt_of_not_le fun hle => by
      rw [Dump.node_beyond (Nat.not_lt.2 hle)] at hv'
      simp at hv'
    have key := Dump.value_ok h hv
    simp only [Dump.valueOK, hv', Bool.and_eq_true] at key
    have := key.2.1.2
    simp only [Dump.isBinder] at this
    have hs : (d.tables a).shape e = (d.entry e).shape := rfl
    rw [hs]
    split at this
    · next k t b hk => exact .inl ⟨k, t, b, hk⟩
    · next dep t w b hk => exact .inr ⟨dep, t, w, b, hk⟩
    · simp at this

/-! ### Heights -/

theorem Tm.height_close (ρ : V → Option Nat) : ∀ (t : Tm) (D : Nat), (t.close ρ D).height = t.height
  | .bvar _, _ | .hole, _ | .leaf _, _ => rfl
  | .fvar x, D => by simp only [Tm.close]; split <;> rfl
  | .app f x, D => by simp only [Tm.close, Tm.height, height_close ρ f D, height_close ρ x D]
  | .binder _ t b, D => by simp only [Tm.close, Tm.height, height_close ρ t D, height_close ρ b (D + 1)]
  | .letE _ t v b, D => by simp only [Tm.close, Tm.height, height_close ρ t D, height_close ρ v D, height_close ρ b (D + 1)]
  | .proj _ _ x, D => by simp only [Tm.close, Tm.height, height_close ρ x D]
  | .data _ x, D => by simp only [Tm.close, Tm.height, height_close ρ x D]

theorem Tm.height_bind (x : Option V) (t : Tm) : (Tm.bind x t).height = t.height := by
  cases x with
  | none => rfl
  | some x => exact Tm.height_close _ _ _

theorem Tm.height_inst {σ : Nat → Tm} {M n : Nat} (hσ : ∀ i, i < n → (σ i).height ≤ M) : ∀ (t : Tm) (D : Nat), t.Below (D + n) →
    (t.inst σ D).height ≤ t.height + M
  | .bvar i, D, h => by
    simp only [Tm.inst]
    split
    · simp [Tm.height]
    · have : i < D + n := h
      simpa [Tm.height] using hσ (i - D) (by omega)
  | .hole, _, _ | .leaf _, _, _ | .fvar _, _, _ => by simp [Tm.inst, Tm.height]
  | .app f x, D, h => by
    have := height_inst hσ f D h.1
    have := height_inst hσ x D h.2
    simp only [Tm.inst, Tm.height]
    omega
  | .binder _ t b, D, h => by
    have := height_inst hσ t D h.1
    have := height_inst hσ b (D + 1) (by rw [show D + 1 + n = D + n + 1 by omega]; exact h.2)
    simp only [Tm.inst, Tm.height]
    omega
  | .letE _ t v b, D, h => by
    have := height_inst hσ t D h.1
    have := height_inst hσ v D h.2.1
    have := height_inst hσ b (D + 1) (by rw [show D + 1 + n = D + n + 1 by omega]; exact h.2.2)
    simp only [Tm.inst, Tm.height]
    omega
  | .proj _ _ x, D, h => by
    have := height_inst hσ x D h
    simp only [Tm.inst, Tm.height]
    omega
  | .data _ x, D, h => by
    have := height_inst hσ x D h
    simp only [Tm.inst, Tm.height]
    omega

theorem Tm.height_apps_le {M : Nat} : ∀ (args : List Tm) (f : Tm), f.height ≤ M → (∀ x ∈ args, x.height ≤ M) →
    (Tm.apps f args).height ≤ M + args.length
  | [], f, hf, _ => hf
  | x :: xs, f, hf, h => by
    have := height_apps_le (M := M + 1) xs (.app f x) (by have := h x (by simp); simp only [Tm.height]; omega)
      fun y hy => Nat.le_succ_of_le (h y (by simp [hy]))
    simp only [List.length_cons]
    exact Nat.le_trans this (by omega)

theorem Dump.expr_high (wf : (d.tables a).WF) (h : d.highOK a = true) (sub : SubId) (e : ExprId) :
    ((d.tables a).read e sub).height ≤ a.hi e := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    have hs := wf.shapes e
    rw [wf.read_eq]
    have hsh : (d.tables a).shape e = (d.entry e).shape := rfl
    have key : a.exprHigh e (d.entry e) = true := by
      cases he : d.exprs[e]? with
      | none => simp [Dump.entry, he, Aid.exprHigh]
      | some n =>
        simp only [Dump.highOK, Bool.and_eq_true] at h
        have := (List.all_eq_true.1 h.1) (e, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 he)
        simpa only [Dump.entry, he, Option.getD_some] using this
    simp only [Tables.ShapeOK, hsh] at hs
    rw [hsh]
    simp only [Aid.exprHigh] at key
    split at hs <;> rename_i hk <;> simp only [hk, decide_eq_true_eq] at key ⊢ <;> simp only [Tm.height]
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have := ih _ hs.1
      have := ih _ hs.2.1
      omega
    · have := ih _ hs.1
      have := ih _ hs.2.1
      omega
    · have := ih _ hs.1
      have := ih _ hs.2.1
      have := ih _ hs.2.2.1
      omega
    · have := ih _ hs.1
      omega
    · have := ih _ hs.1
      omega

theorem Dump.value_high (wf : (d.tables a).WF) (h : d.highOK a = true) (v : V) : ((d.tables a).term v).height ≤ a.hv v ∧
    (v < d.nodes.size → a.hv v < 2 ^ 32) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have hs := wf.nodes v
    rw [wf.term_eq]
    have hsh : (d.tables a).node v = d.node v := rfl
    simp only [Tables.NodeOK, hsh] at hs
    rw [hsh]
    by_cases hv : v < d.nodes.size
    case neg => rw [Dump.node_beyond hv]; exact ⟨Nat.zero_le _, fun h => absurd h hv⟩
    have key : d.valueHigh a v = true := by
      simp only [Dump.highOK, Bool.and_eq_true] at h
      exact (List.all_eq_true.1 h.2) v (List.mem_range.2 hv)
    simp only [Dump.valueHigh, Bool.and_eq_true, decide_eq_true_eq] at key
    refine ⟨?_, fun _ => key.1⟩
    have key := key.2
    split at hs <;> rename_i hk <;> simp only [hk, decide_eq_true_eq] at key ⊢
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · next hd before own n =>
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp] at key
      obtain ⟨h1, _, h3, h4⟩ := hs
      have hf : before.getD hd < v := by
        cases before with
        | none => exact h1
        | some b => exact h4.1
      have := Tm.height_apps_le (M := a.hv v - own.length) (own.map (d.tables a).term) ((d.tables a).term (before.getD hd))
        (by have := (ih _ hf).1; have := key.1; omega) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have := (ih y (h3 y hy).1).1
          have := key.2 y hy
          omega
      rw [List.length_map] at this
      have := key.1
      omega
    · have := (ih _ hs.1).1
      simp only [Tm.height]
      omega
    · have := (ih _ hs.1).1
      simp only [Tm.height]
      omega
    · next e env sub =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at key
      have he := Dump.expr_high wf h sub e
      have := Tm.height_inst (σ := (d.tables a).around env) (M := a.hv v - a.hi e) (n := (d.tables a).range e) (fun i hi => by
        simp only [Tables.around]
        cases hx : (d.tables a).env env i with
        | none => exact Nat.zero_le _
        | some x =>
          have hk := key.2 i hi
          simp only [show d.around env i = _ from hx, decide_eq_true_eq] at hk
          have := (ih x (hs.2 i x hi hx).1).1
          simp only [Option.map_some, Option.getD_some]
          omega) ((d.tables a).read e sub) 0 (by rw [Nat.zero_add]; exact wf.below_read sub e)
      have := key.1
      omega
    · have := (ih _ hs.1).1
      have := (ih _ hs.2.1).1
      simp only [Tm.height, Tm.height_bind]
      omega
    · have := (ih _ hs.1).1
      have := (ih _ hs.2.1).1
      have := (ih _ hs.2.2.1).1
      simp only [Tm.height, Tm.height_bind]
      omega

/-- **A yes is what the proof asks.** -/
theorem Dump.check_right (h : d.check a = true) : (d.tables a).Right := by
  simp only [Dump.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hf⟩, h3⟩, h4⟩ := h
  have wf := Dump.wf_ok h1 h2 hf
  refine ⟨wf, Dump.once_of h2 h3, fun v => ?_⟩
  have := Dump.value_high wf h4 v
  by_cases hv : v < d.nodes.size
  · exact Nat.lt_of_le_of_lt this.1 (this.2 hv)
  · rw [wf.term_eq, show (d.tables a).node v = _ from Dump.node_beyond hv]
    exact Nat.two_pow_pos 32

end KernelKey

#print axioms KernelKey.Dump.check_right
