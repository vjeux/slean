import KernelDecide.Table
/-!
# The checker for a function's code: slots and steps, by numbers

What the checker knows of a function's slots and variables, as the maker had it, with each term by its number. Each step that makes no code is taken here again; what it comes to is by
`MStep`.
-/
namespace Rules
variable {O : Type}

/-- What's known of a slot (`Val`), its term by its number. -/
inductive Know where
  | var (x : Nat)
  | term (e : Nat) (env : List Nat)
  | made (e : Nat) (env : List Nat) (c : Nat) (its : List Nat)
  deriving Repr, Inhabited, DecidableEq

def Know.up (t : Table) : Know → Val
  | .var x => .var x
  | .term e env => .term (t.tm e) env
  | .made e env c its => .made (t.tm e) env c its

/-- What's looked at. -/
inductive Eye where
  | term (e : Nat) (env : List Nat)
  | slot (s : Nat)
  deriving Repr, Inhabited, DecidableEq

def Eye.up (t : Table) : Eye → Look_
  | .term e env => .term (t.tm e) env
  | .slot s => .slot s

deriving instance Repr, DecidableEq for Fact
deriving instance Repr, DecidableEq for Frame

/-- The slots, and what's known of variables: the newest first. -/
structure Knows_ where
  vals : Array Know
  facts : List Fact
  /-- What each slot stands for, as it was made. -/
  terms : Array Know
  deriving Repr, Inhabited

def Knows_.up (t : Table) (S : Knows_) : Slots := ⟨S.vals.toList.map (Know.up t), S.facts, S.terms.toList.map (Know.up t)⟩
def Knows_.push (S : Knows_) (k : Know) : Knows_ := { S with vals := S.vals.push k, terms := S.terms.push k }
def Knows_.set (S : Knows_) (s : Nat) (k : Know) : Knows_ := { S with vals := S.vals.setIfInBounds s k }
def Knows_.add (S : Knows_) (f : Fact) : Knows_ := { S with facts := f :: S.facts }

theorem up_get {t : Table} {S : Knows_} {s : Nat} {k : Know} (h : S.vals[s]? = some k) : (S.up t).vals[s]? = some (k.up t) := by
  simp [Knows_.up, List.getElem?_map, h]

theorem up_term {t : Table} {S : Knows_} {s : Nat} {k : Know} (h : S.terms[s]? = some k) : (S.up t).terms[s]? = some (k.up t) := by
  simp [Knows_.up, List.getElem?_map, h]

theorem up_push (t : Table) (S : Knows_) (k : Know) : (S.push k).up t = (S.up t).push (k.up t) := by simp [Knows_.up, Knows_.push, Slots.push]

theorem up_set (t : Table) (S : Knows_) (s : Nat) (k : Know) : (S.set s k).up t = (S.up t).set s (k.up t) := by
  simp [Knows_.up, Knows_.set, Slots.set, List.map_set]

theorem up_size (t : Table) (S : Knows_) : (S.up t).length = S.vals.size := by simp [Knows_.up, Slots.length]

/-- A constant as the maker asks for it (`World::info`). -/
inductive Kind_ where
  | induct (ctors : List Nat)
  | ctor (induct cidx params fields : Nat)
  /-- With its rules' right sides, as they're declared. -/
  | recursor (r : Recursor) (sides : List Nat)
  | defn (value : Nat) (abbrev_ : Bool)
  | thm
  | axiom_
  /-- One of `Quot`'s. -/
  | quot
  | other
  deriving Inhabited

structure Const_ where
  kind : Kind_
  /-- Its declared type. -/
  type : Nat
  deriving Inhabited

/-- All that the checker goes by. What the proof needs of it is said beside each part; the rest only decides which way is tried. -/
structure Book (O : Type) where
  t : Table
  good : t.good = true
  E : World O
  P : Program Nat O
  terms : Nat → CTm
  /-- The number of a closed term's term. -/
  termOf : Nat → Nat
  termOf_ok : ∀ k, (terms k).1 = t.tm (termOf k)
  fns : Nat → Fn
  /-- A definition's value at these levels, by its number; a rule's side; a declared type. -/
  value : Nat → Nat → Option Nat
  value_ok : ∀ {c ls v}, value c ls = some v → E.value c ls = some (t.tm v)
  side : Nat → Nat → Nat → Option Nat
  side_ok : ∀ {c j ls v}, side c j ls = some v → E.side c j ls = some (t.tm v)
  type : Nat → Nat → Option Nat
  type_ok : ∀ {c ls v}, type c ls = some v → E.type c ls = some (t.tm v)
  /-- What a function stands for, with its term by its number. -/
  whose : Nat → Option (Nat × Nat × Nat ⊕ Nat × List Nat × Nat)
  whose_ok : ∀ {f w}, whose f = some w → match w with
    | .inl (c, ls, n) => fns f = .const c ls n
    | .inr (e, named, lams) => fns f = .term (t.tm e) named lams
  /-- The constants, by their names' numbers. -/
  info : Nat → Option Const_
  /-- The function of a term with so many arguments, of a constant at its levels. -/
  termFun : Nat → Nat → Option Nat
  constFun : Nat → Nat → Option Nat
  /-- `String`, if it's Lean's own: whose constructor a text's is. -/
  string : Option Nat
  /-- Whether the level is 0 as it stands: the maker takes nothing else for a proposition by its name. (`E.isZero`: whether it's 0 whatever its parameters are.) -/
  is0 : Nat → Bool
  is0_ok : ∀ {l}, is0 l = true → E.isZero l = true

/-- A term's number with what it stands for, taken apart. -/
theorem view_tm {t : Table} {e : Nat} {n : Node} (h : t.view e = n) : t.tm e = n.tm t.tm := by rw [t.tm_eq, h]

/-- The slot of a term: a variable's, or a new one (`slot_of`). -/
def slotFor (t : Table) (named : List Nat) (S : Knows_) (e : Nat) (env : List Nat) : Nat × Knows_ := match t.view e with
  | .bvar i => match slotOf named env i with
    | some s => (s, S)
    | none => (S.vals.size, S.push (.term e env))
  | _ => (S.vals.size, S.push (.term e env))

theorem slotFor_ok (t : Table) (named : List Nat) (S : Knows_) (e : Nat) (env : List Nat) :
    SlotOf named (S.up t) (t.tm e) env (slotFor t named S e env).1 ((slotFor t named S e env).2.up t) := by
  have fresh : SlotOf named (S.up t) (t.tm e) env S.vals.size ((S.push (.term e env)).up t) := by
    rw [up_push, ← up_size t S]; exact .new
  unfold slotFor
  split
  · rename_i i h
    split
    · rename_i s hs; exact .known (view_tm h) hs
    · exact fresh
  · exact fresh

def slotsFor (t : Table) (named env : List Nat) : Knows_ → List Nat → List Nat × Knows_
  | S, [] => ([], S)
  | S, e :: es => ((slotFor t named S e env).1 :: (slotsFor t named env (slotFor t named S e env).2 es).1, (slotsFor t named env (slotFor t named S e env).2 es).2)

theorem slotsFor_ok (t : Table) (named env : List Nat) : ∀ (es : List Nat) (S : Knows_),
    SlotsOf named env (S.up t) (es.map t.tm) (slotsFor t named env S es).1 ((slotsFor t named env S es).2.up t)
  | [], _ => .nil
  | e :: es, S => .cons (slotFor_ok t named S e env) (slotsFor_ok t named env es _)

/-- A term's head and its arguments, the first one first (`app_spine`). -/
def Table.spine (t : Table) : Nat → Nat → List Nat → Nat × List Nat
  | n + 1, e, as => match t.view e with
    | .app f a => t.spine n f (a :: as)
    | _ => (e, as)
  | 0, e, as => (e, as)

theorem Table.spine_eq (t : Table) : ∀ (n e : Nat) (as : List Nat), (t.tm (t.spine n e as).1).apps ((t.spine n e as).2.map t.tm) = (t.tm e).apps (as.map t.tm)
  | 0, _, _ => rfl
  | n + 1, e, as => by
    simp only [Table.spine]
    split
    · rename_i f a h
      rw [t.spine_eq n f (a :: as), view_tm h]; rfl
    · rfl

/-- A term that's a constant with arguments as it stands there. -/
def Table.const? (t : Table) (e : Nat) : Option (Nat × Nat × List Nat) := match t.view (t.spine (e + 1) e []).1 with
  | .const c ls => some (c, ls, (t.spine (e + 1) e []).2)
  | _ => none

theorem Table.const_ok {t : Table} {e c ls : Nat} {as : List Nat} (h : t.const? e = some (c, ls, as)) : t.tm e = (Tm.const c ls).apps (as.map t.tm) := by
  unfold Table.const? at h
  split at h
  · rename_i c' ls' hs
    cases h
    have eq := t.spine_eq (e + 1) e []
    rw [view_tm hs] at eq
    exact eq.symm
  · cases h

/-- The constructor that a slot is (`as_con`). `skip`: what the maker leaves out (numbers' constructors, and those of propositions). -/
def asCon (B : Book O) (skip : Nat → Nat → Bool) (named : List Nat) (S : Knows_) (s : Nat) : Option (Nat × List Nat × Knows_) := match S.vals[s]? with
  | some (.var x) => (S.facts.reverse.findSome? fun | .con y c its => if y = x then some (c, its) else none | _ => none).map fun (c, its) => (c, its, S)
  | some (.made _ _ c its) => some (c, its, S)
  | some (.term e env) => match B.t.const? e with
    | some (c, ls, as) => match B.E.ctor c with
      | some (_, np, nf) => if as.length = np + nf ∧ skip c ls = false then
          some (c, (slotsFor B.t named env S (as.drop np)).1, (slotsFor B.t named env S (as.drop np)).2.set s (.made e env c (slotsFor B.t named env S (as.drop np)).1))
        else none
      | none => none
    | none => none
  | none => none

theorem asCon_ok {B : Book O} {skip : Nat → Nat → Bool} (hs : ∀ {c ls}, skip c ls = false → ¬B.E.Succ c ls) {named : List Nat} {S S' : Knows_} {s c : Nat} {its : List Nat}
    (h : asCon B skip named S s = some (c, its, S')) :
    AsCon B.E named (S.up B.t) s c its (S'.up B.t) := by
  unfold asCon at h
  split at h
  · rename_i x e
    obtain ⟨⟨c', its'⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h1
    have hf := List.mem_reverse.1 hf
    split at h2
    · split at h2
      · rename_i hy; cases h2; subst hy; exact .known (up_get e) hf
      · cases h2
    · cases h2
  · rename_i e; cases h; exact .made (up_get e)
  · rename_i e env he
    split at h
    · rename_i c' ls as hv
      split at h
      · rename_i t np nf hc
        split at h
        · rename_i l
          obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ _ = its ∧ _ = S' := by simpa using h
          rw [up_set]
          have := slotsFor_ok B.t named env (as.drop np) S
          rw [List.map_drop] at this
          exact .term (up_get he) (Table.const_ok hv) hc (hs l.2) (by simpa using l.1) this
        · cases h
      · cases h
    · cases h
  · cases h

/-- What's looked at, what becomes of it, and what the checker knows. -/
structure Spot where
  at_ : Eye
  ctx : List Frame
  S : Knows_
  deriving Repr, Inhabited

/-- One step more, or some, from one spot to another. -/
def Walks (B : Book O) (named : List Nat) (a b : Spot) : Prop := Walk B.E named (a.at_.up B.t) a.ctx (a.S.up B.t) (b.at_.up B.t) b.ctx (b.S.up B.t)

theorem Walks.one {B : Book O} {named : List Nat} {a b : Spot} (h : MStep B.E named (a.at_.up B.t) a.ctx (a.S.up B.t) (b.at_.up B.t) b.ctx (b.S.up B.t)) : Walks B named a b :=
  .more .none h

/-- Where the field `i`, of the structure `t`, of the variable `x` was put before: the oldest one (`taken.iter().find`). -/
def takenOf (S : Knows_) (x i t : Nat) : Option Nat :=
  S.facts.reverse.findSome? fun | .field x' i' t' y => if x' = x ∧ i' = i ∧ t' = t then some y else none | _ => none

theorem takenOf_ok {S : Knows_} {x i t y : Nat} (h : takenOf S x i t = some y) : .field x i t y ∈ S.facts := by
  obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h
  have hf := List.mem_reverse.1 hf
  split at h2
  · split at h2
    · rename_i hy; cases h2; obtain ⟨rfl, rfl, rfl⟩ := hy; exact hf
    · cases h2
  · cases h2

/-- The step that a slot is looked at through (`step_field`). It can have found out something of the slot where there's none. -/
def stepSlot (B : Book O) (skip : Nat → Nat → Bool) (named : List Nat) (s : Nat) (ctx : List Frame) (S : Knows_) : Option (Knows_ × Option Spot) := match ctx with
  | .proj t i :: ctx => match asCon B skip named S s with
    | some (c, its, S') => match B.E.ctor c, its[i]? with
      | some (t', _, _), some x => if t' = t ∧ t ≠ B.E.quotient then some (S', some ⟨.slot x, ctx, S'⟩) else some (S', none)
      | _, _ => some (S', none)
    | none => match S.vals[s]? with
      | some (.var x) => (takenOf S x i t).map fun y => (S, some ⟨.slot S.vals.size, ctx, S.push (.var y)⟩)
      | _ => none
  | _ => none

theorem stepSlot_ok {B : Book O} {skip : Nat → Nat → Bool} (hs : ∀ {c ls}, skip c ls = false → ¬B.E.Succ c ls) {named : List Nat} {s : Nat} {ctx : List Frame} {S S' : Knows_} {n : Option Spot}
    (h : stepSlot B skip named s ctx S = some (S', n)) : match n with
      | some n => Walks B named ⟨.slot s, ctx, S⟩ n
      | none => Walks B named ⟨.slot s, ctx, S⟩ ⟨.slot s, ctx, S'⟩ := by
  cases ctx with
  | nil => simp [stepSlot] at h
  | cons f ctx =>
  cases f with
  | arg => simp [stepSlot] at h
  | proj t i =>
  simp only [stepSlot] at h
  cases hc : asCon B skip named S s with
  | some r =>
    obtain ⟨c, its, S1⟩ := r
    rw [hc] at h
    have hc := asCon_ok hs hc
    dsimp only at h
    split at h
    · rename_i t' np nf x h3 h4
      split at h
      · rename_i ht
        obtain ⟨rfl, rfl⟩ : S1 = S' ∧ some _ = n := by simpa using h
        obtain ⟨ht, nq⟩ := ht
        subst ht
        exact .one (.field hc h3 nq h4)
      · obtain ⟨rfl, rfl⟩ : S1 = S' ∧ none = n := by simpa using h
        exact .one (.look hc)
    · obtain ⟨rfl, rfl⟩ : S1 = S' ∧ none = n := by simpa using h
      exact .one (.look hc)
  | none =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i x hx
      obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have := MStep.taken (E := B.E) (named := named) (ctx := ctx) (S := S.up B.t) (up_get (t := B.t) hx) (takenOf_ok hy)
      rw [up_size] at this
      refine .one ?_
      simp only [up_push]
      exact this
    · cases h

end Rules
