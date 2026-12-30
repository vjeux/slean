import RowsOfAFile.Others

/-!
# Constants

`own.rs` makes a constant's row of its object (`constant_in`, `ConstantInfo::map`, `const_row`), and its object is made of the row again (`const_info`, then `Encoder::constant` for the official files and `constant_obj` for an import).
-/

namespace RowsOfAFile

open Out

/-! ## What a constant is -/

/-- `ReducibilityHints`. -/
inductive Hints where
  | opaque_
  | abbrev_
  | regular (height : Nat)
deriving DecidableEq

/-- `ConstantVal`. -/
structure Val (N E : Type) where
  name : N
  params : List N
  type : E

/-- `RecursorRule`. -/
structure Rule (N E C : Type) where
  ctor : N
  fields : C
  rhs : E

/-- `ConstantInfo`, with names, terms and counts of any kind. (`safety` is 0 to 2, a quotient constant's `kind` 0 to 3.) -/
inductive Info_ (N E C : Type) where
  | axiom_ (v : Val N E) (isUnsafe : Bool)
  | defn (v : Val N E) (value : E) (hints : Hints) (safety : Nat) (all : List N)
  | thm (v : Val N E) (value : E) (all : List N)
  | opaque_ (v : Val N E) (value : E) (isUnsafe : Bool) (all : List N)
  | quot (v : Val N E) (kind : Nat)
  | induct (v : Val N E) (params indices : C) (all ctors : List N) (nested : C) (isRec isUnsafe isReflexive : Bool)
  | ctor (v : Val N E) (induct : N) (cidx params fields : C) (isUnsafe : Bool)
  | rec_ (v : Val N E) (all : List N) (params indices motives minors : C) (rules : List (Rule N E C)) (k isUnsafe : Bool)

/-! ## Its object (`Encoder::constant`, `constant_obj`) -/

def valObj (v : Val Obj Obj) : Obj := .ctor 0 [v.name, listObj v.params, v.type] []
def hintsObj : Hints → Obj
  | .opaque_ => .scalar 0
  | .abbrev_ => .scalar 1
  | .regular h => .ctor 2 [] (wholeWords (bytes 4 h))
def ruleObj (r : Rule Obj Obj Nat) : Obj := .ctor 0 [r.ctor, natObj r.fields, r.rhs] []
def bit (b : Bool) : UInt8 := if b then 1 else 0

/-- The value of a `ConstantInfo`, with its number. -/
def infoObj : Info_ Obj Obj Nat → Obj
  | .axiom_ v u => .ctor 0 [.ctor 0 [valObj v] (wholeWords [bit u])] []
  | .defn v e h s all => .ctor 1 [.ctor 0 [valObj v, e, hintsObj h, listObj all] (wholeWords [UInt8.ofNat s])] []
  | .thm v e all => .ctor 2 [.ctor 0 [valObj v, e, listObj all] []] []
  | .opaque_ v e u all => .ctor 3 [.ctor 0 [valObj v, e, listObj all] (wholeWords [bit u])] []
  | .quot v k => .ctor 4 [.ctor 0 [valObj v] (wholeWords [UInt8.ofNat k])] []
  | .induct v np ni all cs nn r u x => .ctor 5 [.ctor 0 [valObj v, natObj np, natObj ni, listObj all, listObj cs, natObj nn] (wholeWords [bit r, bit u, bit x])] []
  | .ctor v i ci np nf u => .ctor 6 [.ctor 0 [valObj v, i, natObj ci, natObj np, natObj nf] (wholeWords [bit u])] []
  | .rec_ v all np ni nmo nmi rules k u => .ctor 7 [.ctor 0 [valObj v, listObj all, natObj np, natObj ni, natObj nmo, natObj nmi, listObj (rules.map ruleObj)] (wholeWords [bit k, bit u])] []

/-! ## What its row says (`const_info`) -/

def rowRefs (p : Reader) (r : Nat) : Option (List Ref) := match p 8 r with
  | some (.value _ _ _ refs) => some refs
  | _ => none
def rowName : Ref → Option Nat
  | .name n => some n
  | _ => none
def rowNames (p : Reader) : Ref → Option (List Nat)
  | .value v => (rowRefs p v).bind fun l => l.mapM rowName
  | _ => none
def rowHints (n : Nat) : Option Hints := if n = 0 then some .opaque_ else if n = 1 then some .abbrev_ else if n - 2 < 2 ^ 32 then some (.regular (n - 2)) else none
def rowRule (p : Reader) : Ref → Option (Rule Nat Nat Nat)
  | .value v => match rowRefs p v with
    | some [.name c, .scalar n, .expr e] => some ⟨c, n, e⟩
    | _ => none
  | _ => none
def rowValue (c : Const) : Option Nat := if c.value = NONE then none else some c.value
def rowExtra (p : Reader) (c : Const) : Option (List Ref) := if c.extra = NONE then none else rowRefs p c.extra

def rowList (p : Reader) (r : Nat) : Option (List Nat) := match p 9 r with
  | some (.list l) => some l
  | _ => none

/-- **`const_info`.** -/
def constInfo (p : Reader) (c : Const) : Option (Info_ Nat Nat Nat) := do
  let params ← rowList p c.params
  let v : Val Nat Nat := ⟨c.name, params, c.type⟩
  match c.kind with
  | 0 => some (.axiom_ v (c.flags != 0))
  | 1 => match ← rowExtra p c with
    | [all, .scalar h] => do
      let h ← rowHints h
      let e ← rowValue c
      let all ← rowNames p all
      if c.flags < 3 then some (.defn v e h c.flags all) else none
    | _ => none
  | 2 => match ← rowExtra p c with
    | [all] => do some (.thm v (← rowValue c) (← rowNames p all))
    | _ => none
  | 3 => match ← rowExtra p c with
    | [all] => do some (.opaque_ v (← rowValue c) (c.flags != 0) (← rowNames p all))
    | _ => none
  | 4 => if c.flags < 4 then some (.quot v c.flags) else none
  | 5 => match ← rowExtra p c with
    | [all, cs, .scalar np, .scalar ni, .scalar nn] => do some (.induct v np ni (← rowNames p all) (← rowNames p cs) nn (c.flags &&& 1 != 0) (c.flags &&& 2 != 0) (c.flags &&& 4 != 0))
    | _ => none
  | 6 => match ← rowExtra p c with
    | [.name i, .scalar ci, .scalar np, .scalar nf] => some (.ctor v i ci np nf (c.flags != 0))
    | _ => none
  | 7 => match ← rowExtra p c with
    | [all, .value rules, .scalar np, .scalar ni, .scalar nmo, .scalar nmi] => do
      let rs ← (← rowRefs p rules).mapM (rowRule p)
      some (.rec_ v (← rowNames p all) np ni nmo nmi rs (c.flags &&& 1 != 0) (c.flags &&& 2 != 0))
    | _ => none
  | _ => none

/-! ## Its parts' objects (`ConstantInfo::map`) -/

section
variable {N E C N' E' C' : Type} (R : N → N' → Prop) (Q : E → E' → Prop) (S : C → C' → Prop)

structure Val.Each (v : Val N E) (w : Val N' E') : Prop where
  name : R v.name w.name
  params : RowsOfAFile.Each R v.params w.params
  type : Q v.type w.type
structure Rule.Each (v : Rule N E C) (w : Rule N' E' C') : Prop where
  ctor : R v.ctor w.ctor
  fields : S v.fields w.fields
  rhs : Q v.rhs w.rhs

/-- Each part of the one belongs to that of the other one, by `V` its value, and nothing else is another. -/
inductive Info_.Each (V : E → E' → Prop) : Info_ N E C → Info_ N' E' C' → Prop where
  | axiom_ {v w u} (h : Val.Each R Q v w) : Each V (.axiom_ v u) (.axiom_ w u)
  | defn {v w e e' x s l l'} (h : Val.Each R Q v w) (he : V e e') (hl : RowsOfAFile.Each R l l') : Each V (.defn v e x s l) (.defn w e' x s l')
  | thm {v w e e' l l'} (h : Val.Each R Q v w) (he : V e e') (hl : RowsOfAFile.Each R l l') : Each V (.thm v e l) (.thm w e' l')
  | opaque_ {v w e e' u l l'} (h : Val.Each R Q v w) (he : V e e') (hl : RowsOfAFile.Each R l l') : Each V (.opaque_ v e u l) (.opaque_ w e' u l')
  | quot {v w k} (h : Val.Each R Q v w) : Each V (.quot v k) (.quot w k)
  | induct {v w a a' b b' l l' m m' c c' x y z} (h : Val.Each R Q v w) (ha : S a a') (hb : S b b') (hl : RowsOfAFile.Each R l l') (hm : RowsOfAFile.Each R m m') (hc : S c c') : Each V (.induct v a b l m c x y z) (.induct w a' b' l' m' c' x y z)
  | ctor {v w i i' a a' b b' c c' u} (h : Val.Each R Q v w) (hi : R i i') (ha : S a a') (hb : S b b') (hc : S c c') : Each V (.ctor v i a b c u) (.ctor w i' a' b' c' u)
  | rec_ {v w l l' a a' b b' c c' d d' r r' x y} (h : Val.Each R Q v w) (hl : RowsOfAFile.Each R l l') (ha : S a a') (hb : S b b') (hc : S c c') (hd : S d d') (hr : RowsOfAFile.Each (Rule.Each R Q S) r r') : Each V (.rec_ v l a b c d r x y) (.rec_ w l' a' b' c' d' r' x y)
end

/-- A name's row and its object, an expression's. -/
def NameTo (K : Beside) (p : Reader) (r : Nat) (o : Obj) : Prop := ∃ h, NameIs K p r o h
def ExprTo (K : Beside) (p : Reader) (r : Nat) (o : Obj) : Prop := ∃ w, ExprIs K p r o w

/-- **The object of a constant's row.** -/
inductive ConstIs (K : Beside) (p : Reader) (c : Const) : Obj → Prop where
  | mk {i : Info_ Nat Nat Nat} {o : Info_ Obj Obj Nat} (says : constInfo p c = some i) (each : i.Each (NameTo K p) (ExprTo K p) Eq (ExprTo K p) o) : ConstIs K p c (infoObj o)


/-! ## The object taken apart (`constant_in`) -/

/-- `iter.map(f).collect::<Result<Vec<_>>>()`. -/
def W.all {K : Beside} {I α β : Type} (f : α → W K I β) : List α → W K I (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← W.all f l
    pure (b :: bs)

/-- `Option::ok_or_else(..)?`. -/
def orNo {α : Type} : Option α → Out α
  | some a => ok a
  | none => no

def Val.all {N E : Type} (v : Val N E) : List N := v.name :: v.params
def Info_.val {N E C : Type} : Info_ N E C → Val N E
  | .axiom_ v _ | .defn v .. | .thm v .. | .opaque_ v .. | .quot v _ | .induct v .. | .ctor v .. | .rec_ v .. => v
/-- Its numbers. -/
def Info_.counts {N E C : Type} : Info_ N E C → List C
  | .induct _ np ni _ _ nn .. => [np, ni, nn]
  | .ctor _ _ ci np nf _ => [ci, np, nf]
  | .rec_ _ _ np ni nmo nmi rules .. => np :: ni :: nmo :: nmi :: rules.map (·.fields)
  | _ => []
/-- What its flags and a definition's height can be. -/
def Hints.Small : Hints → Prop
  | .regular h => h < 2 ^ 32
  | _ => True
def Info_.Small {N E C : Type} : Info_ N E C → Prop
  | .defn _ _ h s _ => h.Small ∧ s < 3
  | .quot _ k => k < 4
  | _ => True
/-- The value of a definition, of a theorem or of an opaque constant. -/
def Info_.value? {N E C : Type} : Info_ N E C → Option E
  | .defn _ e .. | .thm _ e _ | .opaque_ _ e .. => some e
  | _ => none
/-- The same with this value, if it has one. -/
def Info_.giving {N E C : Type} (i : Info_ N E C) (e : Option E) : Info_ N E C := match i, e with
  | .defn v _ h s all, some e => .defn v e h s all
  | .thm v _ all, some e => .thm v e all
  | .opaque_ v _ u all, some e => .opaque_ v e u all
  | i, _ => i
def Const.giving (c : Const) : Option Nat → Const
  | some e => { c with value := e }
  | none => c

section
variable {K : Beside} {I : Type} [DecidableEq I] (g : Graph I)

/-- Whether an object's scalars are these `n` bytes of its type's and what fills up the word. -/
def hasFlags (n : Nat) (b : Bytes) : Bool := decide (n ≤ b.length ∧ b.length ≤ n + (8 - n % 8) % 8) && (b.drop n).all (· = 0)

/-- `ctor_in`, with scalars that are its type's (`hasFlags`). -/
def ctorIn (c : Child I) (n flags : Nat) : Out (Nat × List (Child I) × Bytes) := do
  let x ← orNo (← ctor g c n)
  if hasFlags flags x.2.2 then ok x else no
/-- `one`. -/
def oneIn (c : Child I) (n flags : Nat) : Out (List (Child I) × Bytes) := do
  let x ← ctorIn g c n flags
  if x.1 = 0 then ok x.2 else no
/-- `byte`, `flag`. -/
def byteIn (b : Bytes) (i : Nat) : Out Nat := do ok (← orNo b[i]?).toNat
def flagIn (b : Bytes) (i : Nat) : Out Bool := do
  let x ← byteIn b i
  if x = 0 then ok false else if x = 1 then ok true else no
/-- `list_in`. -/
def listIn (rounds : Nat) (c : Child I) : W K I (List (Child I)) := do W.lift (orNo (← list g rounds c []))
def hintsIn (c : Child I) : Out Hints := if c = .scalar 0 then ok .opaque_ else if c = .scalar 1 then ok .abbrev_ else do
  let x ← ctorIn g c 0 4
  if x.1 = 2 then ok (.regular (le (x.2.2.take 4))) else no
def ruleIn (c : Child I) : Out (Rule (Child I) (Child I) (Child I)) := do
  match (← oneIn g c 3 0).1 with
  | [n, k, e] => ok ⟨n, k, e⟩
  | _ => panics

/-- How many fields and how many flags the value of a `ConstantInfo` has, by its kind. -/
def kindShape : Nat → Option (Nat × Nat)
  | 0 | 4 => some (1, 1)
  | 1 => some (4, 1)
  | 2 => some (3, 0)
  | 3 => some (3, 1)
  | 5 => some (6, 3)
  | 6 => some (5, 1)
  | 7 => some (7, 2)
  | _ => none

/-- `ConstantVal { .. }` in `constant_in`. -/
def valIn (rounds : Nat) (c : Child I) : W K I (Val (Child I) (Child I)) := do
  match (← W.lift (oneIn g c 3 0)).1 with
  | [n, ps, t] => do pure ⟨n, ← listIn g rounds ps, t⟩
  | _ => W.lift panics

/-- **`constant_in`.** -/
def constantIn (rounds : Nat) (c : Child I) : W K I (Info_ (Child I) (Child I) (Child I)) := do
  let info ← W.lift (ctorIn g c 1 0)
  let shape ← W.lift (orNo (kindShape info.1))
  let of ← W.lift (oneIn g (info.2.1.headD (.scalar 0)) shape.1 shape.2)
  match info.1, of.1 with
  | 0, [v] => do pure (.axiom_ (← valIn g rounds v) (← W.lift (flagIn of.2 0)))
  | 1, [v, e, h, all] => do
    let v ← valIn g rounds v
    let h ← W.lift (hintsIn g h)
    let s ← W.lift (byteIn of.2 0)
    let all ← listIn g rounds all
    if s < 3 then pure (.defn v e h s all) else W.lift no
  | 2, [v, e, all] => do pure (.thm (← valIn g rounds v) e (← listIn g rounds all))
  | 3, [v, e, all] => do pure (.opaque_ (← valIn g rounds v) e (← W.lift (flagIn of.2 0)) (← listIn g rounds all))
  | 4, [v] => do
    let v ← valIn g rounds v
    let k ← W.lift (byteIn of.2 0)
    if k < 4 then pure (.quot v k) else W.lift no
  | 5, [v, np, ni, all, cs, nn] => do
    let v ← valIn g rounds v
    let all ← listIn g rounds all
    let cs ← listIn g rounds cs
    pure (.induct v np ni all cs nn (← W.lift (flagIn of.2 0)) (← W.lift (flagIn of.2 1)) (← W.lift (flagIn of.2 2)))
  | 6, [v, i, ci, np, nf] => do pure (.ctor (← valIn g rounds v) i ci np nf (← W.lift (flagIn of.2 0)))
  | 7, [v, all, np, ni, nmo, nmi, rules] => do
    let v ← valIn g rounds v
    let rules ← listIn g rounds rules
    let all ← listIn g rounds all
    let rules ← W.all (fun r => W.lift (ruleIn g r)) rules
    pure (.rec_ v all np ni nmo nmi rules (← W.lift (flagIn of.2 0)) (← W.lift (flagIn of.2 1)))
  | _, _ => W.lift panics

/-! ## Its parts' rows (`Own::constant`: `ConstantInfo::map`, `const_row`) -/

/-- `Own::name`, `Own::expr`, and `count` there. -/
def nameNo (rounds : Nat) (c : Child I) : W K I Nat := do W.lift (orNo (← name g rounds c))
def exprNo (rounds : Nat) (c : Child I) : W K I Nat := do W.lift (orNo (← expr g rounds c))
def countNo (c : Child I) : Out Nat := do orNo (← smallNat g c)

def mapVal (rounds : Nat) (v : Val (Child I) (Child I)) : W K I (Val Nat Nat) := do
  let n ← nameNo g rounds v.name
  let ps ← W.all (nameNo g rounds) v.params
  let t ← exprNo g rounds v.type
  pure ⟨n, ps, t⟩
def mapRule (rounds : Nat) (r : Rule (Child I) (Child I) (Child I)) : W K I (Rule Nat Nat Nat) := do
  let n ← nameNo g rounds r.ctor
  let k ← W.lift (countNo g r.fields)
  let e ← exprNo g rounds r.rhs
  pure ⟨n, k, e⟩

/-- `c.map(&mut rows)`. (Its value is kept for later.) -/
def mapInfo (rounds : Nat) : Info_ (Child I) (Child I) (Child I) → W K I (Info_ Nat Nat Nat)
  | .axiom_ v u => do pure (.axiom_ (← mapVal g rounds v) u)
  | .defn v _ h s all => do pure (.defn (← mapVal g rounds v) NONE h s (← W.all (nameNo g rounds) all))
  | .thm v _ all => do pure (.thm (← mapVal g rounds v) NONE (← W.all (nameNo g rounds) all))
  | .opaque_ v _ u all => do pure (.opaque_ (← mapVal g rounds v) NONE u (← W.all (nameNo g rounds) all))
  | .quot v k => do pure (.quot (← mapVal g rounds v) k)
  | .induct v np ni all cs nn r u x => do
    let v ← mapVal g rounds v
    let np ← W.lift (countNo g np)
    let ni ← W.lift (countNo g ni)
    let all ← W.all (nameNo g rounds) all
    let cs ← W.all (nameNo g rounds) cs
    let nn ← W.lift (countNo g nn)
    pure (.induct v np ni all cs nn r u x)
  | .ctor v i ci np nf u => do
    let v ← mapVal g rounds v
    let i ← nameNo g rounds i
    let ci ← W.lift (countNo g ci)
    let np ← W.lift (countNo g np)
    let nf ← W.lift (countNo g nf)
    pure (.ctor v i ci np nf u)
  | .rec_ v all np ni nmo nmi rules k u => do
    let v ← mapVal g rounds v
    let all ← W.all (nameNo g rounds) all
    let np ← W.lift (countNo g np)
    let ni ← W.lift (countNo g ni)
    let nmo ← W.lift (countNo g nmo)
    let nmi ← W.lift (countNo g nmi)
    let rules ← W.all (mapRule g rounds) rules
    pure (.rec_ v all np ni nmo nmi rules k u)

/-- `hints_scalar`, `name_array`, `count` and `ctor` in `const_row`. -/
def hintsNo : Hints → Nat
  | .opaque_ => 0
  | .abbrev_ => 1
  | .regular h => 2 + h
def nameArray (ns : List Nat) : W K I Ref := Ref.value <$> row 8 (.value ARRAY 0 [] (ns.map .name))
def countRef (n : Nat) : Out Ref := if n < 2 ^ 63 then ok (.scalar n) else no
def ownRow (kind : Nat) (refs : List Ref) : W K I Nat := row 8 (.value CTOR kind [] refs)
def ruleRow (r : Rule Nat Nat Nat) : W K I Ref := do
  let k ← W.lift (countRef r.fields)
  Ref.value <$> ownRow 0 [.name r.ctor, k, .expr r.rhs]
def bitNo (b : Bool) : Nat := if b then 1 else 0

/-- The end of `const_row`: its kind, its flags, its value and its kind's own fields. -/
def constOwn : Info_ Nat Nat Nat → W K I (Nat × Nat × Nat × Nat)
  | .axiom_ _ u => pure (0, bitNo u, NONE, NONE)
  | .defn _ e h s all => do
    let all ← nameArray all
    let x ← ownRow 1 [all, .scalar (hintsNo h)]
    pure (1, s, e, x)
  | .thm _ e all => do
    let all ← nameArray all
    let x ← ownRow 2 [all]
    pure (2, 0, e, x)
  | .opaque_ _ e u all => do
    let all ← nameArray all
    let x ← ownRow 3 [all]
    pure (3, bitNo u, e, x)
  | .quot _ k => pure (4, k, NONE, NONE)
  | .induct _ np ni all cs nn r u x => do
    let all ← nameArray all
    let cs ← nameArray cs
    let np ← W.lift (countRef np)
    let ni ← W.lift (countRef ni)
    let nn ← W.lift (countRef nn)
    let own ← ownRow 5 [all, cs, np, ni, nn]
    pure (5, bitNo r ||| bitNo u <<< 1 ||| bitNo x <<< 2, NONE, own)
  | .ctor _ i ci np nf u => do
    let ci ← W.lift (countRef ci)
    let np ← W.lift (countRef np)
    let nf ← W.lift (countRef nf)
    let own ← ownRow 6 [.name i, ci, np, nf]
    pure (6, bitNo u, NONE, own)
  | .rec_ _ all np ni nmo nmi rules k u => do
    let all ← nameArray all
    let rules ← W.all ruleRow rules
    let rules ← Ref.value <$> row 8 (.value ARRAY 0 [] rules)
    let np ← W.lift (countRef np)
    let ni ← W.lift (countRef ni)
    let nmo ← W.lift (countRef nmo)
    let nmi ← W.lift (countRef nmi)
    let own ← ownRow 7 [all, rules, np, ni, nmo, nmi]
    pure (7, bitNo k ||| bitNo u <<< 1, NONE, own)

/-- **`const_row`.** -/
def constRow (i : Info_ Nat Nat Nat) : W K I Const := do
  let params ← row 9 (.list i.val.params)
  let own ← constOwn i
  pure ⟨i.val.name, own.1, own.2.1, params, i.val.type, own.2.2.1, own.2.2.2⟩

/-- **`Own::constant`:** the row, and the value that's still to come. -/
def constant (rounds : Nat) (c : Child I) : W K I (Const × Option (Child I)) := do
  let c ← constantIn g rounds c
  pure (← constRow (← mapInfo g rounds c), c.value?)

end

end RowsOfAFile
