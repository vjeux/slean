import KernelKey.Tables
import Std.Data.HashSet
/-!
# Whether two values are one term: the kernel's own steps

`Vk::same_term` and what it calls (`engines/slean-kernel/src/nbe/same.rs`), step by step: names and order are the code's. What isn't in
the code is said where it stands. A step limit takes the place of the code's guard for its stack: a run that ends has an answer, and
nothing is said of one that doesn't. The code can go on after such an end with the hashes and keys that it had found by then: it keeps each
once it's finished, so those are what other calls would have found. `Tie.lean` runs these functions beside the kernel, on what the kernel
compared.
-/

namespace KernelKey

/-- A variable bound around the place being read, with the number of binders outside its own, and which binder it is among all that
were entered. -/
structure Bound where
  x : V
  outside : Nat
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Binders`: the innermost first. -/
structure Binders where
  vars : List Bound := []
  now : Nat := 0
  entered : Nat := 0
  deriving Repr, Inhabited

namespace Binders

/-- Whether a value made as `v` may name one of them (a value names only variables made before it). -/
def mayBeIn (b : Binders) (v : V) (isOpen : Bool) : Bool := isOpen && b.vars.any fun c => decide (c.x ≤ v)

/-- The binders whose variables a value made as `v` may name, by the innermost of them. -/
def around (b : Binders) (v : V) (isOpen : Bool) : Nat :=
  if isOpen then ((b.vars.find? fun c => decide (c.x ≤ v)).map (·.id)).getD 0 else 0

/-- Enters a binder of the variable `x`, `outside` binders around it. -/
def enter (b : Binders) (x : V) (outside : Nat) : Binders :=
  { vars := ⟨x, outside, b.entered + 1⟩ :: b.vars, now := b.entered + 1, entered := b.entered + 1 }

/-- Leaves the innermost, `outer` being what `now` was before it. -/
def leave (b : Binders) (outer : Nat) : Binders := { b with vars := b.vars.tail, now := outer }

/-- The binder that binds `x`, the innermost one if there are more. -/
def binds (b : Binders) (x : V) : Option Bound := b.vars.find? fun c => c.x == x

end Binders

/-- `At`: a place in the term a value stands for. -/
inductive At
  /-- A value without its last `k` arguments. -/
  | value (v : V) (k : Nat)
  /-- A term of the closure `i` of the side, under `d` of its binders. -/
  | term (e : ExprId) (i d : Nat)
  /-- One whose loose variables are its closure's own binders', under the closure's substitution. -/
  | fixed (e : ExprId) (sub : SubId)
  /-- The variable of a binder around the place. -/
  | bound (i : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A closure entered: its environment and substitution. The other two aren't in the code: the innermost binder and the number of binders
around the place where it was entered, which the proof goes by. -/
structure Entered where
  env : EnvId
  sub : SubId
  now : Nat
  outside : Nat
  deriving Repr, Inhabited

/-- One of the two terms being compared. -/
structure Side where
  b : Binders := {}
  closures : Array Entered := #[]
  deriving Repr, Inhabited

def Side.sub (s : Side) (i : Nat) : SubId := (s.closures[i]?.map (·.sub)).getD 0
def Side.env (s : Side) (i : Nat) : EnvId := (s.closures[i]?.map (·.env)).getD 0

/-- A pair of places with what decides beside them whether their terms are one (`Vk::places`). -/
structure Places where
  x : At
  y : At
  depth : Nat
  ax : Nat
  ay : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- What a comparison has: its two sides, the pairs found equal so far, and what the checker keeps of keys, of any kind `K`. -/
structure State (K : Type) where
  a : Side := {}
  b : Side := {}
  steps : Nat := 0
  equal : Std.HashSet Places := {}
  keys : K

/-- `Leaf`. -/
inductive ViewLeaf
  | bound (i : Nat)
  | fvar (i : Nat)
  | leaf (l : Leaf)
  deriving DecidableEq, Repr, Inhabited

/-- What stands at a place, with the places of its parts; of a binder the variable that a type made by the checker binds. -/
inductive View
  | leaf (l : ViewLeaf)
  | app (f a : At)
  | binder (k : Kind) (t b : At) (x : Option V)
  | letE (dep : Bool) (t v b : At) (x : Option V)
  | proj (s i : Nat) (x : At)
  | data (m : Nat) (x : At)
  deriving DecidableEq, Repr, Inhabited


variable (tb : Tables)

/-- The place of `e`, whose loose variables are its closure's own binders', under `sub`. -/
def Tables.fixed (e : ExprId) (sub : SubId) : At := .fixed e (if tb.params e then sub else 0)

/-- The place of `e`, a part of the term at `x`, under `more` binders of that term's. (A value's parts are values.) -/
def Tables.part (x : At) (e : ExprId) (more : Nat) : At :=
  match x with
  | .term _ i d => .term e i (d + more)
  | .fixed _ sub => tb.fixed e sub
  | x => x

/-- The place `x` past what stands for another place: a term's variable for its environment's value (this one), an application without
arguments left for its head and a variable for the binder that binds it (the next). -/
def Tables.resolveTerm (x : At) (s : Side) : Option At :=
  match x with
  | .term e i d =>
    if tb.range e ≤ d then some (tb.fixed e (s.sub i))
    else match tb.shape e with
      | .bvar k => (tb.env (s.env i) (k - d)).map fun v => .value v 0
      | _ => some x
  | _ => some x

/-- The value whose term is that of `v` without its last `k` arguments, if a value alone says it. -/
def Tables.without (v : V) (k : Nat) : Option V :=
  match tb.node v with
  | .app h _ _ n => if n = k then some h else if k = 0 then some v else none
  | _ => if k = 0 then some v else none

def Tables.resolveBound (x : At) (s : Side) (depth : Nat) : At :=
  match x with
  | .fixed e _ => match tb.shape e with
    | .bvar k => .bound k
    | _ => x
  | .value v k => match tb.without v k with
    | none => x
    | some v => match tb.node v, s.b.binds v with
      | .fvar _, some c => .bound (depth - 1 - c.outside)
      | _, _ => .value v 0
  | _ => x

def Tables.resolve (x : At) (s : Side) (depth : Nat) : Option At :=
  (tb.resolveTerm x s).map fun x => tb.resolveBound x s depth

/-- What stands at the place `x`, whose term is `e` under `sub`. -/
def Tables.viewTerm (x : At) (e : ExprId) (sub : SubId) : Option View :=
  match tb.shape e with
  | .app f a => some (.app (tb.part x f 0) (tb.part x a 0))
  | .binder k t b => some (.binder k (tb.part x t 0) (tb.part x b 1) none)
  | .letE dep t v b => some (.letE dep (tb.part x t 0) (tb.part x v 0) (tb.part x b 1) none)
  | .proj s i y => some (.proj s i (tb.part x y 0))
  | .data m y => some (.data (tb.canon m) (tb.part x y 0))
  | .leaf l => some (.leaf (.leaf (tb.subst sub l)))
  | .bvar _ => none

/-- What stands at the place `x` of `s`, under `depth` binders. (`depth` isn't in the code: a closure entered keeps it for the proof.) -/
def Tables.view (x : At) (s : Side) (depth : Nat) : Option (View × Side) :=
  match x with
  | .bound k => some (.leaf (.bound k), s)
  | .term e i _ => (tb.viewTerm x e (s.sub i)).map fun w => (w, s)
  | .fixed e sub => (tb.viewTerm x e sub).map fun w => (w, s)
  | .value v k => match tb.node v with
    | .app _ before own _ =>
      if k < own.length then
        (own[own.length - 1 - k]?).map fun arg =>
          let f := match before with
            | some b => if k + 1 = own.length then .value b 0 else .value v (k + 1)
            | none => .value v (k + 1)
          (.app f (.value arg 0), s)
      else none
    | .leaf l => some (.leaf (.leaf l), s)
    | .fvar i => some (.leaf (.fvar i), s)
    | .unread => none
    | .proj p i y => some (.proj p i (.value y 0), s)
    | .data m y => some (.data (tb.canon m) (.value y 0), s)
    | .typed k y dom body => some (.binder k (.value dom 0) (.value body 0) y, s)
    | .letTyped y ty val body => some (.letE false (.value ty 0) (.value val 0) (.value body 0) (some y), s)
    | .closure e env sub =>
      let i := s.closures.size
      let s := { s with closures := s.closures.push ⟨env, sub, s.b.now, depth⟩ }
      (tb.viewTerm (.term e i 0) e sub).map fun w => (w, s)

/-- Whether the place names the variables around it by their indices. -/
def At.byIndex : At → Bool
  | .fixed .. | .bound _ => true
  | _ => false

def Tables.aroundAt (x : At) (s : Side) : Nat :=
  match x with
  | .value v _ => s.b.around v (tb.isOpen v)
  | _ => 0

/-- The places `x` of `a` and `y` of `b`, with what decides beside them whether their terms are one. -/
def Tables.places (x : At) (a : Side) (y : At) (b : Side) (depth : Nat) : Places :=
  { x, y, depth := if x.byIndex = y.byIndex then 0 else depth, ax := tb.aroundAt x a, ay := tb.aroundAt y b }

/-- Under one more binder of `s`, with its variable. -/
def Side.under (s : Side) (x : Option V) (depth : Nat) : Side :=
  match x with
  | some x => { s with b := s.b.enter x depth }
  | none => s

def Side.back (s : Side) (x : Option V) (outer : Nat) : Side :=
  match x with
  | some _ => { s with b := s.b.leave outer }
  | none => s

/-! ## Values that are made -/

/-- The application of `f`, the value that it goes on from or its head, to `args` (`Vk::mk_apps`), looked at. -/
def Tables.mkApps (f : V) (args : List V) : Option V :=
  (tb.findApp f args).bind fun k => match tb.node k with
    | .app h before own _ => if before.getD h = f ∧ own = args then some k else none
    | _ => none

def Tables.mkProj (s i : Nat) (x : V) : Option V :=
  (tb.findProj s i x).bind fun k => if tb.node k = .proj s i x then some k else none

def Tables.mkData (m : Nat) (x : V) : Option V :=
  (tb.findData m x).bind fun k => if tb.node k = .data m x then some k else none

def Tables.mkLeaf (l : Leaf) : Option V :=
  (tb.findLeaf l).bind fun k => if tb.node k = .leaf l then some k else none

/-- The value of a binder's term that needs no environment: it has the empty one, whose number is 0. -/
def Tables.mkClosure (e : ExprId) (sub : SubId) : Option V :=
  (tb.findClosure e sub).bind fun k => if tb.node k = .closure e 0 sub then some k else none

/-- The application of `f`, which is none itself, to `args`, however many: in parts of `spinePart` (`Vk::mk_long_spine`). -/
def Tables.mkSpine (tb : Tables) (f : V) (args : List V) : Option V :=
  if _h : args = [] then some f
  else (tb.mkApps f (args.take spinePart)).bind fun f => tb.mkSpine f (args.drop spinePart)
termination_by args.length
decreasing_by
  have : 0 < args.length := List.length_pos_iff.2 (by assumption)
  simp only [List.length_drop, spinePart]
  omega

/-- `eval` of the term `e` of the store without loose variables, under `sub`, applied to `args`, which stand around it. (The code finds an
application's head first and then its arguments, this one the other way round. No value has another one's number for that, once all are there;
and what the code remembers of a term's value is what this finds.) -/
def Tables.eval (tb : Tables) (sub : SubId) (e : ExprId) (args : List V) : Option V :=
  match tb.shape e with
  | .app f a =>
    if _h : f < e ∧ a < e then (tb.eval sub a []).bind fun a => tb.eval sub f (a :: args) else none
  | .bvar _ => none
  | .leaf l => (tb.mkLeaf (tb.subst sub l)).bind fun f => tb.mkSpine f args
  | .binder .. | .letE .. => (tb.mkClosure e sub).bind fun f => tb.mkSpine f args
  | .proj s i x => if _h : x < e then ((tb.eval sub x []).bind (tb.mkProj s i)).bind fun f => tb.mkSpine f args else none
  | .data m x => if _h : x < e then ((tb.eval sub x []).bind (tb.mkData m)).bind fun f => tb.mkSpine f args else none
termination_by e
decreasing_by
  · exact And.right (by assumption)
  · exact And.left (by assumption)
  · assumption
  · assumption

section Compare

variable {K : Type}

/-- A comparison of two places under so many binders: its answer and what it leaves, or no answer. -/
abbrev Compare (K : Type) := At → At → Nat → State K → Option (Bool × State K)

/-- `&&`: the second is asked where the first says yes. -/
def andThen (r : Option (Bool × State K)) (f : State K → Option (Bool × State K)) : Option (Bool × State K) :=
  r.bind fun (r, st) => if r then f st else some (false, st)

/-- `same_under`: two bodies, under one more binder, each with its variable. -/
def sameUnder (rec : Compare K) (x : At) (v : Option V) (y : At) (w : Option V) (depth : Nat) (st : State K) :
    Option (Bool × State K) :=
  let (outerA, outerB) := (st.a.b.now, st.b.b.now)
  (rec x y (depth + 1) { st with a := st.a.under v depth, b := st.b.under w depth }).map fun (r, st) =>
    (r, { st with a := st.a.back v outerA, b := st.b.back w outerB })

/-- Two places by what stands there: the `match` of `same_parts`. -/
def sameViews (rec : Compare K) (x y : View) (depth : Nat) (st : State K) : Option (Bool × State K) :=
  match x, y with
  | .leaf l, .leaf m => some (decide (l = m), st)
  | .app f t, .app g u => andThen (rec t u depth st) (rec f g depth)
  | .binder k t body x, .binder l u other y =>
    if k = l then andThen (rec t u depth st) (sameUnder rec body x other y depth) else some (false, st)
  | .letE dep t v body x, .letE pend u w other y =>
    if dep = pend then
      andThen (rec t u depth st) fun st => andThen (rec v w depth st) (sameUnder rec body x other y depth)
    else some (false, st)
  | .proj s i t, .proj r j u => if s = r ∧ i = j then rec t u depth st else some (false, st)
  | .data k t, .data l u => if k = l then rec t u depth st else some (false, st)
  | _, _ => some (false, st)

/-- `same_parts`: two places by their parts. -/
def Tables.sameParts (rec : Compare K) : Compare K := fun x y depth st =>
  let st := { st with steps := st.steps + 1 }
  let keep := decide (tb.keepsFrom < st.steps)
  let places := tb.places x st.a y st.b depth
  if keep && st.equal.contains places then some (true, st)
  else
    (tb.view x st.a depth).bind fun (vx, a) =>
    (tb.view y st.b depth).bind fun (vy, b) =>
    (sameViews rec vx vy depth { st with a, b }).map fun (same, st) =>
      (same, if same && keep then { st with equal := st.equal.insert places } else st)

/-- `is_closed`: whether the term at the place `x` of `s` names no variable bound around it, as far as that's known at once. -/
def Tables.isClosed (x : At) (s : Side) : Bool :=
  match x with
  | .value v k => decide (k = 0) && !s.b.mayBeIn v (tb.isOpen v)
  | .fixed e _ => decide (tb.range e = 0)
  | _ => false

/-- `value_at`: the value of the term at such a place. -/
def Tables.valueAt (x : At) : Option V :=
  match x with
  | .value v _ => some v
  | .fixed e sub => tb.eval sub e []
  | _ => none

/-- `same_at`, where `key` gives the keys of values: whether the places `x` of the one side and `y` of the other, both under `depth` binders,
hold one term. -/
def Tables.sameAtStep (key : V → K → Option (V × K)) (rec : Compare K) : Compare K := fun x y depth st =>
  (tb.resolve x st.a depth).bind fun x =>
  (tb.resolve y st.b depth).bind fun y =>
  match x, y with
  | .bound i, .bound j => some (decide (i = j), st)
  | .bound _, _ | _, .bound _ => some (false, st)
  | .fixed .., .fixed .. => if x = y then some (true, st) else tb.sameParts rec x y depth st
  | _, _ =>
    if tb.isClosed x st.a && tb.isClosed y st.b then
      (tb.valueAt x).bind fun v => (tb.valueAt y).bind fun w =>
      (key v st.keys).bind fun (k, keys) => (key w keys).map fun (l, keys) => (decide (k = l), { st with keys })
    else tb.sameParts rec x y depth st

/-- `same_at`, with at most `n` calls inside one another. -/
def Tables.sameAt (tb : Tables) (key : V → K → Option (V × K)) : Nat → Compare K
  | 0 => fun _ _ _ _ => none
  | n + 1 => tb.sameAtStep key (tb.sameAt key n)

/-- **`same_term`: whether two closures are one term.** -/
def Tables.sameTerm (key : V → K → Option (V × K)) (n : Nat) (v w : V) (keys : K) : Option (Bool × K) :=
  (tb.sameParts (tb.sameAt key n) (.value v 0) (.value w 0) 0 { keys }).map fun (r, st) => (r, st.keys)

end Compare
end KernelKey

/-!
## The key of a value

`Vk::key`, `Vk::key_miss`, `Vk::long_app_key` and `Vk::closure_key`.
-/

namespace KernelKey

/-- What the checker keeps of keys: of each value that was asked for (`Memo::key`), and the binders' values that are keys, by their hash
(`Vk::keys`). `H` is what it keeps of hashes. -/
structure Keys (H : Type) where
  memo : Std.HashMap V V := {}
  met : Std.HashMap UInt64 (List V) := {}
  hashes : H

variable {H : Type}

def Keys.metBy (ks : Keys H) (h : UInt64) : List V := (ks.met[h]?).getD []

/-- `k` is the key of `v`, and its own. -/
def Keys.note (ks : Keys H) (v k : V) : Keys H := { ks with memo := (ks.memo.insert v k).insert k k }

variable (tb : Tables)

section Key

/-- What gives a value's key. -/
abbrev KeyOf (H : Type) := V → Keys H → Option (V × Keys H)

/-- The keys of arguments, one after the other. -/
def keysOf (key : KeyOf H) : List V → Keys H → Option (List V × Keys H)
  | [], ks => some ([], ks)
  | a :: as, ks => (key a ks).bind fun (k, ks) => (keysOf key as ks).map fun (l, ks) => (k :: l, ks)

/-- The applications that `p` goes on from and that have no key yet, the last one first (the first loop of `long_app_key`). -/
def Tables.partsBefore (tb : Tables) (ks : Keys H) : Nat → V → List V → Option (List V)
  | 0, _, _ => none
  | n + 1, p, parts => match tb.node p with
    | .app _ (some before) _ _ =>
      if tb.binds before && !ks.memo.contains before then tb.partsBefore ks n before (before :: parts) else some parts
    | _ => some parts

/-- The keys of these, each from that of the one before it (its second loop): the last one's. -/
def Tables.partKeys (tb : Tables) (key : KeyOf H) : List V → V → Keys H → Option (V × Keys H)
  | [], k, ks => some (k, ks)
  | p :: parts, _, ks => match tb.node p with
    | .app _ (some before) own _ =>
      (key before ks).bind fun (f, ks) => (keysOf key own ks).bind fun (args, ks) =>
      (if f = before ∧ args = own then some p else tb.mkApps f args).bind fun k => tb.partKeys key parts k (ks.note p k)
    | _ => (key p ks).bind fun (k, ks) => tb.partKeys key parts k ks

/-- The first of `cs` that is one term with `v`: the loop of `closure_key`. -/
def twin (same : V → V → Keys H → Option (Bool × Keys H)) (v : V) : List V → Keys H → Option (Option V × Keys H)
  | [], ks => some (none, ks)
  | c :: cs, ks =>
    if c = v then some (some c, ks)
    else (same v c ks).bind fun (r, ks) => if r then some (some c, ks) else twin same v cs ks

/-- `closure_key`: the first met of `v`'s term, or `v` from now on. -/
def closureKey (hash : V → H → Option (UInt64 × H)) (same : V → V → Keys H → Option (Bool × Keys H)) (v : V) (ks : Keys H) :
    Option (V × Keys H) :=
  (hash v ks.hashes).bind fun (h, hashes) =>
  let ks := { ks with hashes }
  (twin same v (ks.metBy h) ks).map fun (c, ks) => match c with
    | some c => (c, ks)
    | none => (v, { ks with met := ks.met.insert h (v :: ks.metBy h) })

/-- `key` and `key_miss`, with at most `n` calls inside one another. -/
def Tables.key (tb : Tables) (hash : V → H → Option (UInt64 × H)) : Nat → KeyOf H
  | 0 => fun _ _ => none
  | n + 1 => fun v ks =>
    if !tb.binds v then some (v, ks)
    else match ks.memo[v]? with
    | some k => some (k, ks)
    | none =>
      let key := tb.key hash n
      match tb.node v with
      | .app _ (some _) _ _ => (tb.partsBefore ks n v [v]).bind fun parts => tb.partKeys key parts v ks
      | .app h none own _ =>
        (key h ks).bind fun (f, ks) => (keysOf key own ks).bind fun (args, ks) =>
        (if f = h ∧ args = own then some v else tb.mkApps f args).map fun k => (k, ks.note v k)
      | .proj s i x =>
        (key x ks).bind fun (k, ks) => (if k = x then some v else tb.mkProj s i k).map fun k => (k, ks.note v k)
      | .data m x => (key x ks).bind fun (k, ks) => (tb.mkData (tb.canon m) k).map fun k => (k, ks.note v k)
      | _ => (closureKey hash (tb.sameTerm key n) v ks).map fun (k, ks) => (k, ks.note v k)

end Key
end KernelKey
