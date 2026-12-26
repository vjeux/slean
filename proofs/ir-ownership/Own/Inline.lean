import Own.Check
import Own.Body

/-! # Calls replaced by the callee's code: whether a function does what it did

The new code has, in the place of `let x := g ys; rest`, the code of `g` with other numbers for what it binds and `ys` for its
parameters. A `ret a` of `g`'s is there a jump to a join point with the parameter `x`, whose code is `rest`; where the call is the
last thing the function does it stays a `ret`. Both codes are read side by side, with what stands in the new one for each variable
of the old one. -/

namespace Own

/-- In the new code `z` stands for the old one's variable `x`; `num`: it holds a number for certain. -/
structure Tie where
  x : Nat
  z : Arg
  num : Bool
  deriving DecidableEq, Repr, Inhabited

abbrev Ties := List Tie

/-- A call that the callee's code has taken the place of: `let x := g ys`. -/
structure Place where
  x : Nat
  g : String
  /-- The join point that has the rest of the caller; none where the call is the last thing it does. -/
  k : Option Nat
  /-- What stands for the caller's variables there. -/
  m : Ties
  /-- Whether what the callee returns has to be a number, by its type or by that of `x`. -/
  num : Bool
  deriving Repr, Inhabited

/-- The old join point `j`, of the function itself or of the callee at the place `at_`, is the new one `j'`; `m`: what stands for the
variables bound before it. -/
structure Joint where
  at_ : Option Nat
  j : Nat
  j' : Nat
  m : Ties
  deriving Repr, Inhabited

/-- What is compared: a function before and after, its callees' code, and what the pass says it did. -/
structure Inl where
  old : Fn
  new : Fn
  fns : List (String × Fn)
  places : List Place
  joints : List Joint

namespace Tie

/-- From here on `z` stands for `x`: nothing else does, and what stood for others as the variable `z` does no more. -/
def bind (m : Ties) (x v : Nat) (num : Bool) : Ties :=
  ⟨x, .var v, num⟩ :: m.filter fun t => t.x != x && t.z != .var v

/-- Whether the variable `v` is the old one's `x`. -/
def isVar (m : Ties) (x v : Nat) : Bool := m.any fun t => t.x == x && t.z == .var v

def isArg (m : Ties) : Arg → Arg → Bool
  | .erased, .erased => true
  | .var x, z => m.any fun t => t.x == x && t.z == z
  | _, _ => false

def areArgs (m : Ties) : List Arg → List Arg → Bool
  | [], [] => true
  | y :: ys, z :: zs => isArg m y z && areArgs m ys zs
  | _, _ => false

/-- Whether the old code's `y` is a number for certain. -/
def isNum (m : Ties) : Arg → Bool
  | .erased => true
  | .var x => m.any fun t => t.x == x && t.num

/-- Whether all that `m` says is among what `m'` says. -/
def within (m m' : Ties) : Bool := m.all m'.contains

end Tie
open Tie

/-- No number that a caller at `pl` still needs is bound anew. -/
def fresh (pl : Option Place) (v : Nat) : Bool :=
  match pl with
  | none => true
  | some p => p.m.all fun t => t.z != .var v

def tiedE (m : Ties) : Expr → Expr → Bool
  | .ctor k r ys, .ctor k' r' zs => decide (k = k') && decide (r = r') && areArgs m ys zs
  | .reuse x k ys l, .reuse v k' zs l' => isVar m x v && decide (k = k') && areArgs m ys zs && decide (l = l')
  | .proj i x, .proj i' v => decide (i = i') && isVar m x v
  | .elem d x i, .elem d' v i' => isArg m d d' && isVar m x v && isArg m i i'
  | .scalar k x, .scalar k' v => decide (k = k') && isVar m x v
  | .const f, .const f' => decide (f = f')
  | .interp f, .interp f' => decide (f = f')
  | .call f ys, .call f' zs => decide (f = f') && areArgs m ys zs
  | .pap f ys, .pap f' zs => decide (f = f') && areArgs m ys zs
  | .ap x ys, .ap v zs => isVar m x v && areArgs m ys zs
  | .leaf s, .leaf s' => decide (s = s')
  | .unbox l k x, .unbox l' k' v => decide (l = l') && decide (k = k') && isVar m x v
  | .boxed l k x, .boxed l' k' v => decide (l = l') && decide (k = k') && isVar m x v
  | .num n, .num n' => decide (n = n')
  | .small x, .small v => isVar m x v
  | .isShared x, .isShared v => isVar m x v
  | _, _ => false

/-- What stands for the old variables after one instruction of both, if it's the same one. -/
def tiedI (pl : Option Place) (m : Ties) : Instr → Instr → Option Ties
  | .vdecl x o e, .vdecl v o' e' =>
    if decide (o = o') && tiedE m e e' && fresh pl v then some (bind m x v (!o)) else none
  | .set x i y, .set v i' z => if decide (i = i') && isVar m x v && isArg m y z then some m else none
  | .setTag x k, .setTag v k' => if decide (k = k') && isVar m x v then some m else none
  | .sset x k y, .sset v k' z => if decide (k = k') && isVar m x v && isVar m y z then some m else none
  | .inc x n, .inc v n' => if decide (n = n') && isVar m x v then some m else none
  | .dec x n, .dec v n' => if decide (n = n') && isVar m x v then some m else none
  | .del x, .del v => if isVar m x v then some m else none
  | _, _ => none

/-- What stands for the old code's `y`. -/
def stands' (m : Ties) : Arg → Option Arg
  | .erased => some .erased
  | .var x => (m.find? fun t => t.x == x).map (·.z)

/-- What stands for a callee's parameters where it's given `ys`: what stands for these in the caller. -/
def given' (m : Ties) : Ties → List Param → List Arg → Option Ties
  | m', [], [] => some m'
  | m', q :: qs, y :: ys => (stands' m y).bind fun z =>
    if !q.obj && !isNum m y then none else given' m (⟨q.x, z, !q.obj⟩ :: m'.filter fun t => t.x != q.x) qs ys
  | _, _, _ => none

/-- What stands for the old variables in a join point, its parameters bound. -/
def joined (pl : Option Place) : Ties → List Param → List Param → Option Ties
  | m, [], [] => some m
  | m, q :: qs, q' :: qs' => if fresh pl q'.x then joined pl (bind m q.x q'.x (!q.obj)) qs qs' else none
  | _, _, _ => none

/-- Where a parameter holds a number by its type, a number is given. -/
def numsFor (m : Ties) : List Param → List Arg → Bool
  | q :: qs, y :: ys => (q.obj || isNum m y) && numsFor m qs ys
  | _, _ => true

namespace Inl

/-- The code that the old side is in. -/
def fnAt (c : Inl) : Option Place → Option Fn
  | none => some c.old
  | some p => (c.fns.find? (·.1 == p.g)).map (·.2)

/-- What a jump of the old side to `j`, and one of the new to `j'`, lead to. -/
def joint (c : Inl) (pl : Option Place) (j j' : Nat) : Option (Joint × Block × Block) := do
  let t ← c.joints.find? fun t => t.at_ == pl.map (·.x) && t.j == j && t.j' == j'
  let g ← c.fnAt pl
  let b ← (blocksB g.body).find? (·.j == j)
  let b' ← (blocksB c.new.body).find? (·.j == j')
  return (t, b, b')

/-- Whether alternatives are the same ones, with the same code by `f`. -/
def tiedA (f : Body → Body → Bool) : List Alt → List Alt → Bool
  | [], [] => true
  | .ctor k r b :: as, .ctor k' r' b' :: as' => decide (k = k') && decide (r = r') && f b b' && tiedA f as as'
  | .default b :: as, .default b' :: as' => f b b' && tiedA f as as'
  | _, _ => false

/-- What the old code `i` calls, where the new one has that function's code instead. -/
def placeOf (c : Inl) (pl : Option Place) : Instr → Option (Place × IsObj × List Arg)
  | .vdecl x o (.call g ys) =>
    match pl with
    | none => (c.places.find? (·.x == x)).bind fun p => if p.g = g then some (p, o, ys) else none
    | some _ => none
  | _ => none

/-- Whether the new code goes on after the place `p` as the old one does at `is; t`; `f`: what compares the codes. -/
def restOk (c : Inl) (f : Option Place → Ties → List Instr → Term → List Instr → Term → Bool) (p : Place) (num : Bool)
    (is : List Instr) (t : Term) : Bool :=
  match p.k with
  | none => is.isEmpty && (match t with | .ret (.var y) => decide (y = p.x) | _ => false)
  | some k => match (blocksB c.new.body).find? (·.j == k) with
    | some b' => (match b'.params with
      | [q] => f none (bind p.m p.x q.x num) is t b'.body.is b'.body.tm
      | _ => false)
    | none => false

/-- Whether the new code `js; u` is the callee's, which the old one calls with `ys`, a result of type `o` expected, and then goes on
at `is; t`. -/
def placeOk (c : Inl) (f : Option Place → Ties → List Instr → Term → List Instr → Term → Bool) (m : Ties) (p : Place) (o : IsObj)
    (ys : List Arg) (is : List Instr) (t : Term) (js : List Instr) (u : Term) : Bool :=
  match c.fnAt (some p) with
  | none => false
  | some g => within p.m m && decide (p.num = !(o && g.sig.ret)) && restOk c f p (!o) is t &&
    match given' m [] g.sig.params ys with
    | some m' => f (some p) m' g.body.is g.body.tm js u
    | none => false

/-- Whether the new code returns what the old one does: where that is a callee's, the caller gets it. -/
def retTo (m : Ties) (a : Arg) : Option Place → Term → Bool
  | none, .ret z => isArg m a z
  | some p, u => (!p.num || isNum m a) &&
    (match p.k with
      | none => (match u with | .ret z => isArg m a z | _ => false)
      | some k => (match u with | .jmp k' [z] => decide (k = k') && isArg m a z | _ => false))
  | _, _ => false

/-- Whether both codes jump to join points that are said to be one, with the same arguments. -/
def jumpTo (c : Inl) (pl : Option Place) (m : Ties) (j : Nat) (ys : List Arg) (j' : Nat) (zs : List Arg) : Bool :=
  match c.joint pl j j' with
  | some (l, b, b') => areArgs m ys zs && within l.m m && numsFor m b.params ys && decide (b.params.length = b'.params.length)
  | none => false

/-- Whether the new code `js; u` is the old one's `is; t`, some calls replaced. -/
def walk (c : Inl) : Nat → Option Place → Ties → List Instr → Term → List Instr → Term → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, pl, m, .jdecl .. :: is, t, js, u => walk c n pl m is t js u
  | n + 1, pl, m, is, t, .jdecl .. :: js, u => walk c n pl m is t js u
  | n + 1, pl, m, i :: is, t, js, u =>
    match placeOf c pl i with
    | some (p, o, ys) => placeOk c (walk c n) m p o ys is t js u
    | none =>
      match js with
      | j :: js => (match tiedI pl m i j with | some m' => walk c n pl m' is t js u | none => false)
      | [] => false
  | _ + 1, pl, m, [], .ret a, [], u => retTo m a pl u
  | _ + 1, pl, m, [], .jmp j ys, [], .jmp j' zs => jumpTo c pl m j ys j' zs
  | n + 1, pl, m, [], .case x as, [], .case v as' => isVar m x v && tiedA (fun b b' => walk c n pl m b.is b.tm b'.is b'.tm) as as'
  | _ + 1, _, _, [], .unreachable, [], .unreachable => true
  | _ + 1, _, _, [], _, [], _ => false
  | _ + 1, _, _, [], _, _ :: _, _ => false

/-- The place of the call `let x := …`; none: the function itself. -/
def placeAt (c : Inl) : Option Nat → Option (Option Place)
  | none => some none
  | some x => (c.places.find? (·.x == x)).map some

/-- The join points: each two that are said to be one are. -/
def jointOk (c : Inl) (n : Nat) (t : Joint) : Bool :=
  match c.placeAt t.at_ with
  | none => false
  | some pl => match c.joint pl t.j t.j' with
    | none => false
    | some (l, b, b') => match joined pl l.m b.params b'.params with
      | none => false
      | some m => c.walk n pl m b.body.is b.body.tm b'.body.is b'.body.tm

/-- Whether the new function does what the old one does. -/
def ok (c : Inl) (n : Nat) : Bool :=
  decide (c.new.sig = c.old.sig) &&
  (match joined none [] c.old.sig.params c.old.sig.params with
    | some m => c.walk n none m c.old.body.is c.old.body.tm c.new.body.is c.new.body.tm
    | none => false) &&
  c.joints.all (c.jointOk n)

end Inl
end Own
