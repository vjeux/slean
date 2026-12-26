import Own.Heap

/-! # The IR's programs, how they run, and what the checker knows on one path -/

namespace Own

/-! ## Programs -/

inductive Arg where
  | var (x : Nat)
  | erased
  deriving DecidableEq, Repr, Inhabited

/-- What a type says of a value: an object or a tagged scalar (`obj`, `tobj`), or a number. -/
abbrev IsObj := Bool

structure Param where
  x : Nat
  borrow : Bool
  obj : IsObj
  /-- Of a borrowed object: the function leaves it untouched. It never counts it, never asks whether it is
  shared, never puts it anywhere or returns it, and gives it only to parameters that promise the same; so an
  object its caller holds once is held once after the call, too. -/
  untouched : Bool := false
  /-- Of an object it takes over: it is given the only reference, so the object has a count of 1 and nothing else refers
  to it; or it is given a tagged scalar. A function with such a parameter is called only by checked code (spec 048: a value
  held once). -/
  held : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What a `reuse` leaves in the cell as it is, since the new object has the same there. -/
structure Left where
  /-- The cell is there for certain: nothing asks whether it is. -/
  cell : Bool := false
  /-- Its tag, and what else its header says of the object. -/
  tag : Bool := false
  /-- These of its fields. -/
  fields : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Whether the cell `c` has that, where the new object is a `t` that holds `vs`. -/
def Left.as (l : Left) (c : Cell) (t : Kind) (vs : List V) : Prop :=
  (l.tag = true → c.tag = t) ∧ ∀ i, i ∈ l.fields → c.fields[i]? = vs[i]?

inductive Expr where
  /-- A constructor: its kind, whether it has fields of any sort, its object fields. -/
  | ctor (tag : Kind) (isRef : Bool) (ys : List Arg)
  /-- A constructor with fields in the function's own stack frame, at the place that the variable `x` has there. -/
  | frame (x : Nat) (tag : Kind) (ys : List Arg)
  /-- A constructor with fields, written into the cell of `x`, which is given up, but for what is `left` there as it is; into a
  new one if `x` is a tagged scalar. -/
  | reuse (x : Nat) (tag : Kind) (ys : List Arg) (left : Left := {})
  | proj (i x : Nat)
  /-- The element of the array `x` whose index is `i`; or `d`, which stands for one it has not, where `i` is past its end.
  Neither is counted for the function. -/
  | elem (d : Arg) (x : Nat) (i : Arg)
  /-- The number at place `k` of `x` (`uproj`, `sproj`), which is never 0; `k = 0`: a small number, boxed, itself (`unbox`). -/
  | scalar (k x : Nat)
  /-- The number at place `k` of the cell of its own that `x` is (`unbox` of a larger one), whose layout is `l`. -/
  | unbox (l k x : Nat)
  | const (f : String)
  /-- A constant as code compiled just in time reads it: an object of the interpreter's, which that holds and which is counted
  as any other. -/
  | interp (f : String)
  | call (f : String) (ys : List Arg)
  | pap (f : String) (ys : List Arg)
  | ap (f : Nat) (ys : List Arg)
  /-- A new object holding no other: a string or a big number. -/
  | leaf (s : String)
  /-- A number in a cell of its own, of layout `l`, at place `k`. -/
  | boxed (l k x : Nat)
  | num (n : Nat)
  /-- A small number, boxed: itself. -/
  | small (x : Nat)
  | isShared (x : Nat)
  deriving DecidableEq, Repr, Inhabited

mutual
inductive Instr where
  | vdecl (x : Nat) (obj : IsObj) (e : Expr)
  | jdecl (j : Nat) (ps : List Param) (b : Body)
  | set (x i : Nat) (y : Arg)
  | setTag (x c : Nat)
  /-- The number at place `k` is written. -/
  | sset (x k y : Nat)
  | inc (x n : Nat)
  | dec (x n : Nat)
  | del (x : Nat)
inductive Alt where
  | ctor (tag : Kind) (isRef : Bool) (b : Body)
  | default (b : Body)
inductive Term where
  | case (x : Nat) (alts : List Alt)
  | ret (a : Arg)
  | jmp (j : Nat) (ys : List Arg)
  | unreachable
inductive Body where
  | mk (is : List Instr) (t : Term)
end

/-- A function's signature, as its callers and its own module see it. -/
structure Sig where
  params : List Param
  ret : IsObj
  /-- What it returns, if it is an object, has a count of 1, the caller's. -/
  held : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure Fn where
  sig : Sig
  /-- The signatures of what it calls. -/
  callees : List (String × Sig)
  body : Body

/-- A join point: its parameters and what it runs. -/
structure Block where
  j : Nat
  params : List Param
  body : Body

mutual
def blocksI : List Instr → List Block
  | [] => []
  | .jdecl j ps b :: is => ⟨j, ps, b⟩ :: blocksB b ++ blocksI is
  | .vdecl .. :: is | .set .. :: is | .setTag .. :: is | .sset .. :: is | .inc .. :: is | .dec .. :: is
  | .del .. :: is => blocksI is
def blocksA : List Alt → List Block
  | [] => []
  | .ctor _ _ b :: as => blocksB b ++ blocksA as
  | .default b :: as => blocksB b ++ blocksA as
def blocksT : Term → List Block
  | .case _ as => blocksA as
  | .ret _ | .jmp .. | .unreachable => []
/-- The join points of a body, those of its blocks and alternatives included. -/
def blocksB : Body → List Block
  | .mk is t => blocksI is ++ blocksT t
end

/-! ## How they run -/

/-- Where the variables' values are. A variable not bound is never read by a checked function. -/
abbrev Env := Nat → V

def Env.arg (e : Env) : Arg → V
  | .var x => e x
  | .erased => .imm 0

def bindAll (e : Env) : List Param → List V → Env
  | p :: ps, v :: vs => bindAll (upd e p.x v) ps vs
  | _, _ => e

/-- How a run ends: with a value; or having touched an object that is not there, released one that is
not there, or changed one that something else holds (`bad`); or having found a value that is not of
the type the IR gives it (`confused`): a field of a number, or one the object does not have. -/
inductive Out where
  | ok (H : Heap) (v : V)
  | bad
  | confused
  /-- Stopped before its end. -/
  | more

/-- What code compiled elsewhere does: the runtime, C functions, applying a closure. -/
structure World where
  /-- `extern f H vs H' v`: `f` given `vs` in `H` may return `v`, leaving `H'`. -/
  extern : String → Heap → List V → Heap → V → Prop
  /-- Applying the closure that is the first of `vs` to the others. -/
  apply : Heap → List V → Heap → V → Prop
  /-- The value of a constant, which is persistent. -/
  const : String → V
  /-- The value of a constant that the interpreter holds. -/
  interp : String → V
  /-- What a cell made for a literal, or for a closure of a function, holds besides values. -/
  lit : String → Nat → Nat
  /-- The declared signature of a function. -/
  sig : String → Sig

/-- A program: the functions of the IR, by name; any other is the world's. -/
structure Prog extends World where
  fns : String → Option Fn

def isPtr : V → Bool
  | .ptr _ => true
  | .imm _ => false

/-- The kind of a value, and whether it is an object. -/
def tagOf (H : Heap) : V → Option (Kind × Bool)
  | .imm n => some ((n, 0), false)
  | .ptr a => (H a).map fun c => (c.tag, true)

/-- The alternative of index `t`: the first that names it, else the default. -/
def pick (t : Nat) : List Alt → Option Alt
  | [] => none
  | .ctor k r b :: as => if k.1 = t then some (.ctor k r b) else pick t as
  | .default b :: as => (pick t as).orElse fun _ => some (.default b)

/-- The heap once `v` is counted once more, if it is there: numbers and persistent objects are not. -/
def oneMore (H : Heap) : V → Option Heap
  | .imm _ => some H
  | .ptr a => (H a).map fun c => if c.count = 0 then H else H.set a (some { c with count := c.count + 1 })

/-- What evaluating an expression does, but for calls. -/
inductive Eval (P : Prog) : Heap → Env → Expr → Out → Prop where
  | imm {H e t ys} : Eval P H e (.ctor t false ys) (.ok H (.imm t.1))
  /-- (What was in memory where the new object is: any numbers.) -/
  | ctor {H e t ys a w} : H a = none →
      Eval P H e (.ctor t true ys) (.ok (H.set a (some ⟨1, t, ys.map e.arg, w⟩)) (.ptr a))
  | frame {H e x t ys a w} : H a = none →
      Eval P H e (.frame x t ys) (.ok (H.set a (some ⟨1, t, ys.map e.arg, w⟩)) (.ptr a))
  | reuseNew {H e x t ys l n a w} : e x = .imm n → l.cell = false → H a = none →
      Eval P H e (.reuse x t ys l) (.ok (H.set a (some ⟨1, t, ys.map e.arg, w⟩)) (.ptr a))
  /-- (It keeps the cell's numbers.) -/
  | reuse {H e x t ys l a c} : e x = .ptr a → H a = some c → c.count = 1 → c.tag.2 = t.2 → l.as c t (ys.map e.arg) →
      Eval P H e (.reuse x t ys l) (.ok (H.set a (some ⟨1, t, ys.map e.arg, c.nums⟩)) (.ptr a))
  /-- A cell that is not there, that something else holds, or of another size. -/
  | reuseBad {H e x t ys l a} : e x = .ptr a → (∀ c, H a = some c → c.count = 1 → c.tag.2 ≠ t.2) →
      Eval P H e (.reuse x t ys l) .bad
  /-- Nothing asks whether there is a cell, and there is none; or something of it is left that is another thing than in the new
  object. -/
  | reuseNone {H e x t ys l n} : e x = .imm n → l.cell = true → Eval P H e (.reuse x t ys l) .bad
  | reuseOther {H e x t ys l a c} : e x = .ptr a → H a = some c → ¬ l.as c t (ys.map e.arg) → Eval P H e (.reuse x t ys l) .bad
  | proj {H e i x a c v} : e x = .ptr a → H a = some c → c.fields[i]? = some v →
      Eval P H e (.proj i x) (.ok H v)
  | projDead {H e i x a} : e x = .ptr a → H a = none → Eval P H e (.proj i x) .bad
  | projNone {H e i x a c} : e x = .ptr a → H a = some c → c.fields[i]? = none →
      Eval P H e (.proj i x) .confused
  | projImm {H e i x n} : e x = .imm n → Eval P H e (.proj i x) .confused
  | elem {H e d x i a c n v} : e x = .ptr a → H a = some c → e.arg i = .imm n → c.fields[n]? = some v →
      Eval P H e (.elem d x i) (.ok H v)
  /-- Past the end (an index too big for a tagged number is past every array's), `lean_array_get_borrowed` gives what
  stands for an element, and counts it, for nobody. -/
  | elemElse {H e d x i a c H'} : e x = .ptr a → H a = some c → (∀ n, e.arg i = .imm n → c.fields[n]? = none) →
      oneMore H (e.arg d) = some H' → Eval P H e (.elem d x i) (.ok H' (e.arg d))
  | elemElseDead {H e d x i a c} : e x = .ptr a → H a = some c → (∀ n, e.arg i = .imm n → c.fields[n]? = none) →
      oneMore H (e.arg d) = none → Eval P H e (.elem d x i) .bad
  | elemDead {H e d x i a} : e x = .ptr a → H a = none → Eval P H e (.elem d x i) .bad
  | elemImm {H e d x i n} : e x = .imm n → Eval P H e (.elem d x i) .confused
  | scalar {H e k x a c} : e x = .ptr a → H a = some c → Eval P H e (.scalar k x) (.ok H (.imm (c.nums k)))
  | scalarImm {H e x n} : e x = .imm n → Eval P H e (.scalar 0 x) (.ok H (.imm n))
  | scalarNone {H e k x n} : e x = .imm n → Eval P H e (.scalar (k + 1) x) .confused
  | scalarDead {H e k x a} : e x = .ptr a → H a = none → Eval P H e (.scalar k x) .bad
  | const {H e f} : Eval P H e (.const f) (.ok H (P.const f))
  | interp {H e f} : Eval P H e (.interp f) (.ok H (P.interp f))
  | pap {H e f ys a} : H a = none →
      Eval P H e (.pap f ys) (.ok (H.set a (some ⟨1, (245, 0), ys.map e.arg, P.lit f⟩)) (.ptr a))
  /-- Of a function that takes something held once: whoever applies the closure gives it anything. -/
  | papHeld {H e f ys} : (P.sig f).params.any (·.held) = true → Eval P H e (.pap f ys) .bad
  /-- One that holds nothing may be made once, and never counted. -/
  | papOnce {H e f} : Eval P H e (.pap f []) (.ok H (P.const ("closure " ++ f)))
  /-- As C makes a literal: a new object each time. -/
  | leaf {H e s a t} : H a = none → Eval P H e (.leaf s) (.ok (H.set a (some ⟨1, t, [], P.lit s⟩)) (.ptr a))
  /-- As slean's code does: one made once, never counted. -/
  | leafOnce {H e s} : Eval P H e (.leaf s) (.ok H (P.const ("literal " ++ s)))
  /-- (It's the cell's first number; what was in memory behind it, any.) -/
  | boxed {H e l k x n a w} : e x = .imm n → H a = none → w k = n →
      Eval P H e (.boxed l k x) (.ok (H.set a (some ⟨1, (0, l), [], w⟩)) (.ptr a))
  | boxedPtr {H e l k x a} : e x = .ptr a → Eval P H e (.boxed l k x) .confused
  | unbox {H e l k x a c} : e x = .ptr a → H a = some c → c.tag = (0, l) ∧ c.fields = [] →
      Eval P H e (.unbox l k x) (.ok H (.imm (c.nums k)))
  | unboxDead {H e l k x a} : e x = .ptr a → H a = none → Eval P H e (.unbox l k x) .bad
  /-- Of what is no number in a cell of its own, or one of another size. -/
  | unboxOther {H e l k x a c} : e x = .ptr a → H a = some c → ¬ (c.tag = (0, l) ∧ c.fields = []) → Eval P H e (.unbox l k x) .confused
  | unboxImm {H e l k x n} : e x = .imm n → Eval P H e (.unbox l k x) .confused
  | num {H e n} : Eval P H e (.num n) (.ok H (.imm n))
  | small {H e x n} : e x = .imm n → Eval P H e (.small x) (.ok H (.imm n))
  | smallPtr {H e x a} : e x = .ptr a → Eval P H e (.small x) .confused
  | isShared {H e x a c} : e x = .ptr a → H a = some c →
      Eval P H e (.isShared x) (.ok H (.imm (if c.count = 1 then 0 else 1)))
  | isSharedDead {H e x a} : e x = .ptr a → H a = none → Eval P H e (.isShared x) .bad
  | isSharedImm {H e x n} : e x = .imm n → Eval P H e (.isShared x) .confused

def Body.is : Body → List Instr | .mk is _ => is
def Body.tm : Body → Term | .mk _ t => t

/-- Whether each value that is an object is given to a parameter that takes one. -/
def argsOk : List Param → List V → Bool
  | p :: ps, v :: vs => (!isPtr v || p.obj) && argsOk ps vs
  | _, _ => true

/-- Of the values given to a function, those that it takes held once. -/
def heldV : List Param → List V → List V
  | p :: ps, v :: vs => if p.obj && !p.borrow && p.held then v :: heldV ps vs else heldV ps vs
  | _, _ => []

theorem heldV_mem : ∀ {ps vs} {v : V}, v ∈ heldV ps vs → v ∈ vs
  | [], _, _, h => by simp [heldV] at h
  | _ :: _, [], _, h => by simp [heldV] at h
  | p :: ps, w :: vs, v, h => by
    simp only [heldV] at h; split at h
    · rcases List.mem_cons.1 h with e | h
      · subst e; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (heldV_mem h)
    · exact List.mem_cons_of_mem _ (heldV_mem h)

/-- Each object among `vs` has a count of 1. -/
def HeldIn (H : Heap) (vs : List V) : Prop := ∀ a, V.ptr a ∈ vs → ∃ c, H a = some c ∧ c.count = 1

/-- The addresses one gets to from the values `vs`, through the objects' fields. -/
inductive From (H : Heap) (vs : List V) : Nat → Prop where
  | root {a} : V.ptr a ∈ vs → From H vs a
  | step {b a c} : From H vs b → H b = some c → V.ptr a ∈ c.fields → From H vs a

/-- What runs: code of a function, or a call of one by name. -/
inductive Conf where
  | code (fn : Fn) (H : Heap) (e : Env) (is : List Instr) (t : Term)
  | call (f : String) (H : Heap) (vs : List V)

open Conf in
/-- A run, to its end or stopped before; the number: the functions and join points it has entered. -/
inductive Run (P : Prog) : Nat → Conf → Out → Prop where
  /-- A run may be stopped at any point. -/
  | stop {c} : Run P 0 c .more
  -- a call
  | fn {f H vs g r} : P.fns f = some g → g.sig.params.length = vs.length → argsOk (P.sig f).params vs = true →
      Run P N (code g H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm) r →
      Run P (N + 1) (call f H vs) r
  /-- Something is given from which one gets to an object that is not there. -/
  | dangling {f H vs a} : argsOk (P.sig f).params vs = true → (P.sig f).params.length = vs.length →
      From H vs a → H a = none → Run P 0 (call f H vs) .bad
  /-- An object given where the signature says a number. -/
  | misgiven {f H vs} : argsOk (P.sig f).params vs = false → Run P 0 (call f H vs) .confused
  | miscounted {f H vs} : (P.sig f).params.length ≠ vs.length → Run P 0 (call f H vs) .confused
  | extern {f H vs H' v} : P.fns f = none → argsOk (P.sig f).params vs = true →
      (P.sig f).params.length = vs.length → HeldIn H (heldV (P.sig f).params vs) → P.extern f H vs H' v →
      Run P 0 (call f H vs) (.ok H' v)
  /-- What it takes held once it writes without a look at the count: that's `bad` where something else holds it, too. -/
  | unheld {f H vs} : P.fns f = none → argsOk (P.sig f).params vs = true →
      (P.sig f).params.length = vs.length → ¬ HeldIn H (heldV (P.sig f).params vs) → Run P 0 (call f H vs) .bad
  -- `let x := e`
  | bad {fn H e x o ex is t} : Eval P H e ex .bad → Run P 0 (code fn H e (.vdecl x o ex :: is) t) .bad
  | confused {fn H e x o ex is t} : Eval P H e ex .confused →
      Run P 0 (code fn H e (.vdecl x o ex :: is) t) .confused
  | bind {fn H e x is t H' v r} {o : IsObj} {ex : Expr} : Eval P H e ex (.ok H' v) →
      (isPtr v = true → o = true) → Run P N (code fn H' (upd e x v) is t) r →
      Run P N (code fn H e (.vdecl x o ex :: is) t) r
  | callBad {fn H e x o f ys is t} : Run P N (call f H (ys.map (Env.arg e))) .bad →
      Run P N (code fn H e (.vdecl x o (.call f ys) :: is) t) .bad
  | callConfused {fn H e x o f ys is t} : Run P N (call f H (ys.map (Env.arg e))) .confused →
      Run P N (code fn H e (.vdecl x o (.call f ys) :: is) t) .confused
  | callMore {fn H e x o f ys is t} : Run P N (call f H (ys.map (Env.arg e))) .more →
      Run P N (code fn H e (.vdecl x o (.call f ys) :: is) t) .more
  | call {fn H e x f ys is t H' v r} {o : IsObj} {M} : Run P M (call f H (ys.map (Env.arg e))) (.ok H' v) →
      (isPtr v = true → o = true) → Run P N (code fn H' (upd e x v) is t) r →
      Run P (M + N) (code fn H e (.vdecl x o (.call f ys) :: is) t) r
  | callMistyped {fn H e x f ys is t H' v} : Run P N (call f H (ys.map (Env.arg e))) (.ok H' v) →
      isPtr v = true → Run P N (code fn H e (.vdecl x false (.call f ys) :: is) t) .confused
  | apply {fn H e x y ys is t H' v r} {o : IsObj} :
      P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v →
      (isPtr v = true → o = true) → Run P N (code fn H' (upd e x v) is t) r →
      Run P N (code fn H e (.vdecl x o (.ap y ys) :: is) t) r
  | applyDangling {fn H e x o y ys is t a} : From H ((Arg.var y :: ys).map (Env.arg e)) a → H a = none →
      Run P 0 (code fn H e (.vdecl x o (.ap y ys) :: is) t) .bad
  | applyMistyped {fn H e x y ys is t H' v} : P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v →
      isPtr v = true → Run P 0 (code fn H e (.vdecl x false (.ap y ys) :: is) t) .confused
  /-- An object where the IR's type says a number. -/
  | mistyped {fn H e x ex is t H' v} : Eval P H e ex (.ok H' v) → isPtr v = true →
      Run P 0 (code fn H e (.vdecl x false ex :: is) t) .confused
  -- the other instructions
  | jdecl {fn H e j ps b is t r} : Run P N (code fn H e is t) r →
      Run P N (code fn H e (.jdecl j ps b :: is) t) r
  | set {fn H e x i y is t a c r} : e x = .ptr a → H a = some c → c.count = 1 → i < c.fields.length →
      Run P N (code fn (H.set a (some { c with fields := c.fields.set i (Env.arg e y) })) e is t) r →
      Run P N (code fn H e (.set x i y :: is) t) r
  | setBad {fn H e x i y is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Run P 0 (code fn H e (.set x i y :: is) t) .bad
  | setConfused {fn H e x i y is t} : (∀ a c, e x = .ptr a → H a = some c → c.fields.length ≤ i) →
      Run P 0 (code fn H e (.set x i y :: is) t) .confused
  | setTag {fn H e x k is t a c r} : e x = .ptr a → H a = some c → c.count = 1 →
      Run P N (code fn (H.set a (some { c with tag := (k, c.tag.2) })) e is t) r →
      Run P N (code fn H e (.setTag x k :: is) t) r
  | setTagBad {fn H e x k is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Run P 0 (code fn H e (.setTag x k :: is) t) .bad
  /-- A number, which has no tag to write. -/
  | setTagImm {fn H e x k is t n} : e x = .imm n → Run P 0 (code fn H e (.setTag x k :: is) t) .confused
  /-- (What it leaves at a place that has a byte in common with its own is any number.) -/
  | sset {fn H e x k y is t a c n w r} : e x = .ptr a → H a = some c → c.count = 1 → e y = .imm n → Wrote c.nums k n w →
      Run P N (code fn (H.set a (some { c with nums := w })) e is t) r →
      Run P N (code fn H e (.sset x k y :: is) t) r
  | ssetBad {fn H e x k y is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Run P 0 (code fn H e (.sset x k y :: is) t) .bad
  | ssetConfused {fn H e x k y is t a} : e y = .ptr a → Run P 0 (code fn H e (.sset x k y :: is) t) .confused
  | ssetImm {fn H e x k y is t n} : e x = .imm n → Run P 0 (code fn H e (.sset x k y :: is) t) .confused
  | incImm {fn H e x n is t m r} : e x = .imm m → Run P N (code fn H e is t) r →
      Run P N (code fn H e (.inc x n :: is) t) r
  | incPers {fn H e x n is t a c r} : e x = .ptr a → H a = some c → c.count = 0 →
      Run P N (code fn H e is t) r → Run P N (code fn H e (.inc x n :: is) t) r
  | inc {fn H e x n is t a c r} : e x = .ptr a → H a = some c → c.count ≠ 0 →
      Run P N (code fn (H.set a (some { c with count := c.count + n })) e is t) r →
      Run P N (code fn H e (.inc x n :: is) t) r
  | incBad {fn H e x n is t a} : e x = .ptr a → H a = none →
      Run P 0 (code fn H e (.inc x n :: is) t) .bad
  | dec {fn H e x n is t H' r} : Drop H (List.replicate n (e x)) (some H') →
      Run P N (code fn H' e is t) r → Run P N (code fn H e (.dec x n :: is) t) r
  | decBad {fn H e x n is t} : Drop H (List.replicate n (e x)) none →
      Run P 0 (code fn H e (.dec x n :: is) t) .bad
  | delImm {fn H e x is t m r} : e x = .imm m → Run P N (code fn H e is t) r →
      Run P N (code fn H e (.del x :: is) t) r
  | del {fn H e x is t a c r} : e x = .ptr a → H a = some c → c.count = 1 →
      Run P N (code fn (H.set a none) e is t) r → Run P N (code fn H e (.del x :: is) t) r
  | delBad {fn H e x is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Run P 0 (code fn H e (.del x :: is) t) .bad
  -- ends
  | ret {fn H e a} : (isPtr (Env.arg e a) = true → fn.sig.ret = true) →
      Run P 0 (code fn H e [] (.ret a)) (.ok H (Env.arg e a))
  | retConfused {fn H e a} : isPtr (Env.arg e a) = true → fn.sig.ret = false →
      Run P 0 (code fn H e [] (.ret a)) .confused
  | unreachable {fn H e} : Run P 0 (code fn H e [] .unreachable) .confused
  | jmp {fn H e j ys b r} : (blocksB fn.body).find? (·.j == j) = some b →
      b.params.length = ys.length →
      Run P N (code fn H (bindAll e b.params (ys.map (Env.arg e))) b.body.is b.body.tm) r →
      Run P (N + 1) (code fn H e [] (.jmp j ys)) r
  /-- A join point that is not there, or one with more or fewer parameters. -/
  | lost {fn H e j ys} : (∀ b, (blocksB fn.body).find? (·.j == j) = some b → b.params.length ≠ ys.length) →
      Run P 0 (code fn H e [] (.jmp j ys)) .confused
  | caseBad {fn H e x as a} : e x = .ptr a → H a = none → Run P 0 (code fn H e [] (.case x as)) .bad
  | caseCtor {fn H e x as p k b r} : tagOf H (e x) = some (k, p) → pick k.1 as = some (.ctor k p b) →
      Run P N (code fn H e b.is b.tm) r → Run P N (code fn H e [] (.case x as)) r
  | caseDefault {fn H e x as t p b r} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.default b) →
      Run P N (code fn H e b.is b.tm) r → Run P N (code fn H e [] (.case x as)) r
  /-- No alternative for the tag. -/
  | caseNone {fn H e x as t p} : tagOf H (e x) = some (t, p) → pick t.1 as = none →
      Run P 0 (code fn H e [] (.case x as)) .confused
  /-- An alternative for another kind of value than its type says. -/
  | caseKind {fn H e x as t p k q b} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.ctor k q b) →
      (t, p) ≠ (k, q) → Run P 0 (code fn H e [] (.case x as)) .confused

end Own
