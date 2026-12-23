import Lean
open Lean
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

/-! spec 040 FR100: random declarations and questions for the kernel, whose answers `cargo xtask oracle
kernel-fuzz` compares with stock Lean's. A case is its number: the same declaration in every run.

Each case states, by reflexivity, equations between two terms built by the same random productions over
proofs of `Acc R ()` that reduce (`Q`, `Q2`) or are stuck (a variable, an axiom), each side then rewritten
at random by steps that keep its meaning (a wrapper, a beta or zeta redex, an eta expansion, an unfolding).

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself).
Instead of equations:
- `KERNEL_FUZZ_BAD`: with a piece that does not fit;
- `KERNEL_FUZZ_REPEAT=n`: checked `n` times more in another order, and a case with two verdicts printed;
- `KERNEL_FUZZ_DECLS`: declarations of every kind but inductive types, often with something Lean refuses;
- `KERNEL_FUZZ_ASK`: the answers of `Kernel.whnf`, `Kernel.check` and `Kernel.isDefEq` on the two terms,
  with `KERNEL_FUZZ_ODD` in a local context, with metavariables, unknown variables and variables of no
  binder. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
theorem Q2 : Acc R () := Q
axiom ax : Acc R ()

structure S where
  a : Nat
  b : Nat
structure F where
  fn : Nat → Nat
structure O where
  s : S
  n : Nat
structure W (α : Type) where
  val : α
structure U : Type
structure P where
  n : Nat
  h : n = n
class C (α : Type) where
  op : α → α
instance : C Nat := ⟨fun n => n⟩
instance instC2 : C Nat := ⟨Nat.succ⟩
axiom V : Nat → Type
axiom VS : S → Type

def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def g2 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p
def g3 (p : Acc R ()) : Nat := Nat.succ (g1 p)
def g4 (p : Acc R ()) (n : Nat) : Nat := Acc.rec (motive := fun _ _ => Nat → Nat) (fun _ _ _ n => n) p n
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 1⟩) p
abbrev sa (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 1⟩) p
def s2 (p : Acc R ()) : S := ⟨g1 p, 1⟩
def s3 (p : Acc R ()) : S := s1 p
def f1 (p : Acc R ()) : F := Acc.rec (motive := fun _ _ => F) (fun _ _ _ => ⟨fun n => n⟩) p
def f2 (p : Acc R ()) : F := ⟨g4 p⟩
def o1 (p : Acc R ()) : O := Acc.rec (motive := fun _ _ => O) (fun _ _ _ => ⟨⟨0, 1⟩, 2⟩) p
def o2 (p : Acc R ()) : O := ⟨s1 p, g1 p⟩
def b1 (p : Acc R ()) : Bool := Acc.rec (motive := fun _ _ => Bool) (fun _ _ _ => true) p
def w1 (p : Acc R ()) : W Nat := Acc.rec (motive := fun _ _ => W Nat) (fun _ _ _ => ⟨0⟩) p
def w2 (p : Acc R ()) : W S := ⟨s1 p⟩
def u1 (p : Acc R ()) : U := Acc.rec (motive := fun _ _ => U) (fun _ _ _ => ⟨⟩) p
def p1 (p : Acc R ()) : P := Acc.rec (motive := fun _ _ => P) (fun _ _ _ => ⟨0, rfl⟩) p
def ch (p : Acc R ()) : Prop := Acc.rec (motive := fun _ _ => Prop) (fun _ _ _ => True) p

def wrap (n : Nat) : Nat := n
abbrev wrapA (n : Nat) : Nat := n
def wrap2 (n : Nat) : Nat := wrap n
def wrapS (s : S) : S := s
abbrev wrapSA (s : S) : S := s
def dbl : Nat → Nat
  | 0 => 0
  | n + 1 => dbl n + 2
def pick (b : Bool) (x y : Nat) : Nat := match b with
  | true => x
  | false => y
def sumS (s : S) : Nat := match s with
  | ⟨a, b⟩ => a + b
def swapS (s : S) : S := ⟨s.b, s.a⟩
def app1 (f : Nat → Nat) (n : Nat) : Nat := f n
def isZ : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-! A field that is a recursion on the proof as it is written: comparing it before or after the
structure reduces in full gives two verdicts. -/
def s4 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 1⟩
def f4 (p : Acc R ()) : F := ⟨Acc.rec (motive := fun _ _ => Nat → Nat) (fun _ _ _ n => n) p⟩
def o4 (p : Acc R ()) : O := ⟨s4 p, Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p⟩

/-! One head on two and on three arguments; arguments nothing reads; heads no constant unfolds. -/
def at' (α : Type) (x : α) : α := x
abbrev atA (α : Type) (x : α) : α := x
def second (_x y : Nat) : Nat := y
abbrev secondA (_x y : Nat) : Nat := y
structure H where
  fn : (α : Type) → α → α
axiom rh : Nat → H
axiom rn : Nat → Nat
axiom rs : Nat → S

/-! Statements that are no equation: a field whose type names another, and arguments that are
functions between propositions. -/
axiom PN : Nat → Prop
axiom hp : ∀ n, PN n
structure Ex where
  n : Nat
  h : PN n
structure Ex2 where
  n : Nat
  m : Nat
  h : PN n
  k : PN m
axiom fdom : ∀ (A B : Prop), (A → B) → True
axiom fall : ∀ (A : Nat → Prop), (∀ n, A n) → True

/-! Types that compute, met as they are and under a structure. -/
def TyN (n : Nat) : Type 1 := Nat.rec (motive := fun _ => Type 1) Type (fun _ _ => Type) n
axiom Dn : (n : Nat) → TyN n
structure B where
  ty : Type

/-! Universe levels. -/
def pdef.{u} (n : Nat) : Nat := (fun (_ : PUnit.{u}) => n) ⟨⟩
def pc.{u} : Nat := (fun (_ : PUnit.{u}) => 0) ⟨⟩
axiom pax.{u} : Nat → (fun (_ : Type u) => Nat) PUnit.{u+1}
axiom pcx.{u} : (fun (_ : Type u) => Nat) PUnit.{u+1}
def ps.{u} (_ : PUnit.{u+1}) (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 1⟩

/-! Strings, quotients, types without fields, equality's K-like recursor, an enumeration, nested and
mutual inductive types, a definition that runs for a while. -/
def str1 (p : Acc R ()) : String := Acc.rec (motive := fun _ _ => String) (fun _ _ _ => "ab") p
def len (s : String) : Nat := match s with
  | "" => 0
  | _ => 1
def Rq (a b : Nat) : Prop := a = b
def q1 (p : Acc R ()) : Quot Rq := Acc.rec (motive := fun _ _ => Quot Rq) (fun _ _ _ => Quot.mk Rq 0) p
def liftQ (q : Quot Rq) : Nat := Quot.lift (fun n => n) (fun _ _ h => h) q
axiom ux : Nat → U
axiom uy : Nat → U
def ofU (_ : U) : Nat := 3
axiom allEq : ∀ a b : Nat, a = b
inductive Col where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17 | c18
def col1 (p : Acc R ()) : Col := Acc.rec (motive := fun _ _ => Col) (fun _ _ _ => .c1) p
def colN (c : Col) (x y : Nat) : Nat := match c with
  | .c0 => x
  | .c1 => y
  | .c18 => 7
  | _ => x + y
inductive Tr where
  | leaf : Nat → Tr
  | node : List Tr → Tr
def tr1 (p : Acc R ()) : Tr := Acc.rec (motive := fun _ _ => Tr) (fun _ _ _ => .node [.leaf 0]) p
def trN (t : Tr) : Nat := match t with
  | .leaf n => n
  | .node [] => 0
  | .node (.leaf n :: _) => n
  | .node _ => 1
mutual
inductive Ev where
  | z : Ev
  | s : Od → Ev
inductive Od where
  | s : Ev → Od
end
def evN (e : Ev) : Nat :=
  Ev.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun _ n => n.succ) (fun _ n => n.succ) e
def ev1 (p : Acc R ()) : Ev := Acc.rec (motive := fun _ _ => Ev) (fun _ _ _ => .s (.s .z)) p
/-- An argument of any type that nothing reads. -/
def unread.{w} (α : Sort w) (_ : α) (n : Nat) : Nat := n
def loopS (n : Nat) (s : S) : S := Nat.rec (motive := fun _ => S → S) (fun s => s) (fun _ ih s => ih s) n s
end

inductive Ty where
  | nat | s | f | o | bool | fn | wn | ws | u | pr | prop
  /-- `Acc R () → Nat`, `Type`, `String`, `Quot Rq`, `Col`, `Tr`, `Ev`. -/
  | pn | ty | str | q | col | tr | ev
  /-- `g1 Q = 0 → Nat`. -/
  | eqf
  deriving BEq, Inhabited

def accE : Expr := mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit)

def eqn (a : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a (mkRawNatLit 0)

def Ty.expr : Ty → Expr
  | .eqf => mkForall `x .default (eqn (mkApp (mkConst ``g1) (mkConst ``Q))) (mkConst ``Nat)
  | .pn => mkForall `p .default accE (mkConst ``Nat)
  | .ty => mkSort 1
  | .str => mkConst ``String
  | .q => mkApp2 (mkConst ``Quot [1]) (mkConst ``Nat) (mkConst ``Rq)
  | .col => mkConst ``Col
  | .tr => mkConst ``Tr
  | .ev => mkConst ``Ev
  | .nat => mkConst ``Nat
  | .s => mkConst ``S
  | .f => mkConst ``F
  | .o => mkConst ``O
  | .bool => mkConst ``Bool
  | .fn => mkForall `x .default (mkConst ``Nat) (mkConst ``Nat)
  | .wn => mkApp (mkConst ``W) (mkConst ``Nat)
  | .ws => mkApp (mkConst ``W) (mkConst ``S)
  | .u => mkConst ``U
  | .pr => mkConst ``P
  | .prop => mkSort 0

structure G where
  s : UInt64
  /-- Fresh free variables made. -/
  n : Nat := 0
  /-- The proofs bound around what is made now, the innermost first: a statement's own, and those of
  the functions of a proof. -/
  proofs : List Expr := [.fvar ⟨`p⟩]

abbrev M := StateM G

def rnd (k : Nat) : M Nat := do
  let g ← get
  let s := g.s ^^^ (g.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set { g with s }
  return ((s >>> 11).toNat) % k
def oneIn (k : Nat) : M Bool := return (← rnd k) == 0
def choose [Inhabited α] (l : List α) : M α := return l[(← rnd l.length)]!
def c1 (n : Name) (a : Expr) : Expr := mkApp (mkConst n) a
def c2 (n : Name) (a b : Expr) : Expr := mkApp2 (mkConst n) a b
def nat := mkConst ``Nat

/-- The proof variable of the statement. -/
def pv : Expr := .fvar ⟨`p⟩

def fresh : M Expr := do
  let g ← get
  set { g with n := g.n + 1 }
  return .fvar ⟨.num `x g.n⟩

instance : Inhabited Expr := ⟨.bvar 0⟩

def proof : M Expr := do
  let k ← rnd 8
  let ps := (← get).proofs
  match k with
  | 0 | 1 => return ps.head!
  | 2 => choose ps
  | 3 | 4 | 5 => return mkConst ``Q
  | 6 => return mkConst ``Q2
  | _ => return mkConst ``ax

def rec' (ty : Expr) (v : Expr) (p : Expr) : Expr :=
  -- Acc.rec.{1,1} {α} {r} {motive} (intro) {a} (t)
  let unit := mkConst ``Unit
  let r := mkConst ``R
  let star := mkConst ``Unit.unit
  let motive := mkLambda `a .default unit (mkLambda `t .default (mkApp3 (mkConst ``Acc [1]) unit r (.bvar 0)) ty)
  let ihTy := mkForall `y .default unit (mkForall `h .default (mkApp2 r (.bvar 0) (.bvar 2))
    ty)
  let hTy := mkForall `y .default unit (mkForall `h .default (mkApp2 r (.bvar 0) (.bvar 1))
    (mkApp3 (mkConst ``Acc [1]) unit r (.bvar 1)))
  let intro := mkLambda `x .default unit (mkLambda `h .default hTy (mkLambda `ih .default ihTy v))
  mkAppN (mkConst ``Acc.rec [1, 1]) #[unit, r, motive, intro, star, p]

/-- Metadata the environment's constants hold too ([`m1`] and its kin): the same content is the same
metadata, whichever object holds it. -/
def maps : List MData := [{}, {}, KVMap.empty.insert `k (.ofNat 0), KVMap.empty.insert `k (.ofNat 1), KVMap.empty.insert `borrowed true]

/-- A term that keeps the meaning of `e : ty`. -/
def dress (env : Environment) (ty : Ty) (e : Expr) : M Expr := do
  let t := ty.expr
  match ← rnd 16 with
  | 0 => return mkApp (mkLambda `x .default t (.bvar 0)) e
  | 1 => return .letE `x t e (.bvar 0) false
  | 2 => return .mdata (← choose maps) e
  | 3 =>
    match ty with
    | .nat => return c1 (← choose [``wrap, ``wrapA, ``wrap2]) e
    | .s => return c1 (← choose [``wrapS, ``wrapSA]) e
    | .fn => return mkLambda `x .default nat (mkApp e (.bvar 0))
    | _ => return mkApp2 (mkConst ``id [2]) t e
  | 4 =>
    match ty with
    | .s =>
      if ← oneIn 2 then return c2 ``S.mk (.proj ``S 0 e) (.proj ``S 1 e)
      else return c2 ``S.mk (c1 ``S.a e) (c1 ``S.b e)
    | .f => return c1 ``F.mk (.proj ``F 0 e)
    | .o => return c2 ``O.mk (.proj ``O 0 e) (.proj ``O 1 e)
    | .wn => return mkApp2 (mkConst ``W.mk) nat (.proj ``W 0 e)
    | .ws => return mkApp2 (mkConst ``W.mk) (mkConst ``S) (.proj ``W 0 e)
    | .fn => return mkLambda `x .default nat (mkApp e (.bvar 0))
    | .nat => return mkApp (mkLambda `x .default nat (c1 ``wrap (.bvar 0))) e
    | _ => return e
  | 5 | 6 =>
    -- one unfolding of the head
    let f := e.getAppFn
    match f with
    | .const n us => match env.find? n with
      | some (.defnInfo d) =>
        let v := d.value.instantiateLevelParams d.levelParams us
        if ← oneIn 2 then return v.beta e.getAppArgs
        else return mkAppN v e.getAppArgs
      | _ => return e
    | _ => return e
  | _ => return e

/-- A pair of terms of type `ty` with the same productions. -/
partial def _root_.Lean.Expr.replaceM' (f : Expr → StateM Nat (Option Expr)) (e : Expr) : StateM Nat Expr := do
  if let some r := ← f e then return r
  match e with
  | .app g a => return .app (← Lean.Expr.replaceM' f g) (← Lean.Expr.replaceM' f a)
  | .lam n t b i => return .lam n (← Lean.Expr.replaceM' f t) (← Lean.Expr.replaceM' f b) i
  | .forallE n t b i => return .forallE n (← Lean.Expr.replaceM' f t) (← Lean.Expr.replaceM' f b) i
  | .letE n t v b i => return .letE n (← Lean.Expr.replaceM' f t) (← Lean.Expr.replaceM' f v) (← Lean.Expr.replaceM' f b) i
  | .mdata m b => return .mdata m (← Lean.Expr.replaceM' f b)
  | .proj n i b => return .proj n i (← Lean.Expr.replaceM' f b)
  | e => return e

partial def pair (env : Environment) (ctx : List (Ty × Expr)) (ty : Ty) (d : Nat) : M (Expr × Expr) := do
  let go := pair env ctx
  let same (e : Expr) : M (Expr × Expr) := return (e, e)
  let leaf (ns : List Name) : M (Expr × Expr) := do
    let n ← choose ns
    let m ← if ← oneIn 6 then choose ns else pure n
    return (c1 n (← proof), c1 m (← proof))
  let recs (v : Expr) : M (Expr × Expr) := do
    return (rec' ty.expr v (← proof), rec' ty.expr v (← proof))
  let vars := ctx.filterMap fun (t, x) => if t == ty then some x else none
  -- two terms that need not mean the same, for an argument nothing reads
  let other (ty : Ty) : M (Expr × Expr) := do
    if ← oneIn 2 then go ty (d-1) else return ((← go ty (d-1)).1, (← go ty (d-1)).2)
  let (u, v) := (Level.param `u, Level.param `v)
  let lvl : M Level := choose [Level.zero, .succ .zero, .max .zero .zero, .max (.succ .zero) .zero, .imax (.succ .zero) .zero,
    u, u, u, .max u u, .max u u, .imax u u, .max u v, .max v u, .imax u v, .succ (.max u v), .max .zero u, .imax (.succ .zero) u]
  -- natural numbers reached through the rest of the kernel's rules
  let more (go : Ty → Nat → M (Expr × Expr)) (other : Ty → M (Expr × Expr)) (lvl : M Level) (leaf : List Name → M (Expr × Expr)) : M (Expr × Expr) := do
    match ← rnd 26 with
    | 22 | 23 | 24 =>
      -- a constant whose value holds metadata, and what it is unfolded, its metadata written here
      let i ← rnd 4
      let n := [`m1, `m2, `m3, `m4][i]!
      let written (p : Expr) : Expr := .mdata (maps[i + 1]!) (rec' nat (mkRawNatLit 0) p)
      match ← rnd 3 with
      | 0 => return (c1 n (← proof), c1 n (← proof))
      | 1 => return (c1 n (← proof), written (← proof))
      | _ => return (written (← proof), written (← proof))
    | 25 =>
      -- one term under metadata of other contents
      let (a, b) ← go .nat (d-1)
      return (.mdata (← choose maps) a, .mdata (← choose maps) b)
    | 0 | 1 =>
      -- one head on two or on three arguments
      let (a, b) ← go .nat (d-1)
      let h ← choose [``at', ``atA]
      let form (x : Expr) : M Expr := do
        if ← oneIn 2 then return mkApp2 (mkConst h) nat x
        else return mkApp3 (mkConst h) (mkForall `x .default nat nat) (mkLambda `x .default nat (.bvar 0)) x
      return (← form a, ← form b)
    | 2 | 3 | 4 =>
      -- an argument nothing reads, whose sides need not be equal
      let (x, y) ← other .nat; let (a, b) ← go .nat (d-1)
      let h ← choose [``second, ``second, ``secondA]
      return (c2 h x a, c2 h y b)
    | 5 | 6 =>
      -- stuck, on two or on three arguments
      let (a, b) ← go .nat (d-1)
      let form (x : Expr) (z : Nat) : Expr :=
        let f := .proj ``H 0 (c1 ``rh x)
        if z == 0 then mkApp2 f nat (mkRawNatLit 0)
        else mkApp3 f (mkForall `x .default nat nat) (mkConst ``Nat.succ) (mkRawNatLit 0)
      let i ← rnd 2
      let j ← if ← oneIn 3 then rnd 2 else pure i
      return (form a i, form b j)
    | 7 => let (a, b) ← go .nat (d-1); return (c1 ``rn a, c1 ``rn b)
    | 8 => let (a, b) ← go .nat (d-1); let l ← lvl; let k ← lvl
           return (mkApp (mkConst ``pdef [l]) a, mkApp (mkConst ``pdef [k]) b)
    | 9 => let (a, b) ← go .nat (d-1); let l ← lvl; let k ← lvl
           return (mkApp (mkConst ``pax [l]) a, mkApp (mkConst ``pax [k]) b)
    | 10 => let n ← choose [``pc, ``pcx]; return (mkConst n [← lvl], mkConst n [← lvl])
    | 11 => let (a, b) ← go .str (d-1); return (c1 ``len a, c1 ``len b)
    | 12 => let (a, b) ← go .q (d-1); return (c1 ``liftQ a, c1 ``liftQ b)
    | 13 => return (c1 ``ofU (c1 ``ux (← go .nat (d-1)).1), c1 ``ofU (c1 (← choose [``ux, ``uy]) (← go .nat (d-1)).2))
    | 14 | 15 =>
      -- `Eq.rec`, whose major premise is a proof of an equation the check compares
      let (a, b) ← go .nat (d-1); let (x, y) ← go .nat (d-1)
      let mk (l r v : Expr) :=
        let mot := mkLambda `z .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat l (.bvar 0)) nat)
        mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, l, mot, v, r, c2 ``allEq l r]
      return (mk a b x, if ← oneIn 2 then mk b a y else y)
    | 16 => let (c, e) ← go .col (d-1); let (a, b) ← go .nat (d-1); let (x, y) ← go .nat (d-1)
            return (mkApp3 (mkConst ``colN) c a x, mkApp3 (mkConst ``colN) e b y)
    | 17 => let (a, b) ← go .tr (d-1); return (c1 ``trN a, c1 ``trN b)
    | 18 => let (a, b) ← go .ev (d-1); return (c1 ``evN a, c1 ``evN b)
    | 19 => return (mkConst ``Nat.zero, mkRawNatLit 0)
    | 20 =>
      let op ← choose [``Nat.pow, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight]
      let (x, y) ← go .nat (d-1); let k := mkRawNatLit (← rnd 4)
      return (c2 op x k, c2 op y k)
    | _ =>
      let (a, b) ← go .pn (d-1); return (mkApp a (← proof), mkApp b (← proof))
  -- a function of a proof that `g1 _ = 0`, its body by a recursion on that proof or not
  let onProof (v : Expr) : M Expr := do
    let a := c1 ``g1 (← proof)
    let mot := mkLambda `z .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat a (.bvar 0)) nat)
    let body := if ← oneIn 2 then v else mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, a, mot, v, mkRawNatLit 0, .bvar 0]
    return mkLambda `x .default (eqn a) body
  let r ← do
    if !vars.isEmpty && (← oneIn 3) then same (← choose vars)
    else if ty == .nat && d > 0 && (← oneIn 3) then more go other lvl leaf
    else match ty with
    | .eqf => let (a, b) ← go .nat (if d == 0 then 0 else d-1); return (← onProof a, ← onProof b)
    | .pn => match ← rnd (if d == 0 then 2 else 6) with
      | 0 => let n ← choose [``g1, ``g2, ``g3]; return (mkConst n, mkConst n)
      | _ =>
        -- a function of a proof: its body names the proof bound here, or one around it
        let x ← fresh
        let ps := (← get).proofs
        set { (← get) with proofs := x :: ps }
        let (a, b) ← go .nat (if d == 0 then 0 else d-1)
        set { (← get) with proofs := ps }
        return (mkLambda `r .default accE (a.abstract #[x]), mkLambda `r .default accE (b.abstract #[x]))
    | .ty => match ← rnd (if d == 0 then 3 else 7) with
      | 0 => same nat
      | 1 => return (mkConst `tq, mkConst (← choose [`tq, `tq2]))
      | 2 => return (.proj ``B 0 (mkConst (← choose [`bq, `bq2])), .proj ``B 0 (mkConst (← choose [`bq, `bq2])))
      | 3 => let (a, b) ← go .nat (d-1); return (c1 ``Dn a, c1 ``Dn b)
      | 4 => let (a, b) ← go .nat (d-1); return (c1 ``V a, c1 ``V b)
      | 5 => let (a, b) ← go .ty (d-1); let (x, y) ← go .ty (d-1)
             return (mkForall `x .default a x, mkForall `x .default b y)
      | _ => let (a, b) ← go .ty (d-1); return (.proj ``B 0 (c1 ``B.mk a), .proj ``B 0 (c1 ``B.mk b))
    | .str => match ← rnd 4 with
      | 0 | 1 => leaf [``str1]
      | 2 =>
        let ch (n : Nat) := c1 ``Char.ofNat (mkRawNatLit n)
        let chT := mkConst ``Char
        let l := mkApp3 (mkConst ``List.cons [0]) chT (ch 97) (mkApp3 (mkConst ``List.cons [0]) chT (ch 98) (mkApp (mkConst ``List.nil [0]) chT))
        return (mkStrLit "ab", c1 ``String.ofList l)
      | _ => return (mkStrLit "ab", mkStrLit (← choose ["ab", "ab", "b", ""]))
    | .q => match ← rnd (if d == 0 then 1 else 3) with
      | 0 => leaf [``q1]
      | _ => let (a, b) ← go .nat (d-1)
             let mk (x : Expr) := mkApp3 (mkConst ``Quot.mk [1]) nat (mkConst ``Rq) x
             return (mk a, mk b)
    | .col => match ← rnd 3 with
      | 0 => return (c1 ``col1 (← proof), mkConst ``Col.c1)
      | 1 => leaf [``col1]
      | _ => same (mkConst (← choose [``Col.c0, ``Col.c1, ``Col.c18]))
    | .tr => match ← rnd (if d == 0 then 1 else 3) with
      | 0 => leaf [``tr1]
      | _ => let (a, b) ← go .nat (d-1); return (c1 ``Tr.leaf a, c1 ``Tr.leaf b)
    | .ev => match ← rnd 3 with
      | 0 | 1 => leaf [``ev1]
      | _ => return (c1 ``ev1 (← proof), c1 ``Ev.s (c1 ``Od.s (mkConst ``Ev.z)))
    | .nat => match ← rnd (if d == 0 then 7 else 26) with
      | 0 | 1 | 2 => leaf [``g1, ``ga, ``g2, ``g3]
      | 3 => same (mkRawNatLit (← rnd 3))
      | 4 => recs (mkRawNatLit 0)
      | 5 => leaf [``g1, ``ga]
      | 6 => return (c1 ``g1 (← proof), mkRawNatLit 0)
      | 7 => let (a, b) ← go .nat (d-1); return (c1 ``Nat.succ a, c1 ``Nat.succ b)
      | 8 | 9 | 10 | 11 =>
        let i ← rnd 2
        let (a, b) ← go .s (d-1)
        let f := if i == 0 then ``S.a else ``S.b
        match ← rnd 6 with
        | 0 => return (c1 f a, .proj ``S i b)
        | 1 => return (c1 f a, c1 f b)
        | _ => return (.proj ``S i a, .proj ``S i b)
      | 12 | 13 =>
        let (a, b) ← go .fn (d-1); let (x, y) ← go .nat (d-1); return (mkApp a x, mkApp b y)
      | 14 => let (a, b) ← go .o (d-1); return (.proj ``O 1 a, .proj ``O 1 b)
      | 15 =>
        let (x, y) ← go .nat (d-1); let (z, w) ← go .nat (d-1)
        let op ← choose [``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.max]
        return (c2 op x z, c2 op y w)
      | 16 =>
        let (b, c) ← go .bool (d-1); let (x, y) ← go .nat (d-1); let (z, w) ← go .nat (d-1)
        return (mkApp3 (mkConst ``pick) b x z, mkApp3 (mkConst ``pick) c y w)
      | 17 => let (a, b) ← go .s (d-1); return (c1 ``sumS a, c1 ``sumS b)
      | 18 => let (a, b) ← go .nat (d-1); return (c1 ``dbl a, c1 ``dbl b)
      | 19 => let (a, b) ← go .wn (d-1); return (.proj ``W 0 a, .proj ``W 0 b)
      | 20 => let (a, b) ← go .pr (d-1); return (.proj ``P 0 a, .proj ``P 0 b)
      | 21 | 22 =>
        -- a binder, by beta or `let`
        let x ← fresh
        let t ← choose [Ty.nat, .s, .fn, .bool]
        let (a, b) ← go t (d-1)
        let (e, f) ← pair env ((t, x) :: ctx) .nat (d-1)
        let close (e a : Expr) (r : Nat) : Expr :=
          let e := e.abstract #[x]
          match r with
          | 0 => .letE `y t.expr a e false
          | 1 => mkApp (mkLambda `y .default t.expr e) a
          | _ => e.instantiate1 a
        return (close e a (← rnd 3), close f b (← rnd 3))
      | 23 =>
        let inst (n : Name) := mkConst n
        let i ← choose [``instC2, `instCNat]
        let (a, b) ← go .nat (d-1)
        return (mkApp (mkApp2 (mkConst ``C.op) nat (inst i)) a, mkApp (mkApp2 (mkConst ``C.op) nat (inst i)) b)
      | 24 => let (a, b) ← go .nat (d-1); return (c1 ``wrap a, c1 (← choose [``wrap, ``wrap2]) b)
      | _ =>
        let (a, b) ← go .fn (d-1); let (x, y) ← go .nat (d-1); return (c2 ``app1 a x, c2 ``app1 b y)
    | .s =>
      match ← rnd (if d == 0 then 6 else 18) with
      | 0 | 1 | 2 => leaf [``s1, ``sa, ``s2, ``s3, ``s4]
      | 16 | 17 =>
        let form (l : Level) (m : Expr) := mkApp2 (mkConst ``ps [l]) (mkConst ``PUnit.unit [.succ l]) m
        return (form (← lvl) (← proof), form (← lvl) (← proof))
      | 12 | 13 | 14 => leaf [``s4]
      | 15 =>
        let k ← choose [1, 5, 40, 40, 400]
        let (a, b) ← go .s (d-1)
        return (c2 ``loopS (mkRawNatLit k) a, if ← oneIn 2 then b else c2 ``loopS (mkRawNatLit k) b)
      | 3 => recs (c2 ``S.mk (mkRawNatLit 0) (mkRawNatLit 1))
      | 4 => leaf [``s1, ``s3]
      | 5 | 6 => let (a, b) ← go .nat (d-1); let (x, y) ← go .nat (d-1); return (c2 ``S.mk a x, c2 ``S.mk b y)
      | 7 | 8 => let (a, b) ← go .o (d-1); return (.proj ``O 0 a, .proj ``O 0 b)
      | 9 => let (a, b) ← go .s (d-1); return (c1 ``swapS a, c1 ``swapS b)
      | 10 => let (a, b) ← go .ws (d-1); return (.proj ``W 0 a, .proj ``W 0 b)
      | _ => let (a, b) ← go .s (d-1); return (c1 ``wrapS a, c1 ``wrapS b)
    | .f => match ← rnd (if d == 0 then 2 else 3) with
      | 0 | 1 => leaf [``f1, ``f2, ``f4]
      | _ => let (a, b) ← go .fn (d-1); return (c1 ``F.mk a, c1 ``F.mk b)
    | .o => match ← rnd (if d == 0 then 2 else 4) with
      | 0 | 1 => leaf [``o1, ``o2, ``o4]
      | _ => let (a, b) ← go .s (d-1); let (x, y) ← go .nat (d-1); return (c2 ``O.mk a x, c2 ``O.mk b y)
    | .bool => match ← rnd (if d == 0 then 3 else 5) with
      | 0 | 1 => leaf [``b1]
      | 2 => same (mkConst (← choose [``Bool.true, ``Bool.false]))
      | _ => let (a, b) ← go .nat (d-1); return (c1 ``isZ a, c1 ``isZ b)
    | .fn => match ← rnd (if d == 0 then 4 else 7) with
      | 0 | 1 => leaf [``g4]
      | 2 => same (mkConst ``Nat.succ)
      | 3 => same (mkConst (← choose [``wrap, ``dbl]))
      | 4 => let (a, b) ← go .f (d-1); return (.proj ``F 0 a, .proj ``F 0 b)
      | 5 => let (a, b) ← go .nat (d-1); return (c1 ``Nat.add a, c1 ``Nat.add b)
      | _ =>
        let x ← fresh
        let (a, b) ← pair env ((.nat, x) :: ctx) .nat (d-1)
        return (mkLambda `y .default nat (a.abstract #[x]), mkLambda `z .default nat (b.abstract #[x]))
    | .wn => match ← rnd (if d == 0 then 1 else 2) with
      | 0 => leaf [``w1]
      | _ => let (a, b) ← go .nat (d-1); return (mkApp2 (mkConst ``W.mk) nat a, mkApp2 (mkConst ``W.mk) nat b)
    | .ws => match ← rnd (if d == 0 then 1 else 2) with
      | 0 => leaf [``w2]
      | _ => let (a, b) ← go .s (d-1); return (mkApp2 (mkConst ``W.mk) (mkConst ``S) a, mkApp2 (mkConst ``W.mk) (mkConst ``S) b)
    | .u => match ← rnd 2 with
      | 0 => leaf [``u1]
      | _ => return (c1 ``u1 (← proof), mkConst ``U.mk)
    | .pr => leaf [``p1]
    | .prop => match ← rnd (if d == 0 then 1 else 3) with
      | 0 => leaf [``ch]
      | 1 => let (a, b) ← go .nat (d-1); let (x, y) ← go .nat (d-1)
             return (mkApp3 (mkConst ``Eq [1]) nat a x, mkApp3 (mkConst ``Eq [1]) nat b y)
      | _ =>
        let x ← fresh
        let (a, b) ← pair env ((.nat, x) :: ctx) .prop (d-1)
        return (mkForall `y .default nat (a.abstract #[x]), mkForall `z .default nat (b.abstract #[x]))
  return (← dress env ty r.1, ← dress env ty r.2)

/-- A statement that is no equation: its type and its proof, checked by comparing two terms inside. -/
def claim (env : Environment) (seen : List (Ty × Expr × Expr)) : M (Expr × Expr) := do
  let two : M (Expr × Expr) := do
    let old := seen.filter (·.1 == .nat)
    if !old.isEmpty && (← oneIn 2) then
      let (_, a, b) ← choose old
      return if ← oneIn 2 then (a, b) else (b, a)
    else pair env [] .nat (← choose [1, 2, 2, 3])
  let (a, b) ← two
  let pn (n : Expr) := c1 ``PN n
  -- `v`, checked after something that computes `x` in full
  let after (x v : Expr) : Expr :=
    mkApp (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat x x) (v.liftLooseBVars 0 1)) (mkApp2 (mkConst ``Eq.refl [1]) nat (c1 ``wrap x))
  match ← rnd 8 with
  | 6 | 7 =>
    -- the type of an axiom used at the statement's own universe, or at another
    let (u, v) := (Level.param `u, Level.param `v)
    let l ← choose [u, u, u, v, .max u v, .succ .zero]
    let form (l : Level) (m : Expr) := c1 ``Nat.succ (.proj ``S 0 (mkApp2 (mkConst ``ps [l]) (mkConst ``PUnit.unit [.succ l]) m))
    let w ← choose [Level.max u u, .max u u, u, .imax u u, .max v v]
    return (pn (form w (← proof)), mkApp (mkConst `axu [l]) (← proof))
  | 0 => return (pn b, c1 ``hp a)
  | 1 => return (pn b, .proj ``Ex 1 (c2 ``Ex.mk a (c1 ``hp a)))
  | 2 =>
    let (x, y) ← two
    return (pn y, .proj ``Ex2 3 (mkApp4 (mkConst ``Ex2.mk) a x (c1 ``hp a) (c1 ``hp x)))
  | 3 | 4 =>
    let (x, y) ← two
    let body := c1 ``hp x
    let body ← if ← oneIn 2 then pure (after (← choose [a, b, x, y]) body) else pure body
    return (mkConst ``True, mkApp3 (mkConst ``fdom) (pn a) (pn y) (mkLambda `h .default (pn b) (body.liftLooseBVars 0 1)))
  | _ =>
    let body ← if ← oneIn 2 then pure (after b (c1 ``hp a)) else pure (c1 ``hp a)
    return (mkConst ``True, mkApp2 (mkConst ``fall) (mkLambda `n .default nat (pn b)) (mkLambda `n .default nat (body.liftLooseBVars 0 1)))

/-- An equation of the statement: its type and its proof. -/
def equation (env : Environment) (seen : List (Ty × Expr × Expr)) : M ((Expr × Expr) × (Ty × Expr × Expr)) := do
  let ty ← choose [Ty.nat, .nat, .nat, .nat, .s, .s, .fn, .bool, .o, .f, .ws, .u, .pr, .prop, .pn, .pn, .pn, .ty, .str, .q, .ev]
  let (ty, l, r) ← do
    if !seen.isEmpty && (← oneIn 4) then
      -- sides met before, paired again
      let (t, a, b) ← choose seen
      let (t', c, d) ← choose seen
      if t == t' then
        match ← rnd 4 with
        | 0 => pure (t, b, a)
        | 1 => pure (t, a, d)
        | 2 => pure (t, a, c)
        | _ => pure (t, a, b)
      else pure (t, a, b)
    else
      let (a, b) ← pair env [] ty (← choose [1, 2, 2, 3, 3, 4])
      pure (ty, a, b)
  let lvl : Level := if ty == .prop || ty == .ty then 2 else 1
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [lvl]) ty.expr a b
  let refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [lvl]) ty.expr a
  let v := refl (if ← oneIn 4 then r else l)
  let v ← if ← oneIn 8 then pure (mkApp2 (mkConst ``eagerReduce [0]) (eq l l) v) else pure v
  return ((eq l r, v), (ty, l, r))

/-- Two terms compared as an argument nothing reads, then once more, the same way round or turned. -/
def turned (env : Environment) : M (List (Expr × Expr)) := do
  let ty ← choose [Ty.nat, .s, .fn, .bool, .o, .f, .ws, .u, .pr, .pn, .pn, .str, .q, .ev, .eqf, .eqf, .eqf, .eqf]
  let (a, b) ← pair env [] ty (← choose [0, 1, 1, 2, 2, 3])
  let eq (t a b : Expr) := mkApp3 (mkConst ``Eq [1]) t a b
  let refl (t a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) t a
  let hide (x : Expr) := mkApp3 (mkConst ``unread [1]) ty.expr x (mkRawNatLit 0)
  let (x, y) ← if ← oneIn 2 then pure (a, b) else pure (b, a)
  return [(eq nat (hide a) (hide b), refl nat (hide a)), (eq ty.expr x y, refl ty.expr (if ← oneIn 4 then y else x))]

def statement (env : Environment) : M (Expr × Expr) := do
  let n ← choose [1, 1, 2, 2, 3, 3, 4]
  let mut seen := []
  let mut eqs := []
  if ← oneIn 4 then eqs := (← turned env).reverse
  for _ in [0:n] do
    if ← oneIn 4 then
      eqs := (← claim env seen) :: eqs
    else
      let (e, s) ← equation env seen
      seen := s :: seen
      eqs := e :: eqs
  let rec conj : List (Expr × Expr) → Expr × Expr
    | [] => (mkConst ``True, mkConst ``True.intro)
    | [e] => e
    | (t, v) :: rest =>
      let (t', v') := conj rest
      (mkApp2 (mkConst ``And) t t', mkApp4 (mkConst ``And.intro) t t' v v')
  let (t, v) := conj eqs.reverse
  let pTy := mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit)
  let x := #[pv]
  return (mkForall `p .default pTy (t.abstract x), mkLambda `p .default pTy (v.abstract x))

/-- A term with one piece put where its type does not fit, or a field that is not there: Lean's kernel
rejects it, unless the piece is not reached. -/
def spoil (e : Expr) : M Expr := do
  let bad ← choose [mkConst ``Nat, mkConst ``Bool.true, .proj ``S 2 (c1 ``s1 (mkConst ``Q)), .proj ``S 0 (mkRawNatLit 1), mkApp (mkRawNatLit 1) (mkRawNatLit 1), c1 ``Nat.succ (mkConst ``Bool.true), mkConst ``pc [], mkConst `nothing]
  let k ← rnd 40
  let step (e : Expr) : StateM Nat (Option Expr) := do
    let n ← get
    set (n + 1)
    return if n == k then some bad else none
  return ((Lean.Expr.replaceM' step e).run 0).1

/-- A hash of a term that tells apart binder names, binder infos and metadata. -/
partial def full (e : Expr) : UInt64 := match e with
  | .app f a => mixHash 3 (mixHash (full f) (full a))
  | .lam n t b i => mixHash 5 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .forallE n t b i => mixHash 7 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .letE n t v b d => mixHash 11 (mixHash (mixHash (hash n) (hash d)) (mixHash (full t) (mixHash (full v) (full b))))
  | .mdata m b => mixHash 13 (mixHash (hash (toString m)) (full b))
  | .proj n i b => mixHash 17 (mixHash (mixHash (hash n) (hash i)) (full b))
  | e => hash e

/-- What the kernel answers about two terms of one type: `Kernel.whnf` and `Kernel.check` of each,
`Kernel.isDefEq` of both. -/
def questions (env : Environment) (bad : Bool) : M (Expr × Expr) := do
  let ty ← choose [Ty.nat, .nat, .nat, .s, .fn, .bool, .o, .f, .ws, .pr, .prop, .pn, .ty, .str, .q, .ev, .col, .tr]
  let (a, b) ← pair env [] ty (← choose [1, 2, 2, 3, 3, 4])
  -- as written, or what it needs around it to be reduced further
  let form (e : Expr) : M Expr := do
    match ty, ← rnd 4 with
    | .fn, 0 | .fn, 1 => return mkApp e (mkRawNatLit (← rnd 3))
    | .pn, 0 | .pn, 1 => return mkApp e (← proof)
    | .s, 0 | .s, 1 => return .proj ``S (← rnd 2) e
    | _, 2 => return mkLambda `y .default nat (.letE `z ty.expr e (.bvar 0) false)
    | _, _ => return e
  let (a, b) := (← form a, ← form b)
  if bad then return (← spoil a, ← if ← oneIn 2 then spoil b else pure b) else return (a, b)

/-- `e` with its `k`-th piece, for a random `k`, made `x`. -/
def plug (x e : Expr) (most : Nat := 40) : M Expr := do
  let k ← rnd most
  let step (_ : Expr) : StateM Nat (Option Expr) := do
    let n ← get
    set (n + 1)
    return if n == k then some x else none
  return ((Lean.Expr.replaceM' step e).run 0).1

/-- A declaration of any kind but an inductive one: every safety, blocks of up to three members that name
each other, and often something Lean's kernel refuses: a name taken or given twice, a universe parameter
given twice or missing, a type that is none, a free variable, a metavariable, a variable of no binder. -/
def declaration (env : Environment) (i : Nat) : M Declaration := do
  let fresh (k : Nat) : Name := .num (.num `fuzz i) k
  let name (k : Nat) : M Name := do
    match ← rnd 16 with
    | 0 => choose [``Nat.add, ``S, ``Q, ``g1, ``S.mk, .anonymous]
    | 1 => return fresh 0
    | _ => return fresh k
  let levels : M (List Name) := choose [[`u, `v], [`u, `v], [`u, `v], [`u, `v], [`u, `v], [`u, `v], [`u, `v, `u], [`v], []]
  let pTy := mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit)
  -- a statement with its proof, or a type with a term of it, for every `p` or for one of no context
  let typed (members : List Name) : M (Expr × Expr) := do
    let mut (t, v) ← (do
      if ← oneIn 2 then statement env
      else
        let ty ← choose [Ty.nat, .s, .fn, .bool, .pn, .ty, .str, .u]
        let (a, _) ← pair env [] ty (← choose [0, 1, 2])
        if ← oneIn 8 then pure (ty.expr, a)
        else pure (mkForall `p .default pTy ty.expr, mkLambda `p .default pTy (a.abstract #[pv])))
    if ← oneIn 4 then v ← spoil v
    if ← oneIn 10 then t ← spoil t
    if ← oneIn 6 then
      let x ← choose [.bvar 0, .bvar 7, mkMVar ⟨`m⟩, mkFVar ⟨`nowhere⟩, mkSort (.mvar ⟨`l⟩), mkSort (.param `w), mkConst ``Nat [.zero], mkApp (mkConst `nothing) (.bvar 3)]
      if ← oneIn 4 then t ← plug x t else v ← plug x v
    if !members.isEmpty then
      -- Not the objects of the member's type: Lean's `instantiate_lparams` leaves `max u u` as it is where the
      -- parameter is the very object it is made of (DIFFERENCES.md).
      let own := [Level.param (← choose [`u]), .param (← choose [`v])]
      if ← oneIn 2 then v ← plug (mkConst (← choose members) (if ← oneIn 3 then [] else own)) v 12
      if ← oneIn 8 then t ← plug (mkConst (← choose members) own) t 12
    match ← rnd 24 with
    | 0 => return (v, v)
    | 1 => return (v, t)
    | _ => return (t, v)
  let hints ← choose [ReducibilityHints.abbrev, .opaque, .regular 1, .regular 7]
  match ← rnd 12 with
  | 0 | 1 =>
    let (type, value) ← typed []
    return .thmDecl { name := ← name 0, levelParams := ← levels, type, value }
  | 2 | 3 | 4 =>
    let n ← name 0
    let safety ← choose [DefinitionSafety.safe, .safe, .unsafe, .partial]
    let (type, value) ← typed (if ← oneIn 2 then [n] else [])
    return .defnDecl { name := n, levelParams := ← levels, type, value, hints, safety }
  | 5 | 6 =>
    let n ← name 0
    let (type, value) ← typed (if ← oneIn 4 then [n] else [])
    return .opaqueDecl { name := n, levelParams := ← levels, type, value, isUnsafe := ← oneIn 3, all := [n] }
  | 7 =>
    let (type, _) ← typed []
    return .axiomDecl { name := ← name 0, levelParams := ← levels, type, isUnsafe := ← oneIn 3 }
  | _ =>
    let size ← choose [0, 1, 2, 2, 2, 3, 3, 3]
    let mut names := []
    for k in [0 : size] do names := names ++ [← name k]
    let safety ← choose [DefinitionSafety.unsafe, .partial, .unsafe, .partial, .unsafe, .partial, .unsafe, .partial, .safe]
    let lps ← levels
    let mut defs := []
    for n in names do
      let (type, value) ← typed names
      let other ← levels
      let levelParams := if ← oneIn 12 then other else lps
      let safety := if ← oneIn 16 then .safe else safety
      defs := defs ++ [{ name := n, levelParams, type, value, hints, safety }]
    return .mutualDefnDecl defs

/-- A local context past `p`: variables, `let`s and variables of odd types, and terms that name them, with
metavariables, variables of no binder and variables the context does not declare here and there. (The
context itself holds no variable of no binder: stock Lean's answers can take one for a binder's of theirs,
DIFFERENCES.md.) -/
def oddly (lctx : LocalContext) (a b : Expr) : M (LocalContext × Expr × Expr) := do
  let fv (n : Name) := mkFVar ⟨n⟩
  let two := mkRawNatLit 2
  let lctx := lctx.mkLocalDecl ⟨`a⟩ `a nat
  let lctx := lctx.mkLetDecl ⟨`l⟩ `l nat (mkApp (mkConst ``Nat.succ) (fv `a))
  let lctx := lctx.mkLocalDecl ⟨`h⟩ `h (← choose [mkMVar ⟨`t⟩, mkFVar ⟨`nowhere⟩, mkConst ``Bool.true, fv `a, .mdata ({} : MData) nat])
  let lctx := lctx.mkLocalDecl ⟨`g⟩ `g (mkForall `x .default nat (← choose [nat, fv `h, .bvar 0, mkMVar ⟨`t⟩]))
  let lctx := lctx.mkLetDecl ⟨`k⟩ `k nat (← choose [fv `h, mkApp (fv `g) (fv `l), mkMVar ⟨`m⟩, mkApp (mkConst ``Nat.succ) (fv `a)])
  let piece : M Expr := do
    choose [fv `a, fv `l, fv `h, fv `g, fv `k, .bvar 0, .bvar 1, .bvar 4, mkMVar ⟨`m⟩, mkMVar ⟨`n⟩, fv `nowhere, mkSort (.mvar ⟨`l⟩), mkApp (fv `g) (fv `h), mkApp (fv `g) (.bvar 0),
      mkApp (mkConst ``Nat.succ) (mkMVar ⟨`m⟩), mkApp (mkLambda `x .default nat (.bvar 1)) two, mkApp (mkLambda `x .default nat (mkApp (.bvar 0) (.bvar 1))) (fv `g), .proj ``S 0 (.bvar 0), .proj ``S 1 (mkMVar ⟨`m⟩),
      mkConst ``Nat [.zero], mkApp (mkConst ``Nat.succ [.zero]) two, mkConst ``id, mkApp2 (mkConst ``id [.zero, .zero]) nat two, mkConst `nothing, mkApp (mkConst `nothing) two, .proj `nothing 0 (fv `h), .proj ``S 0 (mkConst `nothing),
      .letE `y nat (.bvar 0) (.bvar 1) false, mkLambda `z .default (fv `h) (.bvar 1), .mdata ({} : MData) (.bvar 0), mkLambda `z .default nat (mkMVar ⟨`m⟩)]
  let spot (e : Expr) : M Expr := do
    let e ← plug (← piece) e 10
    if ← oneIn 3 then plug (← piece) e 10 else return e
  let a' ← if ← oneIn 5 then piece else spot a
  let b' ← match ← rnd 5 with
    | 0 => pure b
    | 1 => piece
    | 2 => pure (mkApp (mkLambda `w .default nat (.bvar 0)) a')
    | _ => spot b
  return (lctx, a', b')

/-- The declaration's names, and what a record of the environment says. -/
def namesOf : Declaration → List Name
  | .axiomDecl v => [v.name] | .defnDecl v => [v.name] | .thmDecl v => [v.name] | .opaqueDecl v => [v.name]
  | .mutualDefnDecl l => l.map (·.name) | _ => []
def recordOf (c : ConstantInfo) : UInt64 :=
  let kind := match c with
    | .axiomInfo v => s!"axiom {v.isUnsafe}" | .thmInfo v => s!"thm {v.all}"
    | .defnInfo v => s!"def {match v.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => toString n} {match v.safety with | .safe => 0 | .unsafe => 1 | .partial => 2} {v.all}"
    | .opaqueInfo v => s!"opaque {v.isUnsafe} {v.all}" | _ => "other"
  mixHash (hash (kind, c.name, c.levelParams)) (mixHash (full c.type) (((c.value? (allowOpaque := true)).map full).getD 0))

/-- The environment an exception carries. -/
def envOf : Kernel.Exception → Option Kernel.Environment
  | .unknownConstant e _ | .alreadyDeclared e _ | .declTypeMismatch e .. | .declHasMVars e .. | .declHasFVars e ..
  | .funExpected e .. | .typeExpected e .. | .letTypeMismatch e .. | .exprTypeMismatch e .. | .appTypeMismatch e ..
  | .invalidProj e .. | .thmTypeIsNotProp e .. => some e
  | _ => none

/-- What an exception holds: its kind, its local context (each local's name, and its binder, type and value)
and its terms. A local is its place in the context, a term its hash. -/
def holds (e : Kernel.Exception) : String :=
  let within (c : LocalContext) (es : List Expr) :=
    let ds := c.decls.toList.filterMap id
    let plain (e : Expr) := full (e.replace fun
      | .fvar id => (ds.findIdx? (·.fvarId == id)).map fun i => mkConst (.num `local i)
      | _ => none)
    let one (d : LocalDecl) := hash (d.binderInfo, plain d.type, (d.value? (allowNondep := true)).map plain)
    s!"{ds.map fun d => (d.userName, one d)} {es.map plain}"
  match e with
  | .unknownConstant _ n => s!"unknownConstant {n}"
  | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
  | .declTypeMismatch _ _ t => s!"declTypeMismatch {full t}"
  | .declHasMVars _ n t => s!"declHasMVars {n} {full t}"
  | .declHasFVars _ n t => s!"declHasFVars {n} {full t}"
  | .funExpected _ c t => s!"funExpected {within c [t]}"
  | .typeExpected _ c t => s!"typeExpected {within c [t]}"
  | .letTypeMismatch _ c n s t => s!"letTypeMismatch {n} {within c [s, t]}"
  | .exprTypeMismatch _ c t s => s!"exprTypeMismatch {within c [t, s]}"
  | .appTypeMismatch _ c t f a => s!"appTypeMismatch {within c [t, f, a]}"
  | .invalidProj _ c t => s!"invalidProj {within c [t]}"
  | .thmTypeIsNotProp _ n t => s!"thmTypeIsNotProp {n} {full t}"
  | .other m => s!"other: {m}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

run_meta do
  let q := mkConst ``Q
  let C := Expr.proj ``S 0 (c1 ``s4 q)
  let pi := mkForall `x .default (c1 ``Dn C) nat
  let add (n : Name) (type value : Expr) : CoreM Unit :=
    addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  add `tq (mkSort 1) pi
  add `tq2 (mkSort 1) (mkConst `tq)
  add `bq (mkConst ``B) (c1 ``B.mk pi)
  add `bq2 (mkConst ``B) (c1 ``B.mk (mkConst `tq2))
  -- as in `declaration`, an object of its own
  let u ← (← IO.mkRef `u).get
  let mm := Level.max (.param u) (.param u)
  addDecl (.axiomDecl { name := `axu, levelParams := [`u], isUnsafe := false, type := (mkForall `p .default accE
    (c1 ``PN (c1 ``Nat.succ (.proj ``S 0 (mkApp2 (mkConst ``ps [mm]) (mkConst ``PUnit.unit [.succ mm]) (.bvar 0)))))) })
  for (n, m) in [(`m1, maps[1]!), (`m2, maps[2]!), (`m3, maps[3]!), (`m4, maps[4]!)] do
    add n (mkForall `p .default accE nat) (mkLambda `p .default accE (.mdata m (rec' nat (mkRawNatLit 0) (.bvar 0))))
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  let bad? := (← IO.getEnv "KERNEL_FUZZ_BAD").isSome
  let repeats ← num "KERNEL_FUZZ_REPEAT" 0
  let check (i : Nat) (t v : Expr) : CoreM String := do
    let d : TheoremVal := { name := .num `fuzz i, levelParams := [`u, `v], type := t, value := v }
    match env.addDeclCore 200000000 10000 (.thmDecl d) none with
    | .ok _ => pure "accept"
    | .error .deterministicTimeout => pure "limit"
    | .error .deepRecursion => pure "limit"
    | .error e => return s!"reject {holds e}"
  if (← IO.getEnv "KERNEL_FUZZ_ASK").isSome then
    let lctx := (LocalContext.empty.mkLocalDecl ⟨`p⟩ `p accE)
    let odd? := (← IO.getEnv "KERNEL_FUZZ_ODD").isSome
    let kind (e : Kernel.Exception) : String := match e with
      | .deterministicTimeout | .deepRecursion => "limit"
      | e => s!"({holds e})"
    for i in [first : first + count] do
      let make : M (LocalContext × Expr × Expr) := do
        let (a, b) ← questions env bad?
        if odd? then oddly lctx a b else return (lctx, a, b)
      let (lctx, a, b) := (make.run { s := (UInt64.ofNat (i * 2654435761 + 88172645463325252)) }).1
      let mut out := ""
      for e in [a, b] do
        for r in [Kernel.whnf env lctx e, Kernel.check env lctx e] do
          out := out ++ " " ++ match r with
            | .ok r => toString (full r)
            | .error x => kind x
      out := out ++ " " ++ match Kernel.isDefEq env lctx a b with
        | .ok r => toString r
        | .error x => kind x
      IO.println s!"{i}: accept{out}"
      if show? then
        IO.println s!"  {a}\n  {b}"
        for e in [a, b] do
          for (l, r) in [("whnf", Kernel.whnf env lctx e), ("check", Kernel.check env lctx e)] do
            match r with
            | .ok r => IO.println s!"  {l} {r}"
            | .error x => IO.println s!"  {l}: {← (x.toMessageData {}).toString}"
        if let .error x := Kernel.isDefEq env lctx a b then IO.println s!"  equal: {← (x.toMessageData {}).toString}"
    return
  if (← IO.getEnv "KERNEL_FUZZ_DECLS").isSome then
    for i in [first : first + count] do
      let d := ((declaration env i).run { s := (UInt64.ofNat (i * 2654435761 + 88172645463325252)) }).1
      match env.addDeclCore 200000000 10000 d none with
      | .ok e => IO.println s!"{i}: accept {(namesOf d).map fun n => (e.find? n).map recordOf}"
      | .error x =>
        -- which of its names the exception's environment has
        let held := match envOf x with
          | some e => s!" {(namesOf d).map fun n => (e.find? n).map recordOf}"
          | none => ""
        IO.println s!"{i}: {match x with | .deterministicTimeout | .deepRecursion => "limit" | _ => s!"reject {holds x}"}{held}"
      if show? then
        let safe (s : DefinitionSafety) := match s with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
        let one (v : ConstantVal) (x : Option Expr) := s!"    {v.name}.{v.levelParams} : {v.type}\n      := {x}"
        match d with
        | .axiomDecl v => IO.println s!"  axiom {v.isUnsafe}\n{one v.toConstantVal none}"
        | .thmDecl v => IO.println s!"  theorem\n{one v.toConstantVal v.value}"
        | .opaqueDecl v => IO.println s!"  opaque {v.isUnsafe}\n{one v.toConstantVal v.value}"
        | .defnDecl v => IO.println s!"  def {safe v.safety}\n{one v.toConstantVal v.value}"
        | .mutualDefnDecl l => for v in l do IO.println s!"  mutual def {safe v.safety}\n{one v.toConstantVal v.value}"
        | _ => pure ()
    return
  let mut again : Array (Nat × Expr × Expr × String) := #[]
  for i in [first : first + count] do
    let make : M (Expr × Expr) := do
      let (t, v) ← statement env
      if bad? then return (← if ← oneIn 4 then spoil t else pure t, ← spoil v) else return (t, v)
    let (t, v) := (make.run { s := (UInt64.ofNat (i * 2654435761 + 88172645463325252)) }).1
    let t0 ← IO.monoMsNow
    let r ← check i t v
    let t1 ← IO.monoMsNow
    IO.println s!"{i}: {r}"
    if t1 - t0 > 2000 then IO.eprintln s!"{i} took {t1 - t0} ms"
    if show? then
      let raw := (← IO.getEnv "KERNEL_FUZZ_SHOW") == some "raw"
      let pretty := toString (← Meta.ppExpr t)
      IO.println (if raw then s!"  {t}\n  := {v}" else s!"  {pretty}")
    if repeats > 0 then again := again.push (i, t, v, r)
  -- the same declarations again, in another order each time: a verdict is the declaration's
  for k in [0 : repeats] do
    let n := again.size
    for j in [0 : n] do
      let (i, t, v, r) := again[(j * 7919 + k * 31) % n]!
      let r' ← check i t v
      if r' != r then IO.println s!"{i}: {r} first, {r'} when checked again"
