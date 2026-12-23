import Lean
open Lean
set_option linter.unusedVariables false

/-! spec 040 FR100: random declarations for what the kernel does with the variables of binders, whose
verdicts `cargo xtask oracle kernel-fuzz` compares with stock Lean's. A case is its number: the same
declaration in every run.

Each is a theorem `∀ x₁ … xₙ : Nat, F = G` by reflexivity, `F` and `G` two terms over those variables that
mostly differ in one place, by which variable is there. Before it come `let`s that go under binders of the
same type and make the kernel compare `F` with `G` there: a type that is a type only if they are equal
(their equality's recursor reduces when the two sides unify), a number that is `0` only if they are,
functions that ignore the argument they are compared by. A kernel that takes one binder's variable for
another's, because it closed the first too early or because it answers for one with what it found about the
other, accepts a false statement (issue #30).

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself). -/

def idFn : Nat → Nat := fun z => z
def constFn (x : Nat) : Nat → Nat := fun _ => x
/-- `Type`, where `a` and `b` are equal by definition. -/
def castT.{u} {α : Sort u} {a b : α} (h : a = b) : Type 1 := Eq.rec (motive := fun _ _ => Type 1) Type h
def famT.{u} {α : Sort u} {a b : α} (h : a = b) : castT h := Eq.rec (motive := fun _ h => castT h) Nat h
/-- `0`, where `a` and `b` are equal by definition. -/
def castN.{u} {α : Sort u} {a b : α} (h : a = b) : Nat := Eq.rec (motive := fun _ _ => Nat) 0 h
/-- `0`, whatever its argument: two of these are compared by their arguments first. -/
def zero.{u} {α : Sort u} (_ : α) : Nat := 0
opaque stuck.{u} {α : Sort u} (_ : α) : Nat
theorem use {p : Prop} (h : p) : p := h

inductive Ty where
  | nat | fn | fn2 | pair | prop
  deriving BEq, Inhabited

def natE := mkConst ``Nat
def Ty.expr : Ty → Expr
  | .nat => natE
  | .fn => mkForall `x .default natE natE
  | .fn2 => mkForall `x .default natE (mkForall `y .default natE natE)
  | .pair => mkApp2 (mkConst ``Prod [0, 0]) natE natE
  | .prop => mkSort 0
def Ty.level : Ty → Level
  | .prop => 2 | _ => 1

structure G where
  s : UInt64
  n : Nat := 0
abbrev M := StateM G

def rnd (k : Nat) : M Nat := do
  let g ← get
  let s := g.s ^^^ (g.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set { g with s }
  return ((s >>> 11).toNat) % k
def oneIn (k : Nat) : M Bool := return (← rnd k) == 0
def fresh : M Expr := do
  let g ← get
  set { g with n := g.n + 1 }
  return .fvar ⟨.num `x g.n⟩
instance : Inhabited Expr := ⟨.bvar 0⟩
def choose [Inhabited α] (l : Array α) : M α := return l[(← rnd l.size)]!

def eqn (ty : Ty) (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [ty.level]) ty.expr a b
def refl (ty : Ty) (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [ty.level]) ty.expr a
def lams (xs : Array Expr) (b : Expr) : Expr := xs.foldr (fun x b => mkLambda `x .default natE (b.abstract #[x])) b
def pis (xs : Array Expr) (b : Expr) : Expr := xs.foldr (fun x b => mkForall `x .default natE (b.abstract #[x])) b

/-- A term over the variables `xs`, all of type `Nat`, as every binder in it is. -/
partial def term (ty : Ty) (xs : Array Expr) (d : Nat) : M Expr := do
  let go (t : Ty) (xs := xs) := term t xs (d - 1)
  match ty with
  | .nat => match ← rnd (if d == 0 then 3 else 11) with
    | 0 | 1 | 2 => choose xs
    | 3 => return mkApp (mkConst ``Nat.succ) (← go .nat)
    | 4 | 5 | 6 => return mkApp (← go .fn) (← go .nat)
    | 7 => return .proj ``Prod (← rnd 2) (← go .pair)
    | 8 => let z ← fresh; let a ← go .nat; let b ← go .nat (xs.push z)
           return .letE `z natE a (b.abstract #[z]) false
    | 9 => let z ← fresh; let a ← go .nat; let b ← go .nat (xs.push z)
           return mkApp (lams #[z] b) a
    | _ => return mkRawNatLit (← rnd 2)
  | .fn => match ← rnd (if d == 0 then 5 else 7) with
    | 0 => return mkConst ``idFn
    | 1 => return mkApp (mkConst ``constFn) (← choose xs)
    | 2 | 3 | 4 => let z ← fresh; let b ← go .nat (xs.push z); return lams #[z] b
    | 5 => return mkApp (← go .fn2) (← go .nat)
    | _ => return mkConst ``Nat.succ
  | .fn2 => match ← rnd 3 with
    | 0 => return mkConst ``constFn
    | _ => let z ← fresh; let b ← go .fn (xs.push z); return lams #[z] b
  | .pair => return mkApp4 (mkConst ``Prod.mk [0, 0]) natE natE (← go .nat) (← go .nat)
  | .prop => match ← rnd (if d == 0 then 2 else 4) with
    | 0 => return eqn .nat (← go .nat) (← go .nat)
    | 1 => return eqn .fn (← go .fn) (← go .fn)
    | _ => let z ← fresh; let b ← go .prop (xs.push z); return pis #[z] b

/-- The places of `e` that hold a variable. -/
partial def places (xs : Array Expr) (e : Expr) : Nat :=
  match e with
  | .fvar _ => if xs.contains e then 1 else 0
  | .bvar _ => 1
  | .app f a => places xs f + places xs a
  | .lam _ _ b _ | .forallE _ _ b _ => places xs b
  | .letE _ _ v b _ => places xs v + places xs b
  | .proj _ _ b | .mdata _ b => places xs b
  | _ => 0

/-- `e` with the variable at its place `k` another one: of `xs`, or of a binder around the place. -/
partial def swapAt (xs : Array Expr) (r : Nat) (e : Expr) (depth : Nat := 0) : StateM (Option Nat) Expr := do
  let var (e : Expr) : StateM (Option Nat) Expr := do
    match ← get with
    | none => return e
    | some 0 =>
      set (none : Option Nat)
      let i := r % (xs.size + depth)
      return if h : i < xs.size then xs[i] else .bvar (i - xs.size)
    | some (k + 1) => set (some k); return e
  match e with
  | .fvar _ => if xs.contains e then var e else return e
  | .bvar _ => var e
  | .app f a => return .app (← swapAt xs r f depth) (← swapAt xs r a depth)
  | .lam n t b i => return .lam n t (← swapAt xs r b (depth + 1)) i
  | .forallE n t b i => return .forallE n t (← swapAt xs r b (depth + 1)) i
  | .letE n t v b i => return .letE n t (← swapAt xs r v depth) (← swapAt xs r b (depth + 1)) i
  | .proj s i b => return .proj s i (← swapAt xs r b depth)
  | .mdata m b => return .mdata m (← swapAt xs r b depth)
  | e => return e

/-- The statement `∀ xs, F = G`. -/
structure Stmt where
  ty : Ty
  xs : Array Expr
  F : Expr
  G : Expr
  deriving Inhabited

def Stmt.at (s : Stmt) (as : Array Expr) : Expr × Expr := (s.F.replaceFVars s.xs as, s.G.replaceFVars s.xs as)
def Stmt.prop (s : Stmt) : Expr := pis s.xs (eqn s.ty s.F s.G)

def stmt : M Stmt := do
  let n := 1 + (← rnd 3)
  let mut xs := #[]
  for _ in [0 : n] do xs := xs.push (← fresh)
  let ty ← choose #[Ty.nat, .fn, .fn, .fn, .fn2, .pair, .prop]
  let F ← term ty xs (← rnd 3)
  let k := places xs F
  let G ← if k == 0 || (← oneIn 5) then term ty xs (← rnd 3)
    else if ← oneIn 6 then pure F
    else do let r ← rnd 1000; pure ((swapAt xs r F).run (some (← rnd k))).1
  return if ← oneIn 2 then { ty, xs, F, G } else { ty, xs, F := G, G := F }

/-- A binder's body, sometimes behind a `let` or a redex over the same variables. -/
def behind (ys : Array Expr) (b : Expr) : M Expr := do
  if !(← oneIn 5) then return b
  let y ← choose ys
  let z ← fresh
  let b := b.replaceFVars #[y] #[z]
  if ← oneIn 2 then return .letE `z natE y (b.abstract #[z]) false
  return mkApp (lams #[z] b) y

/-- What makes the kernel compare the sides of `s` under binders, with a proof `h` of `s` at hand: its type
and the term. -/
def item (s : Stmt) (h : Expr) : M (Expr × Expr) := do
  let mut ys := #[]
  for _ in [0 : s.xs.size + (if ← oneIn 4 then 1 else 0)] do ys := ys.push (← fresh)
  let mut as := ys.extract 0 s.xs.size
  if ← oneIn 4 then
    for i in [0 : as.size] do as := as.set! i (← choose ys)
  let (F, G) := s.at as
  let use (c : Name) := mkAppN (mkConst c [s.ty.level]) #[s.ty.expr, F, G, mkAppN h as]
  let zero (e : Expr) := mkApp2 (mkConst ``zero [s.ty.level]) s.ty.expr e
  let ty1 := mkSort 1
  let split ← rnd (ys.size + 1)
  let (outer, inner) := (ys.extract 0 split, ys.extract split ys.size)
  match ← rnd 12 with
  | 0 | 1 | 2 => return (ty1, pis ys (← behind ys (use ``famT)))
  | 3 => return (ty1, pis ys (mkForall `t .default (use ``famT) natE))
  | 4 => return (pis outer ty1, lams outer (pis inner (← behind ys (use ``famT))))
  | 5 => return (pis ys natE, lams ys (.letE `t ty1 (use ``famT) (mkRawNatLit 0) false))
  | 6 => return (pis ys natE, lams ys (← behind ys (use ``castN)))
  | 7 => return (pis ys (eqn .nat (use ``castN) (mkRawNatLit 0)), lams ys (refl .nat (mkRawNatLit 0)))
  | 8 => return (pis ys (eqn .nat (zero F) (zero G)), lams ys (refl .nat (zero F)))
  | 9 => return (pis ys (eqn .nat (zero F) (zero G)), lams ys (← behind ys (refl .nat (zero G))))
  | 10 => return (pis ys natE, lams ys (mkApp (.lam `t (use ``famT) (mkRawNatLit 0) .default) (← choose ys)))
  | _ => return (ty1, pis ys (.letE `t ty1 (use ``famT) (.bvar 0) false))

def theorem' : M (Expr × Expr) := do
  let s ← stmt
  let t ← if ← oneIn 6 then stmt else pure s
  let claim : Expr × Expr ← do match ← rnd 5 with
    | 0 =>
      let st (e : Expr) := mkApp2 (mkConst ``stuck [s.ty.level]) s.ty.expr e
      pure (pis s.xs (eqn .nat (st s.F) (st s.G)), lams s.xs (refl .nat (st s.F)))
    | 1 => pure (s.prop, mkApp2 (mkConst ``use) s.prop (lams s.xs (refl s.ty s.F)))
    | 2 => pure (s.prop, lams s.xs (← behind s.xs (refl s.ty s.G)))
    | _ => pure (s.prop, lams s.xs (refl s.ty s.F))
  let mut v := claim.2
  for _ in [0 : 1 + (← rnd 3)] do
    let h ← fresh
    let (ty, e) ← item t h
    v := .letE `p (mkForall `h .default t.prop (ty.abstract #[h])) (mkLambda `h .default t.prop (e.abstract #[h])) v false
  return (claim.1, v)

run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  for i in [first : first + count] do
    let (t, v) := (theorem'.run { s := (UInt64.ofNat (i * 2654435761 + 88172645463325252)) }).1
    let d : TheoremVal := { name := .num `fuzz i, levelParams := [], type := t, value := v }
    match env.addDeclCore 200000000 10000 (.thmDecl d) none with
    | .ok _ => IO.println s!"{i}: accept"
    | .error .deterministicTimeout | .error .deepRecursion => IO.println s!"{i}: limit"
    | .error e =>
      IO.println s!"{i}: reject {(← (e.toMessageData {}).toString).replace "\n" " / "}"
    if (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome then IO.println s!"  {t}\n  := {v}"
