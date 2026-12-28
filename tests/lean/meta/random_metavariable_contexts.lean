import Lean
open Lean Meta

/-!
spec 027 FR64, with FR58, FR61, FR62 and FR63: random metavariable contexts and random questions to `Meta`, by seed, every
answer and every metavariable's value as it is after it. The contexts hold assigned, delayed-assigned and unassigned
metavariables, some under binders, some whose type is a hole, of dependent types and of classes; the 27 kinds of questions
are `isDefEq` in its forms, `whnf`, `whnfCore`, `inferType`, `instantiateMVars`, `simp`, `dsimp`, `kabstract`, `rewrite`,
`reduce`, `unfoldDefinition?`, `mkLambdaFVars`, `abstractMVars`, `isTypeCorrect` and `checkedAssign`, each at the
transparency its seed gives. Nothing is instantiated for the output, which is what makes the values visible.

These seeds are where slean differed from stock Lean: the 27 of the first 20,000, and the 2 of 600,000 larger cases
that were left after them (an answer, and a value `simp` saved too far). None of 1,800,000 differs now.

Then questions of the same kind in random order in one process, most of them more than once, each in one of sixteen environments
and under other options (spec 027 FR71): what was read or found for one question can't answer another. Four names mean something
else in eight of the environments; the other eight have the constants of these, and attributes that differ. Most of them have a
unification hint, too, which makes two functions one, in some of them only where a certain instance is: so a question is asked where
that instance is and where it isn't.
`cargo xtask oracle meta-fuzz` asks as many as one wants.
-/
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace MF
def dbl (n : Nat) : Nat := n + n
@[reducible] def rd (n : Nat) : Nat := n + 1
@[irreducible] def ir (n : Nat) : Nat := n + 2
def comp (f g : Nat → Nat) : Nat → Nat := fun x => f (g x)
def flip2 (f : Nat → Nat → Nat) (a b : Nat) : Nat := f b a
structure Pt where
  x : Nat
  y : Nat
def Pt.swap (p : Pt) : Pt := ⟨p.y, p.x⟩
class Op (α : Type) where
  op : α → α → α
instance iNat : Op Nat := ⟨Nat.add⟩
instance iFun {α β : Type} [Op β] : Op (α → β) := ⟨fun f g x => Op.op (f x) (g x)⟩
inductive Vec : Nat → Type
  | nil : Vec 0
  | cons (n : Nat) (a : Nat) (v : Vec n) : Vec (n + 1)
def len {n : Nat} (_ : Vec n) : Nat := n
axiom P : Nat → Prop
axiom Q : Nat → Nat → Prop
axiom Lt (a b : Nat) : Prop
def Two (n : Nat) : Prop := P n ∧ P (n + 1)
inductive Ix (n : Nat) : Type
  | mk (i : Nat) (h : Lt i n) : Ix n
def Ix.val {n : Nat} : Ix n → Nat | mk i _ => i
def pick : Nat → Nat | 0 => 1 | n+1 => n
@[simp] theorem dbl_eq (n : Nat) : dbl n = n + n := rfl
@[simp] theorem comp_eq (f g : Nat → Nat) (x : Nat) : comp f g x = f (g x) := rfl
@[simp] theorem and_self' (p : Prop) : (p ∧ p) = p := by simp
theorem add_c (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- The random numbers. -/
abbrev G := StateRefT UInt64 MetaM
def rnd (n : Nat) : G Nat := do
  let s ← get
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set s
  return (s >>> 11).toNat % (max n 1)
def oneIn (n : Nat) : G Bool := return (← rnd n) == 0

/-- The types terms are made of. -/
inductive Ty | nat | prop | fn | fn2 | pred | pt | vec (n : Expr) | ix (n : Expr)
  deriving Inhabited
def Ty.expr : Ty → Expr
  | nat => mkConst ``Nat
  | prop => mkSort 0
  | fn => .forallE `x (mkConst ``Nat) (mkConst ``Nat) .default
  | fn2 => .forallE `x (mkConst ``Nat) (.forallE `y (mkConst ``Nat) (mkConst ``Nat) .default) .default
  | pred => .forallE `x (mkConst ``Nat) (mkSort 0) .default
  | pt => mkConst ``Pt
  | vec n => mkApp (mkConst ``Vec) n
  | ix n => mkApp (mkConst ``Ix) n
def Ty.same : Ty → Ty → Bool
  | nat, nat | prop, prop | fn, fn | fn2, fn2 | pred, pred | pt, pt => true
  | vec _, vec _ | ix _, ix _ => true
  | _, _ => false

/-- What terms can use: closed or over the variables of the context. -/
structure Pool where
  vars : Array (Expr × Ty) := #[]
  holes : Array (Expr × Ty) := #[]

def simpleTy : G Ty := do
  match ← rnd 12 with
  | 0 | 1 | 2 | 3 => return .nat
  | 4 | 5 => return .prop
  | 6 | 7 => return .fn
  | 8 => return .pred
  | _ => return .pt

def polyId.{u} {α : Sort u} (a : α) : α := a
def polyC.{u, v} {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
class Dec (p : Prop) where
  val : Nat
instance dAnd (p q : Prop) [Dec p] [Dec q] : Dec (p ∧ q) := ⟨Dec.val p + Dec.val q⟩
instance dTrue : Dec True := ⟨1⟩
instance dEq (a b : Nat) : Dec (a = b) := ⟨a⟩
def cnt (p : Prop) [Dec p] : Nat := Dec.val p

/-- What `hint` needs: there's no instance of it but below a binder (`askAt`). -/
class Here where
  val : Nat
@[irreducible] def hl (_ : Nat) : Nat := 0
@[irreducible] def hr (_ : Nat) : Nat := 0
/-- The unification hints of some environments. -/
def hint (a b : Nat) [Here] : Prop := a = b → hl a = hr b
def hint' (a b : Nat) : Prop := a = b → hl a = hr b
axiom he (a b : Nat) : P (hl a) = P (hr b)
/-- `x` behind a cast from `P (hl a)` to `P (hr b)`: it's `x` where these two are one, and stuck where they aren't. -/
def cast (a b x : Expr) : Expr :=
  let nat := mkConst ``Nat
  let p (f : Name) (a : Expr) := mkApp (mkConst ``P) (mkApp (mkConst f) a)
  let motive := .lam `p (mkSort 0) (mkApp2 (mkConst ``Prod [0, 0]) nat nat) .default
  let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x (mkNatLit 0)
  .proj ``Prod 0 (mkAppN (mkConst ``Eq.ndrec [1, 1]) #[mkSort 0, p ``hl a, motive, pair, p ``hr b, mkApp2 (mkConst ``he) a b])

/-- What the constants of `world` make of the type `t`, in the environments that have them: a half of all that's drawn there. -/
def ofWorld (t : Ty) (nat : G Expr) : G (Option Expr) := do
  unless (← getEnv).contains `MF.vf do return none
  if ← oneIn 2 then return none
  if ← oneIn 4 then
    if let .nat := t then return cast (mkNatLit 1) (mkNatLit (← rnd 2)) (← nat)
  if ← oneIn 4 then
    if let some c := (← getEnv).find? `MF.vl then
      match c.type.isForall, t with
      | false, .nat => return mkConst `MF.vl
      | true, .nat => return mkApp (mkConst `MF.vl) (← nat)
      | true, .fn => return mkConst `MF.vl
      | _, _ => pure ()
  if ← oneIn 4 then
    if let .nat := t then
      let i ← mkFreshExprMVar (mkApp (mkConst ``Op) (mkConst ``Nat)) (if ← oneIn 2 then .synthetic else .natural)
      return mkApp4 (mkConst ``Op.op) (mkConst ``Nat) i (← nat) (← nat)
  match t with
  | .nat => if ← oneIn 2 then return mkConst `MF.vc else return mkApp (mkConst `MF.vf) (← nat)
  | .prop => return mkApp (mkConst `MF.vp) (← nat)
  | .fn => return mkConst `MF.vf
  | .pred => return mkConst `MF.vp
  | _ => return none

mutual
partial def pickFrom (xs : Array (Expr × Ty)) (t : Ty) : G (Option Expr) := do
  let c := xs.filter (·.2.same t)
  if c.isEmpty then return none
  return (c[← rnd c.size]!).1

partial def term (p : Pool) (t : Ty) (d : Nat) : G Expr := do
  if let some e ← ofWorld t (term p .nat (d - 1)) then return e
  if ← oneIn 4 then
    if let some e ← pickFrom p.holes t then return e
  if d == 0 || (← oneIn 6) then
    if let some e ← pickFrom p.vars t then return e
    if let some e ← pickFrom p.holes t then return e
    match t with
    | .nat => return mkNatLit (← rnd 3)
    | .prop => return mkConst ``True
    | .pt => return mkApp2 (mkConst ``Pt.mk) (mkNatLit 1) (mkNatLit 2)
    | .vec _ => return mkConst ``Vec.nil
    | _ => pure ()
  let d := d - 1
  match t with
  | .nat =>
    match ← rnd 25 with
    | 17 => do
      let n ← term p .nat d
      return mkApp2 (mkConst ``len) n (← term p (.vec n) d)
    | 18 => do
      let n ← term p .nat d
      return mkApp2 (mkConst ``Ix.val) n (← term p (.ix n) d)
    | 19 | 20 => do
      let t ← tyOf (← simpleTy)
      let u ← if ← oneIn 2 then mkFreshLevelMVar else getLevel t.expr
      return mkApp3 (mkConst ``polyC [1, u]) (mkConst ``Nat) t.expr (← term p .nat d) |> (mkApp · (← term p t d))
    | 21 => do
      let u ← if ← oneIn 2 then mkFreshLevelMVar else pure 1
      return mkApp2 (mkConst ``polyId [u]) (mkConst ``Nat) (← term p .nat d)
    | 22 | 23 => do
      let q ← term p .prop d
      let i ← mkFreshExprMVar (mkApp (mkConst ``Dec) q) (if ← oneIn 2 then .synthetic else .natural)
      return mkApp2 (mkConst ``cnt) q i
    | 0 => return mkNatAdd (← term p .nat d) (← term p .nat d)
    | 1 => return mkNatSucc (← term p .nat d)
    | 2 => return mkApp (mkConst ``dbl) (← term p .nat d)
    | 3 => return mkApp (mkConst ``rd) (← term p .nat d)
    | 4 => return mkApp (mkConst ``ir) (← term p .nat d)
    | 5 | 6 | 7 => return mkApp (← term p .fn d) (← term p .nat d)
    | 8 => return mkApp2 (← term p .fn2 d) (← term p .nat d) (← term p .nat d)
    | 9 => return mkApp (mkConst ``Pt.x) (← term p .pt d)
    | 10 => return .proj ``Pt 1 (← term p .pt d)
    | 11 => return mkApp4 (mkConst ``Op.op) (mkConst ``Nat) (mkConst ``iNat) (← term p .nat d) (← term p .nat d)
    | 12 => return mkApp3 (mkConst ``comp) (← term p .fn d) (← term p .fn d) (← term p .nat d)
    | 13 =>
      let v ← term p .nat d
      withLocalDeclD `z (mkConst ``Nat) fun x => do
        let b ← term { p with vars := p.vars.push (x, .nat) } .nat d
        let b := b.abstract #[x]
        if ← oneIn 2 then return .letE `z (mkConst ``Nat) v b (← oneIn 2) else return mkApp (.lam `z (mkConst ``Nat) b .default) v
    | 14 => return mkApp (mkConst ``pick) (← term p .nat d)
    | 15 => return mkMData {} (← term p .nat d)
    | _ => return mkNatLit (← rnd 4)
  | .prop =>
    match ← rnd 11 with
    | 0 | 1 => return mkApp (mkConst ``P) (← term p .nat d)
    | 2 => return mkApp2 (mkConst ``Q) (← term p .nat d) (← term p .nat d)
    | 3 => return mkApp2 (mkConst ``And) (← term p .prop d) (← term p .prop d)
    | 4 | 5 => return mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (← term p .nat d) (← term p .nat d)
    | 6 => return .forallE `h (← term p .prop d) (← term p .prop d) .default
    | 7 => under `k .nat .prop true
    | 8 => return mkApp (← term p .pred d) (← term p .nat d)
    | 9 => return mkApp (mkConst ``Two) (← term p .nat d)
    | _ => return mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) (← term p .pred d)
  | .fn =>
    match ← rnd 6 with
    | 0 => return mkConst ``dbl
    | 1 => return mkApp2 (mkConst ``comp) (← term p .fn d) (← term p .fn d)
    | 2 => return mkApp (← term p .fn2 d) (← term p .nat d)
    | 3 => return mkApp4 (mkConst ``Op.op) Ty.fn.expr (mkApp3 (mkConst ``iFun) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``iNat)) (← term p .fn d) (← term p .fn d)
    | _ => under `i .nat .nat false
  | .fn2 =>
    match ← rnd 4 with
    | 0 => return mkConst ``Nat.add
    | 1 => return mkApp (mkConst ``flip2) (← term p .fn2 d)
    | _ => under `j .nat .fn false
  | .pred =>
    match ← rnd 3 with
    | 0 => return mkConst ``P
    | 1 => return mkApp (mkConst ``Q) (← term p .nat d)
    | _ => under `m .nat .prop false
  | .pt =>
    match ← rnd 3 with
    | 0 => return mkApp (mkConst ``Pt.swap) (← term p .pt d)
    | _ => return mkApp2 (mkConst ``Pt.mk) (← term p .nat d) (← term p .nat d)
  | .vec n => do
    if ← oneIn 2 then return ← mkFreshExprMVar (mkApp (mkConst ``Vec) n)
    let k ← term p .nat d
    return mkApp3 (mkConst ``Vec.cons) k (← term p .nat d) (← term p (.vec k) d)
  | .ix n => do
    if ← oneIn 2 then return ← mkFreshExprMVar (mkApp (mkConst ``Ix) n) (if ← oneIn 3 then .syntheticOpaque else .natural)
    let i ← term p .nat d
    return mkApp3 (mkConst ``Ix.mk) n i (← mkFreshExprMVar (mkApp2 (mkConst ``Lt) i n))
where
  tyOf (t : Ty) : G Ty := pure t
  under (n : Name) (dom cod : Ty) (pi : Bool) : G Expr :=
    withLocalDeclD n dom.expr fun x => do
      let b ← term { p with vars := p.vars.push (x, dom) } cod (d - 1)
      if pi then return .forallE n dom.expr (b.abstract #[x]) .default else return .lam n dom.expr (b.abstract #[x]) .default
end

/-- A metavariable's place in the output: by the order it was first shown. -/
structure Names where
  mvars : Std.HashMap MVarId Nat := {}
  lmvars : Std.HashMap LMVarId Nat := {}
  todo : Array MVarId := #[]
abbrev S := StateRefT Names MetaM

partial def showLevel (l : Level) : S String := do
  match l with
  | .zero => return "0"
  | .succ l => return s!"{← showLevel l}+1"
  | .max a b => return s!"max({← showLevel a},{← showLevel b})"
  | .imax a b => return s!"imax({← showLevel a},{← showLevel b})"
  | .param n => return s!"{n}"
  | .mvar m =>
    let s ← get
    if let some i := s.lmvars[m]? then return s!"?u{i}"
    let i := s.lmvars.size
    modify fun s => { s with lmvars := s.lmvars.insert m i }
    return s!"?u{i}"

def showMVar (m : MVarId) : S String := do
  let s ← get
  if let some i := s.mvars[m]? then return s!"?{i}"
  let i := s.mvars.size
  modify fun s => { s with mvars := s.mvars.insert m i, todo := s.todo.push m }
  return s!"?{i}"

/-- The term as it is. -/
partial def raw (e : Expr) : S String := do
  match e with
  | .bvar i => return s!"#{i}"
  | .fvar f => return s!"{(← f.findDecl?).elim "lost" (toString ·.userName)}"
  | .mvar m => showMVar m
  | .sort l => return s!"Sort {← showLevel l}"
  | .const c ls => if ls.isEmpty then return s!"{c.replacePrefix `MF .anonymous}" else return s!"{c.replacePrefix `MF .anonymous}.\{{", ".intercalate (← ls.mapM showLevel)}}"
  | .app .. =>
    let mut s := ← raw e.getAppFn
    for a in e.getAppArgs do s := s ++ " " ++ (← raw a)
    return s!"({s})"
  | .lam n d b _ => return s!"(fun {n} : {← raw d} => {← raw b})"
  | .forallE n d b _ => return s!"(∀ {n} : {← raw d}, {← raw b})"
  | .letE n t v b nd => return s!"({if nd then "have" else "let"} {n} : {← raw t} := {← raw v}; {← raw b})"
  | .lit (.natVal n) => return s!"{n}"
  | .lit (.strVal n) => return s!"{repr n}"
  | .mdata _ b => return s!"[{← raw b}]"
  | .proj _ i b => return s!"{← raw b}.{i}"

/-- Every metavariable shown so far with what it stands for, and those that brings. -/
partial def context (types : Bool) : S String := do
  let mut out := #[]
  let mut i := 0
  while i < (← get).todo.size do
    let m := (← get).todo[i]!
    i := i + 1
    let mctx ← getMCtx
    let some d := mctx.findDecl? m | out := out.push s!"{← showMVar m} unknown"; continue
    if let some v := mctx.eAssignment.find? m then
      out := out.push s!"{← showMVar m} := {← withLCtx d.lctx d.localInstances (raw v)}"
    else if let some a := mctx.dAssignment.find? m then
      out := out.push s!"{← showMVar m} {a.fvars.size}:= {← showMVar a.mvarIdPending}"
    if types && !(← m.isAssigned) then
      out := out.push s!"{← showMVar m} : {← withLCtx d.lctx d.localInstances (raw d.type)} {d.depth} {match d.kind with | .natural => "n" | .synthetic => "s" | .syntheticOpaque => "o"} [{" ".intercalate (d.lctx.foldl (init := []) fun l x => if x.isImplementationDetail then l else l ++ [toString x.userName])}]"
  return "; ".intercalate out.toList

def kindOf : G MetavarKind := do
  match ← rnd 6 with
  | 0 => return .synthetic
  | 1 => return .syntheticOpaque
  | _ => return .natural

/-- One metavariable more: free, or assigned a term over what there is; some made under binders. -/
partial def grow (p : Pool) : G Pool := do
  let t ← simpleTy
  match ← rnd 14 with
  | 10 => do
    let n ← term p .nat 2
    let t := if ← oneIn 2 then Ty.vec n else Ty.ix n
    let m ← mkFreshExprMVar t.expr (← kindOf)
    if ← oneIn 3 then m.mvarId!.assign (← term p t 2)
    let e := match t with | .vec n => mkApp2 (mkConst ``len) n m | _ => mkApp2 (mkConst ``Ix.val) n m
    return { p with holes := p.holes.push (e, .nat) }
  | 11 => do
    -- A hole for the type, given to it later or not.
    let ty ← mkFreshExprMVar (mkSort 1)
    let m ← mkFreshExprMVar ty (← kindOf)
    if ← oneIn 2 then ty.mvarId!.assign t.expr
    return { p with holes := p.holes.push (m, t) }
  | 12 | 13 => do
    -- `?g a` with `?g := fun (_ : ?α) => s`: the binder's type goes when it is instantiated.
    let α ← mkFreshExprMVar (mkSort 1)
    let s ← term p t 2
    let g ← mkFreshExprMVar (Expr.forallE `x α t.expr .default) (← kindOf)
    g.mvarId!.assign (.lam `x α s .default)
    let x ← mkFreshExprMVar α
    let q := { p with holes := p.holes.push (mkApp g x, t) }
    if ← oneIn 2 then return { q with holes := q.holes.push (x, .nat) }
    return q
  | 0 | 1 | 2 | 3 =>
    let m ← mkFreshExprMVar t.expr (← kindOf)
    return { p with holes := p.holes.push (m, t) }
  | 4 | 5 | 6 =>
    let m ← mkFreshExprMVar t.expr (← kindOf)
    m.mvarId!.assign (← term p t 3)
    return { p with holes := p.holes.push (m, t) }
  | _ =>
    -- `fun x => ?h` with `?h` under `x` (or `x` and `y`), `?h` assigned or not, before the binder or after.
    let two ← oneIn 3
    let opq ← oneIn 2
    let when_ ← rnd 3
    let (e, late) ← withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
      let xs := if two then #[x, y] else #[x]
      let q := { p with vars := p.vars ++ xs.map (·, Ty.nat) }
      let h ← if two then mkFreshExprMVar (mkConst ``Nat) (if opq then .syntheticOpaque else .natural)
        else withLCtx ((← getLCtx).erase y.fvarId!) (← getLocalInstances) <| mkFreshExprMVar (mkConst ``Nat) (if opq then .syntheticOpaque else .natural)
      let q ← if ← oneIn 3 then grow q else pure q
      if when_ == 1 then h.mvarId!.assign (← term q .nat 3)
      let e ← mkLambdaFVars xs (if ← oneIn 2 then h else mkNatAdd h x)
      let late ← if when_ == 2 && opq then some <$> term q .nat 3 else pure none
      if let some v := late then unless ← h.mvarId!.isAssigned do h.mvarId!.assign v
      return (e, ())
    -- An application of it to arguments instead of the function half of the time.
    let nat := Ty.nat
    let q := { p with holes := p.holes.push (e, if two then .fn2 else .fn) }
    if ← oneIn 2 then
      let a ← term p nat 1
      let b ← term p nat 1
      let ap := if two then (mkApp2 e a b).headBeta else (mkApp e a).headBeta
      return { q with holes := q.holes.push (ap, nat) }
    return q

/-- `e` with one of its parts replaced by a metavariable, or unfolded, or put under a redex. -/
partial def disturb (p : Pool) (e : Expr) : G Expr := do
  let n ← rnd 4
  let go : Expr → G Expr := fun x => do
    match n with
    | 0 => mkFreshExprMVar (← inferType x)
    | 1 => withTransparency .default do return (← unfoldDefinition? x).getD x
    | 2 =>
      if (← inferType x).isConstOf ``Nat then
        return mkApp (.lam `w (mkConst ``Nat) (.bvar 0) .default) x
      else return x
    | _ => instantiateMVars x
  let rec at_ (e : Expr) (d : Nat) : G Expr := do
    if d == 0 || (← oneIn 3) then
      try go e catch _ => return e
    else match e with
      | .app f a => if ← oneIn 2 then return .app f (← at_ a (d-1)) else return .app (← at_ f (d-1)) a
      | .mdata m b => return .mdata m (← at_ b (d-1))
      | .proj n i b => return .proj n i (← at_ b (d-1))
      | _ => return e
  at_ e 4

def transparencies : Array TransparencyMode := #[.reducible, .instances, .implicit, .default, .all, .default, .default]

/-- A question about `a` and `b`: its answer, shown. -/
def question (q : Nat) (a b : Expr) (tr : TransparencyMode) (deep : Bool) : S String := do
  let nm (e : Expr) : S String := raw e
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 => return s!"{← isDefEq a b}"
  | 6 => nm (← whnf a)
  | 7 => nm (← whnfCore a)
  | 8 => nm (← inferType a)
  | 9 => nm (← instantiateMVars a)
  | 10 =>
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    let r ← simp a ctx
    return s!"{← nm r.1.expr} by {← match r.1.proof? with | some p => nm p | none => pure "rfl"}"
  | 11 =>
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    nm (← dsimp a ctx).1
  | 12 => nm (← kabstract a b)
  | 13 =>
    let g ← mkFreshExprSyntheticOpaqueMVar a
    let r ← g.mvarId!.rewrite a (mkConst ``add_c)
    return s!"{← nm r.eNew} by {← nm r.eqProof}"
  | 14 => return s!"{← isDefEqGuarded a b} {← isProp a} {← isProof a}"
  | 15 => return s!"{← approxDefEq (isDefEq a b)}"
  | 16 => return s!"{← fullApproxDefEq (isDefEq a b)}"
  | 17 => return s!"{← withAssignableSyntheticOpaque (isDefEq a b)}"
  | 18 =>
    let r ← withNewMCtxDepth (isDefEq a b)
    return s!"{r}"
  | 19 => nm (← reduce a)
  | 20 =>
    let some e ← unfoldDefinition? a | return "none"
    nm e
  | 21 => withLocalDeclD `v (mkConst ``Nat) fun v => do
    let some x := (← getLCtx).findFromUserName? `a | return "?"
    nm (← mkLambdaFVars #[x.toExpr] a)
  | 22 => return s!"{← nm (← abstractMVars a).expr}"
  | 23 => return s!"{← isDefEq (← inferType a) (← inferType b)} {← isTypeCorrect a}"
  | 24 =>
    let m ← mkFreshExprMVar (← inferType a)
    return s!"{← m.mvarId!.checkedAssign a} {← nm m}"
  | 27 =>
    let nat := mkConst ``Nat
    let one ← synthInstance? (mkApp (mkConst ``Op) nat)
    let two ← synthInstance? (mkApp (mkConst ``Op) Ty.fn.expr)
    return s!"{← one.mapM nm} {← two.mapM nm} {← isDefEq a b}"
  | _ =>
    let r ← whnfR a
    return s!"{← nm r} {← nm (← instantiateMVars r)}"

/-- The question at a place: below an instance that a hint needs, below a variable that is none, about a pair whose halves are the term
itself and the term below the instance, in either order, or about the term where it stands. -/
def askAt (place q : Nat) (a b : Expr) (tr : TransparencyMode) : S String := do
  let below (e : Expr) : MetaM Expr := withLocalDecl `h .instImplicit (mkConst ``Here) fun h => mkLambdaFVars #[h] e
  match place with
  | 1 => withLocalDecl `h .instImplicit (mkConst ``Here) fun _ => question q a b tr false
  | 2 => withLocalDecl `h .default (mkConst ``Nat) fun _ => question q a b tr false
  | 3 =>
    let pair (e : Expr) : MetaM Expr := do mkAppM ``PProd.mk #[e, ← below e]
    question q (← pair a) (← pair b) tr false
  | 4 =>
    let pair (e : Expr) : MetaM Expr := do mkAppM ``PProd.mk #[← below e, e]
    question q (← pair a) (← pair b) tr false
  | _ => question q a b tr false
/-- A place for a question, in the environments that have a hint, and a half of them where the term stands. -/
def place : G Nat := do
  if (← getEnv).contains `MF.vf then rnd 8 else return 0

def one (seed : UInt64) (size : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let s0 ← saveState
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => withLocalDeclD `p (mkSort 0) fun p =>
  withLocalDeclD `f Ty.fn.expr fun f => withLocalDeclD `r Ty.pred.expr fun r =>
  withLetDecl `c nat (mkNatAdd a (mkNatLit 1)) fun c => withLocalDeclD `t (mkConst ``Pt) fun t => do
    let pool : Pool := { vars := #[(a, .nat), (b, .nat), (p, .prop), (f, .fn), (r, .pred), (c, .nat), (t, .pt)] }
    let act : G Unit := do
      let mut pool := pool
      for _ in *...(3 + (← rnd 5)) do pool ← grow pool
      let ty ← simpleTy
      let x ← term pool ty size
      let y ← if ← oneIn 3 then term pool ty size else disturb pool x
      let y ← if ← oneIn 2 then disturb pool y else pure y
      let (q, tr) := (← rnd 28, transparencies[← rnd transparencies.size]!)
      let q2 ← rnd 28
      let (at1, at2) := (← place, ← place)
      let show_ : S Unit := do
        IO.println s!"{seed} {repr tr} {q}: {← raw x} | {← raw y}"
        IO.println s!"  before {← context true}"
        for (q, at_) in #[(q, at1), (q2, at2)] do
          let ans ← try withTransparency tr (askAt at_ q x y tr) catch ex => pure s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
          let c ← context false
          IO.println s!"  {q} answers {ans}\n    after {c}"
      show_.run' {}
    try act.run' (seed * 2654435761 + 88172645463325252) catch ex => IO.println s!"{seed} made nothing: {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
  s0.restore

def run (from_ to_ size : Nat) : CoreM Unit := do
  for i in [from_:to_] do
    try withCurrHeartbeats (one i.toUInt64 size).run' catch ex => IO.println s!"{i} throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"

/-- `c` as a unification hint from here on. (It's right where the two irreducible functions unfold.) -/
def addHint (c : Name) : CoreM Unit := (withTransparency .all (addUnificationHint c .global)).run'

/-- The environment number `k`: `vc`, `vf`, `vp` and `vt` mean something else in each, one of another reducibility; four of them have a
`simp` theorem and an instance more. Four have a unification hint that needs an instance, two one that needs none. -/
def world (k : Nat) : CoreM Environment := withCurrHeartbeats do
  let before ← getEnv
  let (nat, lit) := (mkConst ``Nat, mkNatLit (k % 3))
  let define (n : Name) (type value : Expr) (height : UInt32) : CoreM Unit :=
    addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .regular height, safety := .safe }
  define `MF.vc nat lit 1
  let body := match k % 4 with
    | 0 => .bvar 0
    | 1 => mkNatSucc (.bvar 0)
    | 2 => mkNatAdd (.bvar 0) (mkConst `MF.vc)
    | _ => mkApp (mkConst ``dbl) (.bvar 0)
  define `MF.vf Ty.fn.expr (.lam `n nat body .default) (1 + k.toUInt32 % 5)
  let body := match k % 3 with
    | 0 => mkApp (mkConst ``P) (.bvar 0)
    | 1 => mkApp2 (mkConst ``And) (mkApp (mkConst ``P) (.bvar 0)) (mkApp (mkConst ``P) (mkApp (mkConst `MF.vf) (.bvar 0)))
    | _ => mkConst ``True
  define `MF.vp Ty.pred.expr (.lam `n nat body .default) (5 - k.toUInt32 % 4)
  let eq := mkApp3 (mkConst ``Eq [1]) nat (mkConst `MF.vc) lit
  addDecl <| .thmDecl { name := `MF.vt, levelParams := [], type := eq, value := mkApp2 (mkConst ``Eq.refl [1]) nat lit }
  setReducibilityStatus `MF.vf (#[.reducible, .semireducible, .irreducible][k % 3]!)
  match k % 4 with
  | 0 | 1 => addHint ``hint
  | 2 => addHint ``hint'
  | _ => pure ()
  if k ≥ 4 then
    setReducibilityStatus `MF.vc .irreducible
    let type := mkApp (mkConst ``Op) nat
    define `MF.vi type (mkApp2 (mkConst ``Op.mk) nat (mkConst ``Nat.mul)) 1
    setReducibilityStatus `MF.vi .reducible
    let add : MetaM Unit := do
      addSimpTheorem simpExtension `MF.vt (post := true) (inv := false) .global 1000
      addInstance `MF.vi .global 2000
    add.run'
  let after ← getEnv
  setEnv before
  return after

/-- The environment `env`, number `k`, with the constants that it has, of which `vf` is of another reducibility, `vt` no `simp` theorem
and `vi` no instance: as below `attribute [reducible] vf`, `attribute [-simp] vt` and `attribute [-instance] vi`. Four have a hint more. -/
def changed (k : Nat) (env : Environment) : CoreM Environment := withCurrHeartbeats do
  let before ← getEnv
  setEnv env
  setReducibilityStatus `MF.vf (#[.irreducible, .reducible, .semireducible][k % 3]!)
  match k % 4 with
  | 1 => addHint ``hint'
  | 3 => addHint ``hint
  | _ => pure ()
  if k ≥ 4 then
    Attribute.erase `MF.vt `simp
    Attribute.erase `MF.vi `instance
  let after ← getEnv
  setEnv before
  return after

def options (r : Nat) (o : Options) : Options :=
  match r % 7 with
  | 0 => o.set `smartUnfolding false
  | 1 => o.set `maxRecDepth 60
  | 2 => o.set `synthInstance.maxSize 1
  | 3 => o.set `backward.isDefEq.lazyWhnfCore false
  | _ => o

/-- `env` with one constant more, which its questions name or look for: an equation theorem's name or a smart unfolding's isn't found before
and found after it, or the constant has a name that others give to something else. -/
def later (k : Nat) (env : Environment) : CoreM Environment := withCurrHeartbeats do
  let before ← getEnv
  setEnv env
  let nat := mkConst ``Nat
  let new (n : Name) (type value : Expr) : CoreM Unit := do
    unless (← getEnv).contains n do
      addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .regular 2, safety := .safe }
  match k % 4 with
  | 0 => new `MF.vl nat (mkNatLit 1)
  | 1 => new `MF.vl Ty.fn.expr (.lam `n nat (.bvar 0) .default)
  | 2 => new `MF.vf._sunfold Ty.fn.expr (.lam `n nat (mkNatSucc (mkNatSucc (.bvar 0))) .default)
  | _ =>
    unless (← getEnv).contains `MF.vj do
      let type := mkApp (mkConst ``Op) nat
      new `MF.vj type (mkApp2 (mkConst ``Op.mk) nat (mkConst ``Nat.sub))
      setReducibilityStatus `MF.vj .reducible
      (addInstance `MF.vj .global 3000).run'
  let after ← getEnv
  setEnv before
  return after

/-- Questions in one run of `Meta`, the environment or the options changed between them: what Lean keeps there of the ones before
(`Meta.State.cache`) is what answers the later ones, too, right or not. -/
def inOneRun (worlds : Array Environment) (seed : UInt64) (o : Options) : MetaM Unit := do
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => withLocalDeclD `f Ty.fn.expr fun f => do
    let act : G Unit := do
      let pool : Pool := { vars := #[(a, .nat), (b, .nat), (f, .fn)] }
      let pool ← grow pool
      let ty ← simpleTy
      let x ← term pool ty 3
      let y ← disturb pool x
      let (q, tr) := (← rnd 28, transparencies[← rnd transparencies.size]!)
      let ask (q at_ : Nat) : S Unit := do
        let ans ← try withTransparency tr (askAt at_ q x y tr) catch ex => pure s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
        IO.println s!"  {q} answers {ans}\n    after {← context false}"
        -- (DIFFERENCES.md, "Generated metavariable and unique IDs": since Lean 4.37.0 a `simp` that was run before can take names again for the
        -- type of a `fun` that it makes anew, and slean's finds it. What's asked next has the same names on both sides, whatever it took.)
        if q == 10 && Lean.version.minor ≥ 37 then
          modifyThe Core.State fun st => { st with ngen := { st.ngen with idx := (st.ngen.idx / 1000 + 1) * 1000 } }
      let ks := #[← rnd 17, ← rnd 17, ← rnd 17]
      let q2 ← rnd 28
      let (at1, at2) := (← place, ← place)
      let act : S Unit := do
        IO.println s!"{repr tr}: {← raw x} | {← raw y}"
        for k in ks do
          for (q, at_) in #[(q, at1), (q2, at2)] do
            ask q at_
            withOptions (fun _ => o) (ask q at_)
          -- (Constants alone: an environment without those that the terms name isn't one that `Meta` has to do with.)
          setEnv (worlds[k]?.getD (← getEnv))
        for (q, at_) in #[(q, at2), (q2, at1)] do ask q at_
      act.run' {}
    try act.run' (seed * 2654435761 + 88172645463325252) catch ex => IO.println s!"made nothing: {(← ex.toMessageData.toString).takeWhile (· != '\n')}"

/-- A question that the heartbeats end, wherever that is. It says nothing, as slean and Lean needn't end it at the same place; the next one
has to find nothing of it. -/
def cutOff (q size limit : Nat) : CoreM Unit := do
  let before ← get
  discard <| IO.FS.withIsolatedStreams do
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) <| withCurrHeartbeats (one q.toUInt64 size).run') fun _ => pure ()
  set before

/-- `n` questions in random order, by numbers from `seed` on, of `most` different ones; the hash of what each says, or all of it. -/
def inAnyOrder (seed n most size : Nat) (whole : Option Nat := none) : CoreM Unit := do
  let base ← getEnv
  let mut worlds ← (Array.range 8).mapM world
  worlds := worlds ++ (← worlds.mapIdxM changed)
  let mut last := worlds
  let mut s : UInt64 := seed.toUInt64 * 2654435761 + 88172645463325252
  for i in [0:n] do
    s := s ^^^ (s <<< 13)
    s := s ^^^ (s >>> 7)
    s := s ^^^ (s <<< 17)
    let r := (s >>> 11).toNat
    let (k, o, q) := (r % 16, r / 640, r / 4480 % most)
    let d := (mixHash s 0x9e3779b97f4a7c15).toNat
    -- Now and then an environment is made anew: the same one as another object, where the one before may have been.
    if r / 16 % 40 == 0 then
      let w ← if k < 8 then world k else changed (k - 8) (worlds[k - 8]?.getD base)
      worlds := worlds.modify k fun _ => w
    -- Now and then the questions go on in one made from the last one of its number, with a constant more, as below a declaration.
    if d % 5 == 0 then
      let was := last[k]?.getD base
      last := last.set! k (← if was.contains `MF.vl && was.contains `MF.vf._sunfold && was.contains `MF.vj then pure (worlds[k]?.getD base) else later (d / 5) was)
    let env := (if d / 20 % 2 == 0 then last else worlds)[k]?.getD base
    setEnv env
    if d / 40 % 6 == 0 then cutOff q size (50 <<< (d / 240 % 10))
    -- A question that comes to the limit of heartbeats says that and nothing else, as the two sides needn't come to it alike, and the next one
    -- begins as if it hadn't been asked: with names of its own.
    let names := (i + 1) * 100000
    modify fun st => { st with ngen := { st.ngen with idx := names } }
    let before ← get
    let (says, limit) ← IO.FS.withIsolatedStreams do
      tryCatchRuntimeEx (withOptions (options o) <| withCurrHeartbeats do
          if d / 2400 % 7 == 0 then (inOneRun (worlds.push env) s (options (o + 1) {})).run' else (one q.toUInt64 size).run'
          return false)
        fun ex => do
          if ex.isMaxHeartbeat then return true
          IO.println s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
          return false
    let taken := (← getNGen).idx - names
    if limit then set before
    setEnv base
    IO.println s!"{i}: {q} in {k} under {o % 7} {if limit then "comes to the limit of heartbeats" else s!"says {hash says} with {taken} names"}"
    if whole == some i then IO.println says
end MF

run_cmd do
  for s in [1057, 1737, 3008, 3496, 4366, 5203, 5339, 7487, 8313, 9929, 10433, 10807, 12181, 12504, 12557, 13839,
      13855, 14007, 14386, 14398, 15556, 15842, 16029, 18095, 18399, 18989, 19684] do
    Elab.Command.liftCoreM (MF.run s (s + 1) 4)
run_cmd do
  for s in [2011729, 2204382] do
    Elab.Command.liftCoreM (MF.run s (s + 1) 6)

run_cmd Elab.Command.liftCoreM (MF.inAnyOrder (seed := 1) (n := 1000) (most := 100) (size := 4))
