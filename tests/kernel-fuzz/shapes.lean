import Lean
open Lean
set_option linter.unusedVariables false
set_option linter.defProp false

/-! spec 040 FR100: random questions for the kernel about terms whose parts need not fit, whose answers
`cargo xtask oracle kernel-fuzz` compares with stock Lean's. A case is its number: the same two terms in
every run, and what `Kernel.whnf` and `Kernel.check` make of each and `Kernel.isDefEq` of both.

Each term is one that a rule of the kernel looks at (a projection, an eta expansion, a recursor's or a
quotient's reduction, a constant at some universe levels, a comparison with `true`, a `let`, a literal), its
parts taken from terms of several types: a projection out of another structure, functions whose domains
differ, two proofs of different propositions, elements of two types without fields, one head on two and on
three arguments. The second term is often the first one with a part exchanged, or what the rule should
find equal to it.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself). -/

universe u v
noncomputable section
structure S where
  a : Nat
  b : Nat
/-- `S` under another name. -/
structure S' where
  a : Nat
  b : Nat
structure Only where
  a : Nat
structure U : Type
/-- Another type without fields. -/
structure U' : Type
structure D (α : Type) where
  n : Nat
  x : α
/-- A structure whose second field is a proof. -/
structure Big where
  n : Nat
  h : n = n
/-- A structure that is a proposition. -/
structure Pf : Prop where
  l : True
  r : 1 = 1
/-- A proposition with one constructor, which holds data. -/
inductive PfD : Prop where
  | mk (n : Nat) (h : n = n) : PfD
inductive Two where
  | l : Nat → Nat → Two
  | r : Two
/-- One constructor, and an index. -/
inductive Ix : Nat → Type where
  | mk (n m : Nat) : Ix n
inductive K0 : Nat → Prop where
  | mk : K0 0
inductive Two' : Prop where
  | l : True → Two'
  | r : Two'

axiom n : Nat
axiom m : Nat
axiom s : S
axiom t : S
axiom s' : S'
axiom one : Only
axiom u : U
axiom w : U
axiom u' : U'
axiom pu : PUnit.{1}
axiom d : D Nat
axiom dB : D Bool
axiom big : Big
axiom pf : Pf
axiom pfd : PfD
axiom two : Two
axiom two' : Two'
axiom ix : Ix 0
axiom k0 : K0 0
axiom kn : K0 n
axiom P : Prop
axiom P' : Prop
axiom hp : P
axiom hq : P
axiom hp' : P'
axiom fN : Nat → Nat
axiom fB : Bool → Nat
axiom fS : S → Nat
axiom fP : P → Nat
axiom fNN : Nat → Nat → Nat
axiom gN : Nat → S
axiom three : Nat → Nat → Nat → S
def Rel (a b : Nat) : Prop := a = b
def Rel' (a b : Nat) : Prop := b = a
axiom qx : Quot Rel
axiom q3 : Nat → Nat → Nat → Quot Rel
def idS (x : S) : S := x
def idN (x : Nat) : Nat := x
abbrev idA (x : Nat) : Nat := x
def fst (x : S) : Nat := x.a
def poly.{l} (α : Sort l) (x : α) : α := x
def at' (α : Type) (x : α) : α := x
def two2 (x y : Nat) : Nat := fNN x y
/-- Statements that say something else at another level. -/
def lv.{l} (x : Nat) : Prop := ∀ α : Sort l, α → x = x
def lvT.{l} (x : Nat) : Type l := (fun _ : Nat => PUnit.{l+1}) x
axiom lc.{l} : Nat → PUnit.{l+1} → Nat
def leq (x y : Nat) : Bool := Nat.ble x y
end

structure G where
  s : UInt64
abbrev M := StateM G
def rnd (k : Nat) : M Nat := do
  let g ← get
  let s := g.s ^^^ (g.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set { g with s }
  return ((s >>> 11).toNat) % k
def oneIn (k : Nat) : M Bool := return (← rnd k) == 0
instance : Inhabited Expr := ⟨.bvar 0⟩
def choose [Inhabited α] (l : List α) : M α := return l[(← rnd l.length)]!
def c (n : Name) (xs : Array Expr := #[]) : Expr := mkAppN (mkConst n) xs
def nat := mkConst ``Nat
def lit (n : Nat) := mkRawNatLit n
def lam (t b : Expr) := mkLambda `x .default t b
def pi (t b : Expr) := mkForall `x .default t b

def number : M Expr := do
  match ← rnd 6 with
  | 0 | 1 => return lit (← rnd 3)
  | 2 => return lit (2 ^ 64 - 1 + (← rnd 3))
  | 3 => choose [mkConst ``n, mkConst ``m, mkConst ``Nat.zero]
  | 4 => return c ``Nat.succ #[← choose [lit 0, lit 1, lit (2 ^ 64 - 1), mkConst ``n]]
  | _ => return c ``Nat.add #[← choose [lit 1, mkConst ``n], lit (← rnd 3)]

/-- An axiom of some type, or a small term of one. -/
def atom : M Expr := do
  match ← rnd 4 with
  | 0 => number
  | 1 => choose (([``s, ``t, ``s', ``one, ``u, ``w, ``u', ``pu, ``d, ``dB, ``big, ``two, ``ix, ``qx].map fun n => if n == ``pu then mkConst n else mkConst n))
  | 2 => choose ([``pf, ``pfd, ``hp, ``hq, ``hp', ``k0, ``kn, ``two', ``True.intro, ``U.mk, ``U'.mk].map (mkConst ·))
  | _ => choose [mkConst ``PUnit.unit [1], mkConst ``PUnit.unit [2], mkConst ``Bool.true, mkConst ``Bool.false, mkConst ``Two.r, mkConst ``Two'.r, mkApp2 (mkConst ``Eq.refl [1]) nat (lit 1)]

def aType : M Expr := do
  match ← rnd 3 with
  | 0 => choose ([``Nat, ``Bool, ``S, ``S', ``Only, ``U, ``U', ``Big, ``Two].map (mkConst ·))
  | 1 => choose ([``P, ``P', ``Pf, ``PfD, ``True, ``Two'].map (mkConst ·) ++ [c ``K0 #[lit 0], c ``K0 #[mkConst ``n]])
  | _ => choose [mkSort 0, mkSort 1, mkSort 2, pi nat nat, pi (mkConst ``Bool) nat, c ``D #[nat], c ``Ix #[lit 0], c ``Ix #[mkConst ``n], mkApp2 (mkConst ``Quot [1]) nat (mkConst ``Rel), mkConst ``PUnit [1], mkConst ``PUnit [2]]

def fn : M Expr := do
  choose ([``fN, ``fB, ``fS, ``fP, ``fNN, ``gN, ``idN, ``idA, ``Nat.succ, ``S.mk, ``S'.mk, ``Two.l, ``Ix.mk, ``S.a, ``fst].map (mkConst ·))

def level : M Level := choose [.zero, 1, 2, .param `u, .param `v, .max (.param `u) (.param `v), .succ (.param `u), .imax (.param `u) .zero, .max 1 (.param `u)]

/-- A structure's name, or another type's, for a projection; and a field. -/
def aField : M (Name × Nat) := do
  return (← choose [``S, ``S, ``S', ``Only, ``U, ``D, ``Big, ``Pf, ``PfD, ``Two, ``Ix, ``K0, ``Two', ``Nat, ``Bool, ``Eq, ``PUnit, ``And, ``String, ``Quot, `nothing], ← rnd 3)

/-- A term one of the kernel's rules is about, with parts of any type. -/
partial def term (depth : Nat) : M Expr := do
  if depth == 0 then return ← atom
  let any : M Expr := do if ← oneIn 3 then atom else term (depth - 1)
  match ← rnd 30 with
  | 0 | 1 | 2 =>
    let (n, i) ← aField
    return .proj n i (← any)
  | 3 | 4 =>
    -- a constructor, of all its arguments mostly
    let (k, args) ← choose [(``S.mk, 2), (``S.mk, 2), (``S'.mk, 2), (``Only.mk, 1), (``Big.mk, 2), (``Pf.mk, 2), (``PfD.mk, 2), (``Two.l, 2), (``Two'.l, 1), (``Ix.mk, 2), (``U.mk, 0), (``U'.mk, 0)]
    let mut xs := #[]
    for _ in [0 : args] do xs := xs.push (← any)
    if ← oneIn 12 then xs := xs.push (← any)
    return c k xs
  | 5 => return mkApp4 (mkConst (← choose [``D.mk]) []) (← aType) (← any) (← any) (← atom) |>.appFn!
  | 6 | 7 => return mkApp (← fn) (← any)
  | 8 => return mkApp2 (← fn) (← any) (← any)
  | 9 =>
    -- a function that is another one's eta expansion, or nearly
    return lam (← aType) (mkApp (← fn) (← if ← oneIn 4 then any else pure (.bvar 0)))
  | 10 => return lam (← aType) (← any)
  | 11 | 12 =>
    -- a structure's recursor, or a proposition's, or an enumeration's
    let v ← any
    let e ← any
    let motive (T : Expr) := lam T nat
    let f2 := lam nat (lam nat (← choose [.bvar 0, .bvar 1, lit 1]))
    match ← rnd 9 with
    | 0 | 1 => return mkAppN (mkConst ``S.rec [1]) #[motive (mkConst ``S), f2, e]
    | 2 => return mkAppN (mkConst ``S'.rec [1]) #[motive (mkConst ``S'), f2, e]
    | 3 => return mkAppN (mkConst ``Pf.rec [1]) #[motive (mkConst ``Pf), lam (mkConst ``True) (lam (mkApp3 (mkConst ``Eq [1]) nat (lit 1) (lit 1)) (lit 1)), e]
    | 4 => return mkAppN (mkConst ``U.rec [1]) #[motive (mkConst ``U), v, e]
    | 5 => return mkAppN (mkConst ``True.rec [1]) #[motive (mkConst ``True), v, e]
    | 6 => return mkAppN (mkConst ``K0.rec [1]) #[lam nat (lam (c ``K0 #[.bvar 0]) nat), v, ← number, e]
    | 7 => return mkAppN (mkConst ``Two.rec [1]) #[motive (mkConst ``Two), f2, v, e]
    | _ => return mkAppN (mkConst ``Bool.rec [1]) #[motive (mkConst ``Bool), v, ← any, e]
  | 13 | 14 =>
    let q ← match ← rnd 6 with
      | 0 => pure (mkConst ``qx)
      | 1 => return c ``q3 #[← number, ← number, ← number]
      | 2 => pure (c ``q3 #[← number, ← number, ← number])
      | 3 => pure (c ``three #[← number, ← number, ← number])
      | 4 => any
      | _ => pure (mkApp3 (mkConst ``Quot.mk [1]) nat (mkConst (← choose [``Rel, ``Rel, ``Rel'])) (← any))
    if ← oneIn 5 then return mkApp5 (mkConst ``Quot.ind [1]) nat (mkConst ``Rel) (lam (mkApp2 (mkConst ``Quot [1]) nat (mkConst ``Rel)) (mkConst ``True)) (lam nat (mkConst ``True.intro)) q
    let h := lam nat (lam nat (lam (c ``Rel #[.bvar 1, .bvar 0]) (.bvar 0)))
    return mkAppN (mkConst ``Quot.lift [1, 1]) #[nat, mkConst ``Rel, nat, ← choose [mkConst ``idN, lam nat (.bvar 0), mkConst ``fN], h, q]
  | 15 | 16 =>
    match ← rnd 6 with
    | 0 => return mkApp (mkConst ``lv [← level]) (← number)
    | 1 => return mkApp (mkConst ``lvT [← level]) (← number)
    | 2 => let l ← level; return mkApp2 (mkConst ``lc [l]) (← number) (mkConst ``PUnit.unit [.succ (← if ← oneIn 3 then level else pure l)])
    | 3 => return mkConst ``PUnit [← level]
    | 4 => return mkSort (← level)
    | _ => return mkApp2 (mkConst ``poly (← choose [[1], [0], [.param `u], [], [1, 1]])) (← aType) (← any)
  | 17 =>
    -- one head on two arguments or three
    let x ← any
    let h ← choose [mkConst ``at', mkConst ``poly [1]]
    if ← oneIn 2 then return mkApp2 h (← aType) x
    return mkApp3 h (← choose [pi nat nat, nat]) (← choose [lam nat (.bvar 0), mkConst ``fN, lit 1]) x
  | 18 | 19 =>
    let op ← choose [``Nat.ble, ``Nat.beq, ``leq, ``Nat.sub, ``Nat.div, ``Nat.mod]
    return c op #[← number, ← number]
  | 20 | 21 =>
    let ty ← if ← oneIn 2 then aType else any
    return .letE `y ty (← any) (← if ← oneIn 2 then pure (.bvar 0) else any) false
  | 22 => return pi (← if ← oneIn 2 then aType else any) (← if ← oneIn 2 then aType else any)
  | 23 => return mkApp3 (mkConst ``Eq [← if ← oneIn 6 then level else pure 1]) (← aType) (← any) (← any)
  | 24 =>
    let l ← choose ["", "a", "ab", "é", "\x00", "𝔸x"]
    let chars := l.toList.foldr (fun ch r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Char) (c ``Char.ofNat #[lit ch.toNat]) r) (mkApp (mkConst ``List.nil [0]) (mkConst ``Char))
    choose [mkStrLit l, mkStrLit l, c ``String.ofList #[chars], .proj ``String 0 (mkStrLit l), c ``String.utf8ByteSize #[mkStrLit l], c ``String.append #[mkStrLit l, mkStrLit "b"]]
  | 25 =>
    -- a number's recursor
    -- (one that asks for the result before goes through every smaller number)
    let k ← rnd 4
    let step := if k == 0 then .bvar 0 else if k == 1 then lit 1 else .bvar 1
    return mkAppN (mkConst ``Nat.rec [1]) #[lam nat nat, ← any, lam nat (lam nat step), ← if k == 0 then lit <$> rnd 40 else number]
  | 26 => return c ``idS #[← any]
  | 27 => return .mdata ({} : MData) (← any)
  | 28 => return mkApp (lam (← aType) (← if ← oneIn 2 then pure (.bvar 0) else any)) (← any)
  | _ => any

/-- `e` with the pieces `f` has another for, met in order. -/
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

/-- `e` with its `k`-th piece, for a random `k`, made `x`. -/
def plug (x e : Expr) : M Expr := do
  let k ← rnd 12
  let step (_ : Expr) : StateM Nat (Option Expr) := do
    let n ← get
    set (n + 1)
    return if n == k then some x else none
  return ((Lean.Expr.replaceM' step e).run 0).1

/-- `e` with its universe levels, or a structure's name, another's here and there. -/
def exchange (e : Expr) : M Expr := do
  let l ← level
  let k ← rnd 3
  let other (n : Name) : Name := (match k with
    | 0 => [(``s, ``t), (``S, ``S'), (``s, ``s'), (``hp, ``hq), (``u, ``w), (``n, ``m)]
    | 1 => [(``S.mk, ``S'.mk), (``u, ``u'), (``hp, ``hp'), (``fN, ``fB), (``Rel, ``Rel'), (``Bool.true, ``Bool.false)]
    | _ => [(``U.mk, ``U'.mk), (``k0, ``kn), (``s, ``s'), (``P, ``P'), (``Nat, ``Bool)]).lookup n |>.getD n
  return e.replace fun
    | .const n us => some (mkConst (other n) (if us.length == 1 && k == 2 then [l] else us))
    | .sort _ => if k == 2 then some (mkSort l) else none
    | .proj n i b => if k == 0 && other n != n then some (.proj (other n) i b) else none
    | _ => none

/-- Whether a kernel could count from a large number of the two terms down to zero: one that a recursion goes
through, or an operand of an operation that is unfolded, for the other operand is no number in one of the
terms, or it has a third one. -/
def counts (env : Environment) (a b : Expr) : Bool :=
  let large (e : Expr) := (e.find? fun
    | .lit (.natVal n) => n > 1000
    | _ => false).isSome
  let arity (c : Name) := (env.find? c).elim 0 (·.type.getForallBinderNames.length)
  let unfolds (e : Expr) := (e.find? fun
    | .app (.app (.app (.app (.const ``Nat.rec _) _) _) (.lam _ _ (.lam _ _ (.bvar 0) _) _)) _ => true
    | e@(.app f x) =>
      (match f with
        | .app (.const op _) a => [``Nat.sub, ``Nat.div, ``Nat.mod, ``Nat.add].contains op && !(a.isRawNatLit && x.isRawNatLit)
        | _ => false)
      || e.getAppNumArgs > match e.getAppFn with
        | .const c _ => arity c
        | .lam .. => e.getAppFn.getNumHeadLambdas
        | _ => 0
    | _ => false).isSome
  (large a || large b) && (unfolds a || unfolds b)

/-- Two terms to ask about. -/
partial def questions (env : Environment) : M (Expr × Expr) := do
  let a ← term (← choose [1, 1, 2, 2, 3])
  let b ← match ← rnd 14 with
    | 0 | 1 => term (← choose [0, 1, 1, 2])
    | 2 | 3 | 4 => exchange a
    | 5 | 6 => plug (← atom) a
    | 7 => pure (mkApp (lam (← aType) (.bvar 0)) a)
    | 8 =>
      -- the structure made again of its fields, of this one's or of another's
      let (n, k, i) ← choose [(``S, ``S.mk, 2), (``S, ``S.mk, 2), (``S', ``S'.mk, 2), (``Only, ``Only.mk, 1), (``Big, ``Big.mk, 2), (``Pf, ``Pf.mk, 2)]
      let from_ ← if ← oneIn 3 then (·.1) <$> aField else pure n
      let e ← if ← oneIn 3 then atom else pure a
      pure (c k ((List.range i).map fun j => if j + 1 == i && i > 1 && from_ != n then .proj n 0 e else .proj from_ j e).toArray)
    | 9 =>
      -- eta, over this domain or another
      pure (lam (← aType) (mkApp a (.bvar 0)))
    | 10 | 11 => choose [mkConst ``Bool.true, mkConst ``Bool.false, mkConst ``True, lit 0, lit 1, mkConst ``True.intro]
    | 12 => atom
    | _ => pure a
  if counts env a b then questions env
  else if ← oneIn 2 then return (b, a)
  else return (a, b)

/-- A hash of a term that tells apart binder names, binder infos and metadata. -/
partial def full (e : Expr) : UInt64 := match e with
  | .app f a => mixHash 3 (mixHash (full f) (full a))
  | .lam n t b i => mixHash 5 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .forallE n t b i => mixHash 7 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .letE n t v b d => mixHash 11 (mixHash (mixHash (hash n) (hash d)) (mixHash (full t) (mixHash (full v) (full b))))
  | .mdata m b => mixHash 13 (mixHash (hash (toString m)) (full b))
  | .proj n i b => mixHash 17 (mixHash (mixHash (hash n) (hash i)) (full b))
  | e => hash e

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
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  let kind (e : Kernel.Exception) : String := match e with
    | .deterministicTimeout | .deepRecursion => "limit"
    | e => s!"({holds e})"
  for i in [first : first + count] do
    let (a, b) := ((questions env).run { s := UInt64.ofNat (i * 2654435761 + 88172645463325252) }).1
    if show? then
      IO.println s!"  {a}\n  {b}"
      (← IO.getStdout).flush
    let mut out := ""
    for e in [a, b] do
      for r in [Kernel.whnf env {} e, Kernel.check env {} e] do
        out := out ++ " " ++ match r with
          | .ok r => toString (full r)
          | .error x => kind x
    out := out ++ " " ++ match Kernel.isDefEq env {} a b with
      | .ok r => toString r
      | .error x => kind x
    IO.println s!"{i}: accept{out}"
    if show? then
      for e in [a, b] do
        for (l, r) in [("whnf", Kernel.whnf env {} e), ("check", Kernel.check env {} e)] do
          match r with
          | .ok r => IO.println s!"  {l} {r}"
          | .error x => IO.println s!"  {l}: {← (x.toMessageData {}).toString}"
      match Kernel.isDefEq env {} a b with
      | .ok r => IO.println s!"  equal {r}"
      | .error x => IO.println s!"  equal: {← (x.toMessageData {}).toString}"
