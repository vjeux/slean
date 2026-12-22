import Lean
open Lean
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option linter.defProp false

/-! spec 040 FR100: random inductive declarations for the kernel, whose answers `cargo xtask oracle
kernel-fuzz` compares with stock Lean's. A case is its number: the same declaration in every run.

One type or two, parameters, indices, universe levels, `unsafe`; fields that hold the type itself, through
functions, containers and definitions that compute (on a theorem's proof too); now and then a piece Lean's
kernel refuses. Printed are the verdict and a hash of every constant the kernel generated (binder names,
binder infos and metadata included), then what the kernel says of two statements about the new types
(structure eta, unit-like); of a rejection, all its exception holds.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself),
`KERNEL_FUZZ_ODD` (with something Lean refuses, most of the time). -/

universe u v
noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
theorem Q2 : Acc R () := Q
def QD : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()

structure S where
  a : Nat
  b : Nat
axiom PN : Nat → Prop
axiom V : Nat → Type
axiom op : Sort u → Type

/-! Types that compute. -/
def thru (p : Acc R ()) (X : Sort u) : Sort u := Acc.rec (motive := fun _ _ => Sort u) (fun _ _ _ => X) p
def drop' (p : Acc R ()) (_ : Sort u) : Type := Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => Nat) p
def arrow' (p : Acc R ()) (X : Sort u) (Y : Sort v) : Sort (imax u v) :=
  Acc.rec (motive := fun _ _ => Sort (imax u v)) (fun _ _ _ => X → Y) p
def typ (p : Acc R ()) : Type (u+1) := Acc.rec (motive := fun _ _ => Type (u+1)) (fun _ _ _ => Type u) p
def srt (p : Acc R ()) : Type u := Acc.rec (motive := fun _ _ => Type u) (fun _ _ _ => Sort u) p
def famN (p : Acc R ()) : Type 1 := Acc.rec (motive := fun _ _ => Type 1) (fun _ _ _ => Nat → Type) p
def keep (X : Sort u) (_ : Nat) : Sort u := X
abbrev keepA (X : Sort u) (_ : Nat) : Sort u := X
def drop (_ : Sort u) : Type := Nat
abbrev dropA (_ : Sort u) : Type := Nat
def arrow (X : Sort u) (Y : Sort v) : Sort (imax u v) := X → Y
def sel (b : Bool) (X Y : Sort u) : Sort u := match b with
  | true => X
  | false => Y
def iter (n : Nat) (X : Sort u) : Sort u := Nat.rec (motive := fun _ => Sort u) X (fun _ ih => ih) n
structure Box where
  ty : Sort u
opaque opq (X : Type) : Type
theorem one : (1 : Nat) = 1 := rfl
def cast' (X : Sort u) : Sort u := Eq.rec (motive := fun _ _ => Sort u) X one
def viaQ (X : Sort u) : Sort u := Quot.lift (r := fun (_ _ : Nat) => False) (fun _ => X) (fun _ _ h => False.elim h) (Quot.mk _ 0)
def viaS (s : S) (X : Sort u) : Sort u := match s with
  | ⟨_, _⟩ => X
def viaStr (X : Sort u) : Sort u := match "a" with
  | "a" => X
  | _ => X

/-! Containers. -/
inductive PL (α : Sort u) : Sort (max 1 u) where
  | nil : PL α
  | cons : α → PL α → PL α
inductive Vc (α : Sort u) : Nat → Sort (max 1 u) where
  | nil : Vc α 0
  | cons : (n : Nat) → α → Vc α n → Vc α (n + 1)
inductive Nst (α : Sort u) : Sort (max 1 u) where
  | z : Nst α
  | mk : PL (Nst α) → α → Nst α
mutual
inductive MA (α : Sort u) : Sort (max 1 u) where
  | z : MA α
  | a : α → MB α → MA α
inductive MB (α : Sort u) : Sort (max 1 u) where
  | b : MA α → MB α
end
inductive Fnc (α : Sort u) : Sort (max 1 u) where
  | mk : (Nat → α) → Fnc α
inductive Ngt (α : Sort u) : Sort (max 1 u) where
  | mk : (α → Nat) → Ngt α
inductive Non (α : Sort u) : Prop where
  | intro : α → Non α
inductive Two (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | l : α → Two α β
  | r : β → Two α β
structure Str (α : Sort u) : Sort (max 1 u) where
  fst : α
  snd : Nat
inductive Ixd (α : Sort u) : α → Sort (max 1 u) where
  | mk : (a : α) → Ixd α a
inductive Fam (α : Nat → Sort u) : Sort (max 1 u) where
  | mk : (n : Nat) → α n → Fam α
inductive Prm (n : Nat) (α : Sort u) : Sort (max 1 u) where
  | mk : α → n = n → Prm n α
def LL (α : Sort u) : Sort (max 1 u) := PL α
end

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
def choose [Inhabited α] (l : List α) : M α := return l[(← rnd l.length)]!
def fresh : M Expr := do
  let g ← get
  set { g with n := g.n + 1 }
  return .fvar ⟨.num `x g.n⟩
instance : Inhabited Expr := ⟨.bvar 0⟩
instance : Inhabited Level := ⟨.zero⟩

def nat := mkConst ``Nat
/-- A name with macro scopes, as a tactic makes. -/
def hyg : Name := .num (.str (.str (.str `n "_@") "M") "_hyg") 3
def lit (n : Nat) := mkRawNatLit n
def c1 (n : Name) (a : Expr) : Expr := mkApp (mkConst n) a

/-- A proof of `Acc R ()`: `Q` and `Q2` are theorems, `QD` a definition, `ax` never reduces. -/
def proof : M Expr := return mkConst (← choose [``Q, ``Q, ``Q, ``Q2, ``QD, ``ax])

/-- Metadata around `e`, where metadata is wanted. -/
def md (e : Expr) : M Expr := do
  match ← rnd 4 with
  | 0 => return .mdata {} e
  | 1 => return .mdata (KVMap.empty.insert `borrowed true) e
  | 2 => return .mdata (KVMap.empty.insert `k (← rnd 2)) e
  | _ => return .mdata {} (.mdata (KVMap.empty.insert `noindex true) e)

/-- A type of the declaration: its name, its universe levels, its parameters and how many indices
(all `Nat`) it takes; the level of its sort. -/
structure Own where
  name : Name
  levels : List Level
  params : List Expr
  nidx : Nat
  level : Level
  deriving Inhabited

/-- The variables in scope: natural numbers, types with their level, members of the type itself. -/
structure Ctx where
  nats : List Expr := []
  types : List (Expr × Level) := []
  own : List (Own × List Expr × Expr) := []

partial def natE (c : Ctx) (d : Nat) : M Expr := do
  if !c.nats.isEmpty && !(← oneIn 3) then return ← choose c.nats
  match ← rnd (if d == 0 then 2 else 7) with
  | 0 => return lit (← rnd 3)
  | 1 => return mkConst ``Nat.zero
  | 2 | 3 => return c1 ``Nat.succ (← natE c (d-1))
  | 4 => return mkApp2 (mkConst ``Nat.add) (← natE c (d-1)) (lit 1)
  | 5 => return mkApp (mkLambda `z .default nat (.bvar 0)) (← natE c (d-1))
  | _ => md (← natE c (d-1))

/-- The application of one of the declared types; now and then not to its parameters. -/
def ownApp (c : Ctx) (o : Own) : M (Expr × List Expr) := do
  let mut idx := []
  for _ in [0:o.nidx] do idx := (← natE c 1) :: idx
  let ps := o.params
  let bad ← rnd 60
  let ps ← match bad with
    | 0 => pure (ps.drop 1)
    | 1 => pure (ps.reverse)
    | 2 => if ps.isEmpty then pure [] else pure (ps.dropLast ++ [← md ps.getLast!])
    | _ => pure ps
  let ls := if bad == 3 && !o.levels.isEmpty then o.levels.reverse else if bad == 4 && !o.levels.isEmpty then Level.succ .zero :: o.levels.tail! else o.levels
  return (mkAppN (mkConst o.name ls) (ps ++ idx).toArray, idx)

def imax (a b : Level) : Level := match b with
  | .zero => .zero
  | .succ _ => .max a b
  | _ => .imax a b

/-- A type that means `t`, or that means `Nat` where it drops it. -/
def compute (c : Ctx) (t : Expr) (l : Level) : M (Expr × Level) := do
  let k (n : Name) := mkConst n [l]
  match ← rnd 22 with
  | 0 | 1 | 2 => return (mkApp2 (k ``thru) (← proof) t, l)
  | 3 => return (mkApp2 (k ``drop') (← proof) t, 1)
  | 4 => return (mkApp2 (k ``keep) t (← natE c 1), l)
  | 5 => return (mkApp2 (k ``keepA) t (← natE c 1), l)
  | 6 => return (mkApp (k (← choose [``drop, ``dropA])) t, 1)
  | 7 =>
    let o := mkApp2 (k ``keep) t (lit 0)
    let b ← choose [mkConst ``Bool.true, mkConst ``Bool.false]
    return (mkApp3 (k ``sel) b t (← choose [t, o]), l)
  | 8 => return (mkApp2 (k ``iter) (← natE c 1) t, l)
  | 9 => return (.proj ``Box 0 (mkApp (k ``Box.mk) t), l)
  | 10 => return (mkApp (k ``Box.ty) (mkApp (k ``Box.mk) t), l)
  | 11 => return (mkApp (mkLambda `z .default nat t) (← natE c 1), l)
  | 12 => return (.letE `z nat (← natE c 1) t false, l)
  | 13 => return (.letE `z (mkSort l) t (.bvar 0) false, l)
  | 14 => return (mkApp (mkLambda `z .default (mkSort l) (.bvar 0)) t, l)
  | 15 => return (mkApp (k ``cast') t, l)
  | 16 => return (mkApp (k ``viaQ) t, l)
  | 17 => return (mkApp (k ``viaStr) t, l)
  | 18 => return (mkApp2 (k ``viaS) (mkApp2 (mkConst ``S.mk) (lit 0) (lit 1)) t, l)
  | 19 => return (mkApp2 (mkConst ``id [.succ l]) (mkSort l) t, l)
  | _ => return (← md t, l)

/-- The type of a field and the level of its sort. -/
partial def fieldTy (own : List Own) (c : Ctx) (d : Nat) : M (Expr × Level) := do
  let go := fieldTy own c
  let r : Expr × Level ← match ← rnd (if d == 0 then 13 else 32) with
    | 0 | 1 => pure (nat, .succ .zero)
    | 2 => pure (mkConst ``Bool, .succ .zero)
    | 3 => match c.types with
      | [] => pure (mkConst ``S, .succ .zero)
      | ts => choose ts
    | 4 => pure (c1 ``PN (← natE c 1), .zero)
    | 5 => pure (mkApp3 (mkConst ``Eq [1]) nat (← natE c 1) (← natE c 1), .zero)
    | 6 => pure (c1 ``V (← natE c 1), .succ .zero)
    | 7 | 8 | 9 | 10 | 11 => let o ← choose own; pure ((← ownApp c o).1, o.level)
    | 12 => if ← oneIn 6 then pure (mkSort (← choose [Level.zero, .succ .zero, .param `u]), .succ (.succ .zero)) else pure (nat, .succ .zero)
    -- functions
    | 13 | 14 | 15 | 16 =>
      let (a, la) ← if ← oneIn 8 then go (d-1) else pure (← choose [(nat, Level.succ .zero), (mkConst ``Bool, .succ .zero), (c1 ``PN (← natE c 0), .zero)])
      let x ← fresh
      let c' := if a == nat then { c with nats := x :: c.nats } else c
      let (b, lb) ← fieldTy own c' (d-1)
      match ← rnd 8 with
      | 0 => pure (mkApp2 (mkConst ``arrow [la, lb]) a (← go (d-1)).1, imax la lb)
      | 1 => pure (mkApp3 (mkConst ``arrow' [la, lb]) (← proof) a (← go (d-1)).1, imax la lb)
      | _ => pure (mkForall (← choose [`a, `x, `n]) (← choose [.default, .implicit, .instImplicit]) a (b.abstract #[x]), imax la lb)
    -- containers
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
      let (a, l) ← go (d-1)
      let up := Level.max (.succ .zero) l
      let k (n : Name) := mkApp (mkConst n [l]) a
      match ← rnd 20 with
      | 0 | 1 | 2 | 3 => pure (k ``PL, up)
      | 4 | 5 => pure (mkApp (k ``Vc) (← natE c 1), up)
      | 6 | 7 => pure (k ``Nst, up)
      | 8 | 9 => pure (k (← choose [``MA, ``MB]), up)
      | 10 => pure (k ``Fnc, up)
      | 11 => pure (k ``Ngt, up)
      | 12 => pure (k ``Non, .zero)
      | 13 | 14 =>
        let (b, m) ← go (d-1)
        pure (mkApp2 (mkConst ``Two [l, m]) a b, .max (.max (.succ .zero) l) m)
      | 15 => pure (k ``Str, up)
      | 16 =>
        match c.own with
        | [] => pure (k ``Str, up)
        | xs => let (o, idx, x) ← choose xs
                let t := mkAppN (mkConst o.name o.levels) (o.params ++ idx).toArray
                pure (mkApp2 (mkConst ``Ixd [o.level]) t x, .max (.succ .zero) o.level)
      | 17 =>
        let o ← choose own
        let x ← fresh
        let (t, _) ← ownApp { c with nats := [x] } o
        pure (mkApp (mkConst ``Fam [o.level]) (mkLambda `n .default nat (t.abstract #[x])), .max (.succ .zero) o.level)
      | 18 => pure (mkApp2 (mkConst ``Prm [l]) (← natE c 1) a, up)
      | _ => pure (k ``LL, up)
    | _ => let (a, l) ← go (d-1); compute c a l
  if ← oneIn 12 then compute c r.1 r.2 else return r

/-- What a binder's type is written with: annotations the kernel takes off its locals. -/
def annotate (t : Expr) (l : Level) : M Expr := do
  match ← rnd 24 with
  | 0 => return mkApp2 (mkConst ``optParam [l]) t (mkConst `nothing)
  | 1 => return mkApp (mkConst ``outParam [l]) t
  | 2 => return mkApp (mkConst ``semiOutParam [l]) t
  | 3 => md t
  | _ => return t

def ctorType (own : List Own) (o : Own) (paramTys : List (Name × BinderInfo × Expr × Level)) (ctx : Ctx) : M Expr := do
  let nf ← choose [0, 0, 1, 1, 2, 2, 3, 4]
  let mut c := ctx
  let mut fields : List (Name × BinderInfo × Expr × Expr) := []
  for _ in [0:nf] do
    let x ← fresh
    -- fields used as numbers and as members of the type, more often than chance gives
    match ← rnd 5 with
    | 0 | 1 =>
      fields := fields ++ [(← choose [`n, `m, hyg], ← choose [.default, .implicit], nat, x)]
      c := { c with nats := x :: c.nats }
    | 2 =>
      let o ← choose own
      let (t, idx) ← ownApp c o
      fields := fields ++ [(← choose [`a, `t, `u], .default, t, x)]
      c := { c with own := (o, idx, x) :: c.own }
    | _ =>
      let (t, l) ← fieldTy own c (← choose [0, 1, 1, 2, 2, 3])
      let t ← annotate t l
      fields := fields ++ [(← choose [`a, `b, `motive, `t, `u], ← choose [.default, .default, .implicit, .instImplicit, .strictImplicit], t, x)]
  let mut idx := []
  for _ in [0:o.nidx] do idx := (← natE c 1) :: idx
  let target ← if ← oneIn 40 then choose own else pure o
  let mut r := mkAppN (mkConst target.name target.levels) (target.params ++ idx).toArray
  match ← rnd 60 with
  | 0 => r := (← fieldTy own c 1).1
  | 1 => r := (← compute c r target.level).1
  | 2 => r ← md r
  | _ => pure ()
  for (n, b, t, x) in fields.reverse do
    r := mkForall n b t (r.abstract #[x])
  for ((n, b, t, l), x) in (paramTys.zip o.params).reverse do
    -- a parameter's type as the type states it, or another that means the same, or not
    let t ← if ← oneIn 10 then pure (← compute {} t (.succ l)).1 else if ← oneIn 80 then pure nat else pure t
    let b ← if ← oneIn 4 then choose [.default, .implicit, .instImplicit] else pure b
    r := mkForall n b t (r.abstract #[x])
  return r

def block : M Declaration := do
  let us ← choose [[], [], [], [`u], [`u], [`u, `v], [`v, `u]]
  let has (n : Name) := us.contains n
  let (lu, lv) := (Level.param `u, Level.param `v)
  let one := Level.succ .zero
  let sorts := [one, one, one, .zero, .zero, .succ one] ++
    (if has `u then [lu, .succ lu, .succ lu, .max one lu, .imax one lu, .max lu one, .max lu lu, .imax lu .zero] else []) ++
    (if has `v then [Level.max lu lv, .max one (.max lu lv), .succ (.max lu lv), .succ (.imax lu lv), .imax lu lv] else [])
  let level ← choose sorts
  let ntypes ← choose [1, 1, 1, 2]
  let isUnsafe ← oneIn 8
  -- parameters: `(name, info, type, level of what the type's members are sorts of)`
  let np ← choose [0, 0, 1, 1, 2]
  let mut params : List Expr := []
  let mut paramTys : List (Name × BinderInfo × Expr × Level) := []
  let mut ctx : Ctx := {}
  for _ in [0:np] do
    let x ← fresh
    match ← rnd 6 with
    | 0 | 1 =>
      let l ← choose ([one, .zero] ++ (if has `u then [lu, .succ lu] else []))
      paramTys := paramTys ++ [(← choose [`α, `u, `T], ← choose [.default, .implicit], mkSort l, .succ l)]
      ctx := { ctx with types := (x, l) :: ctx.types }
    | 2 =>
      paramTys := paramTys ++ [(`β, .default, mkApp (mkConst ``typ [.zero]) (← proof), .succ one)]
      ctx := { ctx with types := (x, one) :: ctx.types }
    | 3 =>
      paramTys := paramTys ++ [(`f, .default, mkForall `n .default nat (mkSort one), .succ one)]
      ctx := { ctx with types := (mkApp x (lit 0), one) :: ctx.types }
    | _ =>
      paramTys := paramTys ++ [(`n, .default, nat, one)]
      ctx := { ctx with nats := x :: ctx.nats }
    params := params ++ [x]
  let names := [`T, `T'].take ntypes
  let mut own : List Own := []
  for n in names do
    let level ← if own.isEmpty || !(← oneIn 5) then pure level else
      choose [level, .max level level, .max .zero level, .imax one level, .succ level]
    own := own ++ [{ name := n, levels := us.map .param, params, nidx := ← choose [0, 0, 0, 1, 1, 2], level }]
  let mut types : List InductiveType := []
  for o in own do
    let mut ty := mkSort o.level
    match ← rnd 14 with
    | 0 => ty := (← compute {} ty (.succ o.level)).1
    | 1 => if let .succ l := o.level then ty := mkApp (mkConst ``typ [l]) (← proof)
    | 2 => ty := mkApp (mkConst ``srt [o.level]) (← proof)
    | 3 => ty ← md ty
    | _ => pure ()
    for i in [0:o.nidx] do
      let dom ← if ← oneIn 8 then pure (← compute {} nat 1).1 else pure nat
      ty := mkForall (← choose [`i, `j, `t]) (← choose [.default, .implicit]) dom ty
    if o.nidx == 1 && (← oneIn 6) && o.level == one then ty := c1 ``famN (← proof)
    for ((n, b, t, l), x) in (paramTys.zip params).reverse do
      let t ← if ← oneIn 12 then pure (← compute {} t (.succ l)).1 else if ← oneIn 80 then pure nat else pure t
      ty := mkForall n b t (ty.abstract #[x])
    if ← oneIn 14 then ty := (← compute {} ty (.succ (.succ .zero))).1
    let nc ← choose [0, 1, 1, 1, 2, 2, 3]
    let mut ctors : List Constructor := []
    for i in [0:nc] do
      let n ← if ← oneIn 60 then choose [`mk, `T.rec, `T.c0, `Nat.succ, .anonymous] else pure (o.name ++ (if i == 0 then `mk else .mkSimple s!"c{i}"))
      ctors := ctors ++ [{ name := n, type := ← ctorType own o paramTys ctx }]
    types := types ++ [{ name := o.name, type := ty, ctors }]
  let np ← if ← oneIn 60 then pure (np + 1) else if ← oneIn 60 then pure (np - 1) else pure np
  return .inductDecl us np types isUnsafe

/-- A hash of a term that tells apart binder names, binder infos and metadata. -/
partial def full (e : Expr) : UInt64 := match e with
  | .app f a => mixHash 3 (mixHash (full f) (full a))
  | .lam n t b i => mixHash 5 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .forallE n t b i => mixHash 7 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .letE n t v b d => mixHash 11 (mixHash (mixHash (hash n) (hash d)) (mixHash (full t) (mixHash (full v) (full b))))
  | .mdata m b => mixHash 13 (mixHash (hash (toString m)) (full b))
  | .proj n i b => mixHash 17 (mixHash (mixHash (hash n) (hash i)) (full b))
  | e => hash e

def constHash (c : ConstantInfo) : UInt64 :=
  let h := mixHash (hash c.name) (mixHash (hash c.levelParams) (full c.type))
  match c with
  | .inductInfo v => mixHash h (hash (toString (v.numParams, v.numIndices, v.all, v.ctors, v.numNested, v.isRec, v.isUnsafe, v.isReflexive)))
  | .ctorInfo v => mixHash h (hash (toString (v.induct, v.cidx, v.numParams, v.numFields, v.isUnsafe)))
  | .recInfo v => v.rules.foldl (fun h r => mixHash h (mixHash (hash (toString (r.ctor, r.nfields))) (full r.rhs)))
      (mixHash h (hash (toString (v.all, v.numParams, v.numIndices, v.numMotives, v.numMinors, v.k, v.isUnsafe))))
  | _ => h

partial def telescope (t : Expr) (k : List Expr → Expr → Expr) (n : Nat := 0) (xs : List Expr := []) : Expr :=
  match t with
  | .forallE nm d b bi =>
    let x := Expr.fvar ⟨.num `tel n⟩
    mkForall nm bi d ((telescope (b.instantiate1 x) k (n+1) (xs ++ [x])).abstract #[x])
  | t => k xs t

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

/-- `e` with its `k`-th piece, for a random `k` below `most`, made `x`. -/
def plug (x e : Expr) (most : Nat := 12) : M Expr := do
  let k ← rnd most
  let step (_ : Expr) : StateM Nat (Option Expr) := do
    let n ← get
    set (n + 1)
    return if n == k then some x else none
  return ((Lean.Expr.replaceM' step e).run 0).1

/-- The declaration with something Lean's kernel refuses, most of the time: a name taken or given twice, a
universe parameter given twice or missing, another number of parameters, no type at all, a piece that does
not fit, is unknown, or is a metavariable, a free variable or a variable of no binder. -/
def odd : Declaration → M Declaration
  | .inductDecl us np types uns => do
    let mut (us, np, types) := (us, np, types)
    let names := types.flatMap fun t => t.name :: t.ctors.map (·.name)
    let taken : M Name := do choose ([``Nat.add, ``Nat, `S, .anonymous, ``Nat.rec] ++ names ++ names.map (· ++ `rec))
    let piece : M Expr := do
      choose [.bvar 0, .bvar 1, .bvar 2, .bvar 3, .bvar 7, mkMVar ⟨`m⟩, mkFVar ⟨`nowhere⟩, mkSort (.mvar ⟨`l⟩), mkSort (.param `w), mkConst ``Nat [.zero], mkConst `nothing, mkConst ``Nat.zero,
        mkApp (mkConst ``Nat.zero) (mkConst ``Nat.zero), mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true), .proj ``Prod 5 (mkConst ``Nat.zero), mkConst (← choose names) [], mkConst (← choose names) (us.map .param)]
    for _ in [0 : (← rnd 3) + 1] do
      let at_ ← rnd types.length
      let edit (f : InductiveType → M InductiveType) : M (List InductiveType) := do
        let mut out := []
        for (t, j) in types.zipIdx do out := out ++ [← if j == at_ then f t else pure t]
        return out
      let ctor (f : Constructor → M Constructor) : M (List InductiveType) := edit fun t => do
        let k ← rnd (max t.ctors.length 1)
        let mut cs := []
        for (c, j) in t.ctors.zipIdx do cs := cs ++ [← if j == k then f c else pure c]
        return { t with ctors := cs }
      match ← rnd 14 with
      | 0 => types ← edit fun t => do return { t with name := ← taken }
      | 1 | 2 => types ← ctor fun c => do return { c with name := ← taken }
      | 3 => us ← choose [us ++ us, us.tail, [`u, `u]]
      | 4 => np ← rnd 4
      | 5 => if ← oneIn 6 then types := []
      | 6 | 7 => types ← edit fun t => do return { t with type := ← plug (← piece) t.type 6 }
      | _ => types ← ctor fun c => do return { c with type := ← plug (← piece) c.type }
    return .inductDecl us np types uns
  | d => return d

/-- The environment an exception carries. -/
def envOf : Kernel.Exception → Option Kernel.Environment
  | .unknownConstant e _ | .alreadyDeclared e _ | .declTypeMismatch e .. | .declHasMVars e .. | .declHasFVars e ..
  | .funExpected e .. | .typeExpected e .. | .letTypeMismatch e .. | .exprTypeMismatch e .. | .appTypeMismatch e ..
  | .invalidProj e .. | .thmTypeIsNotProp e .. => some e
  | _ => none

run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  let odd? := (← IO.getEnv "KERNEL_FUZZ_ODD").isSome
  for i in [first : first + count] do
    let make := if odd? then do odd (← block) else block
    let d := (make.run { s := (UInt64.ofNat (i * 2654435761 + 88172645463325252)) }).1
    let .inductDecl us np types uns := d | continue
    let t0 ← IO.monoMsNow
    match env.addDeclCore 200000000 10000 d none with
    | .error e =>
      let k := match e with
        | .deterministicTimeout | .deepRecursion => "limit"
        | _ => "reject"
      let held : String := match odd?, envOf e with
        | true, some x => s!" {(types.flatMap fun t => t.name :: (t.name ++ `rec) :: t.ctors.map (·.name)).map fun n => (x.find? n).map constHash}"
        | _, _ => ""
      IO.println s!"{i}: {k} {holds e}{held}"
    | .ok env' =>
      let mut h : UInt64 := 1
      let mut shown : Array String := #[]
      let mut uses := ""
      let nnested := match env'.find? types.head!.name with | some (.inductInfo v) => v.numNested | _ => 0
      let recs := types.map (·.name ++ `rec) ++ (List.range nnested).map fun j => (types.head!.name ++ `rec).appendIndexAfter (j+1)
      for n in types.flatMap (fun t => t.name :: t.ctors.map (·.name)) ++ recs do
        let some c := env'.find? n | h := mixHash h 99; continue
        h := mixHash h (constHash c)
        if show? then
          shown := shown.push s!"    {n} : {c.type}"
          if let .recInfo v := c then
            for r in v.rules do shown := shown.push s!"      {r.ctor} {r.nfields} := {r.rhs}"
      -- statements about the new types
      for t in types do
        let some (.inductInfo v) := env'.find? t.name | continue
        let T := mkConst t.name (us.map .param)
        let some lvl := (match v.type.getForallBody with | .sort l => some l | _ => none) | continue
        let eq (A a b : Expr) := mkApp3 (mkConst ``Eq [lvl]) A a b
        let refl (A a : Expr) := mkApp2 (mkConst ``Eq.refl [lvl]) A a
        let ask (k : List Expr → Expr → Expr → Expr × Expr) : CoreM String := do
          let mk (proof : Bool) := telescope v.type fun xs _ =>
            let A := mkAppN T xs.toArray
            let (x, y) := (Expr.fvar ⟨`xx⟩, Expr.fvar ⟨`yy⟩)
            let (l, r) := k xs x y
            mkForall `x .default A ((mkForall `y .default A ((if proof then refl A l else eq A l r).abstract #[y])).abstract #[x])
          let rec lam : Expr → Expr
            | .forallE n d b bi => .lam n d (lam b) bi
            | e => e
          let thm : TheoremVal := { name := `thm, levelParams := us, type := mk false, value := lam (mk true) }
          match env'.addDeclCore 200000000 10000 (.thmDecl thm) none with
          | .ok _ => return "a"
          | .error _ => return "r"
        uses := uses ++ (← ask fun _ x y => (x, y))
        if let [c] := v.ctors then
          let some (.ctorInfo cv) := env'.find? c | continue
          uses := uses ++ (← ask fun xs x _ =>
            (x, mkAppN (mkAppN (mkConst c (us.map .param)) (xs.take np).toArray) ((List.range cv.numFields).map fun j => .proj t.name j x).toArray))
      IO.println s!"{i}: accept {h} {uses}"
      if show? then for s in shown do IO.println s
    let t1 ← IO.monoMsNow
    if t1 - t0 > 2000 then IO.eprintln s!"{i} took {t1 - t0} ms"
    if show? then
      IO.println s!"  universes {us}, {np} parameters, unsafe {uns}"
      for t in types do
        IO.println s!"  {t.name} : {t.type}"
        for c in t.ctors do IO.println s!"    | {c.name} : {c.type}"
