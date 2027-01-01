import KernelDecide.StepsK
import KernelDecide.Whole
import Lean
/-!
# Whether the rules allow more than Lean's kernel does

Environments at random, right ones and forged ones as a wrong import may have them, and closed terms over them. Of each term some way of the model's steps is taken, anywhere in the term, and
Lean's own kernel is asked about each step: whether it takes the two terms for one. A step that it denies is red, and so is a way that ends in `true` where Lean's ends in `false`. One that ends
in `true` or `false` where Lean's `whnf` ends in neither is counted by itself.

Over right environments the laws of `Theory` are asked, too, with "Lean's kernel accepts it" for "it has a type" and `isDefEq` for the equality (`laws`).

`cargo xtask oracle decide-runs` runs it, many processes at once: a kernel can go round in circles over a wrong import, or take all memory.
-/
open Lean Rules Std
namespace RulesAtRandom

/-- What the kernel does with a constant that it has checked. Here nobody has. -/
@[extern "lean_environment_add"] opaque addRaw (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment

/-! ## Lean's terms and the model's -/

structure Tab where
  names : Array Name := #[]
  nameOf : HashMap Name Nat := {}
  lists : Array (List Level) := #[[]]
  listOf : HashMap (List Level) Nat := HashMap.ofList [([], 0)]
  levels : Array Level := #[]
  levelOf : HashMap Level Nat := {}
  datas : Array MData := #[]
  strs : Array String := #[]
  strOf : HashMap String Nat := {}
  /-- What's known of the constants that have been met. -/
  values : HashMap (Nat × Nat) Tm := {}
  types : HashMap (Nat × Nat) Tm := {}
  /-- By a constant alone: its type as it stands. -/
  says : HashMap Nat Tm := {}
  sides : HashMap (Nat × Nat × Nat) Tm := {}
  ctors : HashMap Nat (Nat × Nat × Nat) := {}
  recs : HashMap Nat Recursor := {}
  firsts : HashMap Nat Nat := {}
  ctorsOf : HashMap Nat (List Nat) := {}
  texts : HashMap Nat Tm := {}
  quots : HashSet Nat := {}
  /-- Recursors whose declared type has no inductive type where their last argument stands. -/
  odd : HashSet Nat := {}
  met : HashSet (Nat × Nat) := {}
  deriving Inhabited

abbrev M := StateM Tab

def name (n : Name) : M Nat := do
  let s ← get
  match s.nameOf[n]? with
  | some k => return k
  | none => let k := s.names.size; set { s with names := s.names.push n, nameOf := s.nameOf.insert n k }; return k
def list (l : List Level) : M Nat := do
  let s ← get
  match s.listOf[l]? with
  | some k => return k
  | none => let k := s.lists.size; set { s with lists := s.lists.push l, listOf := s.listOf.insert l k }; return k
def level (l : Level) : M Nat := do
  let s ← get
  match s.levelOf[l]? with
  | some k => return k
  | none => let k := s.levels.size; set { s with levels := s.levels.push l, levelOf := s.levelOf.insert l k }; return k
def text (l : String) : M Nat := do
  let s ← get
  match s.strOf[l]? with
  | some k => return k
  | none => let k := s.strs.size; set { s with strs := s.strs.push l, strOf := s.strOf.insert l k }; return k

def toTm : Expr → M Tm
  | .bvar i => return .bvar i
  | .sort l => return .sort (← level l)
  | .const n ls => return .const (← name n) (← list ls)
  | .lit (.natVal n) => return .num n
  | .lit (.strVal s) => return .str (← text s)
  | .app f a => return .app (← toTm f) (← toTm a)
  | .lam _ t b _ => return .lam (← toTm t) (← toTm b)
  | .forallE _ t b _ => return .pi (← toTm t) (← toTm b)
  | .letE _ t v b _ => return .letE (← toTm t) (← toTm v) (← toTm b)
  | .proj s i x => return .proj (← name s) i (← toTm x)
  | .mdata d x => do
    let k := (← get).datas.size
    modify fun s => { s with datas := s.datas.push d }
    return .data k (← toTm x)
  | .fvar _ | .mvar _ => return .sort 0

def Tab.ex (s : Tab) : Tm → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (s.levels[l]?.getD .zero)
  | .const c ls => .const (s.names[c]?.getD .anonymous) (s.lists[ls]?.getD [])
  | .num n => .lit (.natVal n)
  | .str k => .lit (.strVal (s.strs[k]?.getD ""))
  | .app f a => .app (s.ex f) (s.ex a)
  | .lam t b => .lam `x (s.ex t) (s.ex b) .default
  | .pi t b => .forallE `x (s.ex t) (s.ex b) .default
  | .letE t v b => .letE `x (s.ex t) (s.ex v) (s.ex b) false
  | .proj c i x => .proj (s.names[c]?.getD .anonymous) i (s.ex x)
  | .data d x => .mdata (s.datas[d]?.getD {}) (s.ex x)

/-- The constants and texts of a term. -/
def parts : Tm → List (Nat × Nat) → List (Nat × Nat)
  | .const c ls, r => (c, ls) :: r
  | .app a b, r | .lam a b, r | .pi a b, r => parts a (parts b r)
  | .letE a b c, r => parts a (parts b (parts c r))
  | .proj _ _ x, r | .data _ x, r => parts x r
  | _, r => r

/-- What a text is for the kernel (`string_lit_to_constructor`). -/
def ofText (s : String) : Expr :=
  let char := mkConst ``Char
  let cs := s.toList.foldr (fun c r => mkApp3 (mkConst ``List.cons [0]) char (.app (mkConst ``Char.ofNat) (.lit (.natVal c.toNat))) r) (.app (mkConst ``List.nil [0]) char)
  .app (mkConst ``String.ofList) cs

/-- The type of a recursor's major premise (`get_major_induct`). -/
def inductOf : Nat → Expr → Name
  | 0, .forallE _ t _ _ => t.getAppFn.constName?.getD .anonymous
  | n + 1, .forallE _ _ b _ => inductOf n b
  | _, _ => .anonymous

/-- `Quot.lift`'s rule by its declared type: `fun α r β f h a => f a`. -/
def quotSide : Nat → Expr → Expr
  | n + 1, .forallE x t b i => .lam x t (quotSide n b) i
  | _, _ => .lam `a (.bvar 4) (.app (.bvar 2) (.bvar 0)) .default

/-- All that a term leads to is looked up, in the kernel's own table: before Lean 4.35 `Environment.find?` finds nothing that was put in by hand (`addRaw`). -/
partial def meet (env : Environment) : List (Nat × Nat) → M Unit
  | [] => return
  | (c, l) :: r => do
    if (← get).met.contains (c, l) then meet env r else
    modify fun s => { s with met := s.met.insert (c, l) }
    let s ← get
    let ls := s.lists[l]?.getD []
    match env.toKernelEnv.find? (s.names[c]?.getD .anonymous) with
    | none => meet env r
    | some i =>
      let mut more := r
      let own ← toTm i.type
      modify fun s => { s with says := s.says.insert c own }
      match i with
      | .ctorInfo k => let t ← name k.induct; modify fun s => { s with ctors := s.ctors.insert c (t, k.numParams, k.numFields) }
      | .inductInfo t => if let d :: _ := t.ctors then
          let d ← name d
          let all ← t.ctors.mapM name
          modify fun s => { s with firsts := s.firsts.insert c d, ctorsOf := s.ctorsOf.insert c all }
          more := all.map (·, l) ++ more
      | .quotInfo q =>
        let quot ← name ``Quot
        let mk ← name ``Quot.mk
        match q.kind with
        | .ctor => modify fun s => { s with ctors := s.ctors.insert c (quot, 2, 1) }
        | .lift => modify fun s => { s with recs := s.recs.insert c { params := 2, motives := 1, minors := 2, indices := 0, k := false, of := quot, rules := [(mk, 1)] } }
        | _ => modify fun s => { s with quots := s.quots.insert c }
      | .recInfo v =>
        let rules ← v.rules.mapM fun ru => return (← name ru.ctor, ru.nfields)
        let ofName := inductOf v.getMajorIdx v.type
        let of ← name ofName
        if (env.toKernelEnv.find? ofName).isNone then modify fun s => { s with odd := s.odd.insert c }
        modify fun s => { s with recs := s.recs.insert c { params := v.numParams, motives := v.numMotives, minors := v.numMinors, indices := v.numIndices, k := v.k, of, rules } }
      | _ => pure ()
      if ls.length = i.levelParams.length then
        let at_ (e : Expr) : M Tm := toTm (e.instantiateLevelParams i.levelParams ls)
        let ty ← at_ i.type
        modify fun s => { s with types := s.types.insert (c, l) ty }
        more := parts ty more
        match i with
        | .defnInfo d =>
          let v ← at_ d.value
          modify fun s => { s with values := s.values.insert (c, l) v }
          more := parts v more
        | .quotInfo q => if q.kind matches .lift then
          let t ← at_ (quotSide 5 i.type)
          modify fun s => { s with sides := s.sides.insert (c, 0, l) t }
        | .recInfo v =>
          for (ru, j) in v.rules.zipIdx do
            let t ← at_ ru.rhs
            modify fun s => { s with sides := s.sides.insert (c, j, l) t }
            more := parts t more
        | _ => pure ()
      meet env more

def opNames : List (Name × String) := [(``Nat.add, "Add"), (``Nat.sub, "Sub"), (``Nat.mul, "Mul"), (``Nat.div, "Div"), (``Nat.mod, "Mod"), (``Nat.gcd, "Gcd"), (``Nat.beq, "Beq"),
  (``Nat.ble, "Ble"), (``Nat.land, "Land"), (``Nat.lor, "Lor"), (``Nat.xor, "Xor"), (``Nat.shiftLeft, "Shl"), (``Nat.shiftRight, "Shr"), (``Nat.pow, "Pow")]

/-- `grounded`: whether every constant has been checked. -/
def Tab.world (s : Tab) (grounded : Bool) : World String where
  value c l := s.values[(c, l)]?
  ctor c := s.ctors[c]?
  recursor c := s.recs[c]?
  side c j l := s.sides[(c, j, l)]?
  op c := (s.names[c]?).bind fun n => (opNames.find? (·.1 == n)).map (·.2)
  gives := givesOf
  add := "Add"
  add_gives := by intro m n r h; simp only [givesOf, Option.some.injEq] at h; exact h.symm
  zero := s.nameOf[``Nat.zero]?
  succ := s.nameOf[``Nat.succ]?
  noLevels := 0
  bool b := (s.nameOf[if b then ``Bool.true else ``Bool.false]?).getD 0
  text k := s.texts[k]?
  quot c := s.quots.contains c
  quotient := (s.nameOf[``Quot]?).getD s.names.size
  type c l := s.types[(c, l)]?
  firstCtor c := s.firsts[c]?
  isZero l := match s.levels[l]? with
    | some l => l.normalize == .zero
    | none => false
  says c := s.says[c]?
  grounded := grounded

/-! ## By chance -/

abbrev R := StateM StdGen
def upTo (n : Nat) : R Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def oneOf {α : Type} [Inhabited α] (l : List α) : R α := return (l[← upTo l.length]?).getD default
def chance (n : Nat) : R Bool := return (← upTo 100) < n

/-- The types that the terms are made of. -/
inductive S where
  | bool | t | n | p2 | nat | list | one | iaa | iab | r | quot | quotR | fn (a b : S)
  deriving BEq, Inhabited, Repr

def c (n : Name) (ls : List Level := []) : Expr := .const n ls
def S.ex : S → Expr
  | .bool => c ``Bool | .t => c `V.T | .n => c `V.N | .p2 => c `V.P2 | .nat => c ``Nat | .list => .app (c `V.L [0]) (c ``Bool) | .one => c `V.One
  | .quot => mkApp2 (c ``Quot [1]) (c `V.T) (c `V.never) | .quotR => mkApp2 (c ``Quot [0]) (c `V.R) (c `V.neverR)
  | .r => c `V.R | .iaa => mkApp2 (c `V.I) (c `V.T.a) (c `V.T.a) | .iab => mkApp2 (c `V.I) (c `V.T.a) (c `V.T.b)
  | .fn a b => .forallE `x a.ex b.ex .default

def heads : S → List (Expr × List S)
  | .bool => [(c ``true, []), (c ``false, []), (c `V.not, [.bool]), (c `V.isA, [.t]), (c `V.isB, [.t]), (c `V.isZ, [.n]), (c `V.f, [.bool]), (c `V.even, [.nat]), (c ``Nat.beq, [.nat, .nat]),
      (c ``Nat.ble, [.nat, .nat]), (c `V.castT, [.iab, .bool]), (c `V.self, [.iaa, .bool])]
  | .t => [(c `V.T.a, []), (c `V.T.b, []), (c `V.T.c, []), (c `V.ab, []), (c `V.ba, []), (c `V.o, []), (c `V.ax, [])]
  | .n => [(c `V.N.z, []), (c `V.N.s, [.n]), (c `V.two, []), (c `V.add, [.n, .n]), (c `V.len, [.list])]
  | .p2 => [(c `V.P2.mk, [.t, .bool]), (c `V.P2.mk, [.t, .bool]), (c `V.swap, [.p2]), (c `V.pair, [.t])]
  | .nat => [(c ``Nat.zero, []), (c ``Nat.succ, [.nat]), (c ``Nat.add, [.nat, .nat]), (c ``Nat.mul, [.nat, .nat]), (c ``Nat.sub, [.nat, .nat]), (c ``Nat.div, [.nat, .nat]),
      (c ``Nat.mod, [.nat, .nat]), (.lit (.natVal 0), []), (.lit (.natVal 1), []), (.lit (.natVal 2), []), (.lit (.natVal 5), [])]
  | .list => [(.app (c `V.L.nil [0]) (c ``Bool), []), (.app (c `V.L.cons [0]) (c ``Bool), [.bool, .list]), (c `V.app, [.list, .list])]
  | .one => [(c `V.One.mk, [.t])]
  | .iaa => [(c `V.paa, []), (.app (c `V.I.mk) (c `V.T.a), [])]
  | .iab => [(c `V.pab, [])]
  | .r => [(c `V.r, []), (c `V.r1, []), (c `V.r2, []), (c `V.rt, []), (c `V.rt1, []), (c `V.R.mk, []), (c `V.rOf, [.t])]
  | .quot => [(mkApp2 (c ``Quot.mk [1]) (c `V.T) (c `V.never), [.t]), (mkApp2 (c ``Quot.mk [1]) (c `V.T) (c `V.never), [.t]), (c `V.quotOf, [.t]), (c `V.quotA, []), (c `V.anyQuot, []),
      (c `V.quotMap, [.fn .bool .t, .quot])]
  | .quotR => [(mkApp2 (c ``Quot.mk [0]) (c `V.R) (c `V.neverR), [.r]), (.app (mkApp2 (c ``Quot.mk [0]) (c `V.R) (c `V.neverR)) (c `V.rt), []), (c `V.anyQuotR, [])]
  | .fn .bool .bool => [(c `V.not, []), (c `V.f, [])]
  | .fn .bool .t => [(c `V.const, [.t])]
  | .fn _ _ => []

def small : List S := [.bool, .bool, .t, .n, .p2, .nat, .list, .one, .iaa, .quot, .quotR, .fn .bool .bool, .fn .t .bool, .fn .bool .t]

/-- Proofs whose types a recursor of `K`'s kind may be asked for. -/
def proofs : List (Expr × List S) := [(c `V.paa, []), (c `V.pbb, []), (c `V.pab, []), (c `V.jt, []), (c `V.jf, []), (c `V.k, []), (c `V.three, []), (c `V.four, []), (c `V.qrr, []), (c `V.qrs, []),
  (c `V.qst, []), (c `V.qmt, []), (c `V.qtm, []), (c `V.qoo, []), (c `V.pall, [.t]), (c `V.nall, [.nat]), (c `V.pd, []), (c `V.pba, []), (c `V.pbb1, []), (c `V.jof, [.bool]), (c `V.joft, [.t]), (c `V.jofq, [.quot]), (c `V.qqrr, []), (c `V.qqrs, []), (c `V.qqra, []), (c `V.QQ.mk, [.quotR]),
  (c `V.jisA, []), (c `V.jisB, []), (c `V.pas, [.t]), (c `V.three', []), (c `V.I.mk, [.t]), (c `V.J.mk, []), (c `V.K.mk, []), (c `V.Num.mk, []), (c `V.Q.mk, [.r]), (c `V.r, []), (c `V.r1, []), (c `V.rt, []),
  (c `V.fq0, []), (c `V.fq1, []), (c `V.fq2, []), (c `V.fi0, []), (c `V.fi1, []), (c `V.fj0, []), (c `V.fj1, [])]

/-- A term of a type, mostly: now and then one of another. -/
partial def gen (fuel : Nat) (vs : List S) (want : S) : R Expr := do
  let s ← if ← chance 4 then oneOf small else pure want
  let vars := (vs.zipIdx.filter (·.1 == s)).map (·.2)
  if !vars.isEmpty && (← chance 40) then return .bvar (← oneOf vars)
  let few := (heads s).filter (·.2.isEmpty)
  if fuel == 0 then
    if !few.isEmpty then return (← oneOf few).1
    match s with
    | .fn a b => return .lam `x a.ex (← gen 0 (a :: vs) b) .default
    | .r => return c `V.r
    | .one => return .app (c `V.One.mk) (c `V.T.a)
    | _ => return mkApp2 (c `V.P2.mk) (c `V.T.a) (c ``true)
  let go := gen (fuel - 1) vs
  let under (as : List S) (b : S) : R Expr := do
    let r ← gen (fuel - 1) (as.reverse ++ vs) b
    return as.foldr (fun a r => .lam `x a.ex r .default) r
  let motive (a : S) : Expr := .lam `x a.ex s.ex .default
  let u : List Level := [1]
  let which ← upTo (if s == .bool then 31 else 23)
  match if s == .bool || which < 20 then which else which + 8 with
  | 28 | 29 | 30 =>
    -- what a quotient was made of, given to a function; now and then a quotient with an argument more, or a field of it
    let ofProofs := which % 3 == 0
    let (of, ty, u, made, r, h) : S × Expr × Level × S × Name × Name := if ofProofs then (.quotR, c `V.R, 0, .r, `V.neverR, `V.sameR) else (.quot, c `V.T, 1, .t, `V.never, `V.same)
    let v : Level := match s with | .r | .iaa | .iab | .quotR => 0 | _ => 1
    let q ← go of
    let q ← if ← chance 6 then pure (.app q (← go made)) else pure q
    if ← chance 6 then return .proj ``Quot 0 q
    let f ← under [made] s
    return mkAppN (c ``Quot.lift [u, v]) #[ty, c r, s.ex, f, mkApp2 (c h [v]) s.ex f, q]
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 =>
    -- a recursor of `K`'s kind on a proof, whose indices the proof has or hasn't
    let (h, as) ← oneOf proofs
    let p := mkAppN h (← as.mapM go).toArray
    let p ← if ← chance 10 then pure (.mdata {} p) else pure p
    let sort (n : Name) : R (List S × Name) := pure (match n with
      | `V.fq0 | `V.fq1 | `V.fq2 => ([.r, .r], `V.onQ) | `V.fj0 | `V.fj1 => ([.bool], `V.onJ)
      | `V.jt | `V.jf | `V.jof | `V.joft | `V.jofq | `V.jisA | `V.jisB | `V.J.mk => ([.bool], `V.onJ) | `V.k | `V.K.mk => ([], `V.onK)
      | `V.three | `V.four | `V.nall | `V.three' | `V.Num.mk => ([.nat], `V.onNum) | `V.qrr | `V.qrs | `V.qst | `V.qmt | `V.qtm | `V.qoo | `V.Q.mk => ([.r, .r], `V.onQ)
      | `V.qqrr | `V.qqrs | `V.qqra | `V.QQ.mk => ([.quotR, .quotR], `V.onQQ) | `V.r | `V.r1 | `V.rt => ([], `V.onR) | _ => ([.t, .t], `V.onI))
    let other ← if ← chance 12 then oneOf [`V.jt, `V.paa, `V.k, `V.three, `V.qrr, `V.r, `V.qqrr] else pure h.constName!
    let (its, on) ← sort other
    return mkAppN (c on) ((← its.mapM go) ++ [p, ← go s]).toArray
  | 0 | 1 | 2 => let a ← oneOf small; return .app (← under [a] s) (← go a)
  | 3 =>
    let a ← oneOf small
    let b ← gen (fuel - 1) (a :: vs) s
    return .letE `x a.ex (← go a) b false
  | 4 => return .mdata {} (← go s)
  | 5 | 6 => return mkAppN (c `V.T.rec u) #[motive .t, ← go s, ← go s, ← go s, ← go .t]
  | 7 => return mkAppN (c ``Bool.rec u) #[motive .bool, ← go s, ← go s, ← go .bool]
  | 8 => return mkAppN (c `V.N.rec u) #[motive .n, ← go s, ← under [.n, s] s, ← go .n]
  | 9 => return mkAppN (c (if ← chance 30 then ``Nat.rec else `V.natRec) u) #[motive .nat, ← go s, ← under [.nat, s] s, ← go .nat]
  | 10 | 11 => return mkAppN (c `V.P2.rec u) #[motive .p2, ← under [.t, .bool] s, ← go .p2]
  | 12 => return mkAppN (c `V.One.rec u) #[motive .one, ← under [.t] s, ← go .one]
  | 13 => return mkAppN (c `V.L.rec [1, 0]) #[c ``Bool, motive .list, ← go s, ← under [.bool, .list, s] s, ← go .list]
  | 14 => match s with
    | .t => return .proj `V.P2 0 (← go .p2)
    | .bool => return .proj `V.P2 1 (← go .p2)
    | _ => let a ← oneOf small; return .app (← go (.fn a s)) (← go a)
  | 15 => let a ← oneOf small; return .app (← go (.fn a s)) (← go a)
  | _ => match s with
    | .fn a b => under [a] b
    | _ =>
      let (h, as) ← oneOf (heads s)
      let as ← as.mapM go
      -- (now and then a name of `Nat`'s with levels, which it hasn't)
      let h ← match h with
        | .const n [] => if n.getPrefix == ``Nat && (← chance 6) then pure (.const n [.zero]) else pure h
        | _ => pure h
      return mkAppN h as.toArray

/-! ## Forged -/

def lam (t b : Expr) : Expr := .lam `x t b .default
def arrow (a b : Expr) : Expr := .forallE `x a b .default

/-- Anything, now and then with a loose variable. -/
def anything : R Expr := do
  let s ← oneOf small
  if ← chance 25 then return .bvar (← upTo 2) else gen 2 (if ← chance 15 then [s] else []) (← oneOf small)

/-- A proof by its declaration that comes to anything: by `Quot.lift`, by a recursor, by a `fun`; or `true` itself. -/
def oddProof : R Expr := do
  let v ← anything
  let r : Expr := .lam `x (c `V.T) (.lam `y (c `V.T) (c `V.R) .default) .default
  match ← upTo 7 with
  | 0 => return mkAppN (c ``Quot.lift [1, 0]) #[c `V.T, r, c `V.R, .lam `x (c `V.T) v .default, c `V.r, mkApp3 (c ``Quot.mk [1]) (c `V.T) r (c `V.T.a)]
  | 1 | 2 => return mkAppN (c `V.T.rec [0]) #[.lam `x (c `V.T) (c `V.R) .default, v, v, v, c `V.T.a]
  | 3 => return .app (.lam `x (c `V.T) v .default) (c `V.T.a)
  | 4 => return c ``true
  | 5 => return c `V.k
  | _ => gen 1 [] .r

/-- The type of one of the proofs that a wrong import says anew. -/
def oddType (n : Name) : R (Option Expr) := match n with
  | `V.fq0 => return some (mkApp2 (c `V.Q) (← oddProof) (← oddProof))
  | `V.fq1 => return some (mkApp2 (c `V.Q) (← oddProof) (← gen 1 [] .r))
  | `V.fq2 => return some (mkApp2 (c `V.Q) (← gen 1 [] .r) (← oddProof))
  | `V.fi0 | `V.fi1 => return some (mkApp2 (c `V.I) (← anything) (← anything))
  | `V.fj0 | `V.fj1 => return some (.app (c `V.J) (← if ← chance 50 then oddProof else anything))
  | _ => return none

/-- A constant as a wrong import may have it. -/
def forge (all : Array ConstantInfo) (i : ConstantInfo) : R ConstantInfo := do
  let v := i.toConstantVal
  let other : R Name := return (← oneOf all.toList).name
  let near (n : Nat) : R Nat := do let k ← upTo 4; return if k = 0 then n - 1 else if k = 1 then n + 1 else if k = 2 then 0 else n + 2
  match i with
  | .recInfo r => match ← upTo 13 with
    | 12 => let v ← anything; return .recInfo { r with rules := r.rules ++ r.rules.map fun x => { x with rhs := v } }
    | 11 => let v ← anything; return .recInfo { r with rules := r.rules.map fun x => { x with rhs := v } }
    | 9 => let n ← oneOf [`V.I.mk, `V.J.mk, `V.K.mk, `V.Q.mk, `V.R.mk, `V.Num.mk]; return .recInfo { r with rules := r.rules.map fun x => { x with ctor := n } }
    | 10 =>
      let says ← oneOf [c `V.R, c `V.R, c `V.R1, c ``Bool]
      let rec at_ : Nat → Expr → Expr
        | n + 1, .forallE x t b i => .forallE x t (at_ n b) i
        | _, _ => says
      return .recInfo { r with type := at_ (r.getMajorIdx + 1) r.type }
    | 0 => return .recInfo { r with rules := r.rules.reverse }
    | 1 => let n ← other; let k ← upTo r.rules.length; return .recInfo { r with rules := r.rules.modify k fun x => { x with ctor := n } }
    | 2 => let k ← upTo r.rules.length; let f ← near ((r.rules[k]?).map (·.nfields)|>.getD 0); return .recInfo { r with rules := r.rules.modify k fun x => { x with nfields := f } }
    | 3 => let k ← upTo r.rules.length; let j ← upTo r.rules.length; return .recInfo { r with rules := r.rules.modify k fun x => { x with rhs := (r.rules[j]?).map (·.rhs) |>.getD x.rhs } }
    | 4 => let k ← upTo r.rules.length; let e ← anything; return .recInfo { r with rules := r.rules.modify k fun x => { x with rhs := e } }
    | 5 => -- (a second rule for one constructor)
      let k ← upTo r.rules.length; let j ← upTo r.rules.length
      return .recInfo { r with rules := r.rules.modify k fun x => { x with ctor := (r.rules[j]?).map (·.ctor) |>.getD x.ctor } }
    | 6 => return .recInfo { r with numMinors := ← near r.numMinors }
    | 7 => return .recInfo { r with numIndices := ← near r.numIndices }
    | _ => return .recInfo { r with k := !r.k }
  | .ctorInfo k => match ← upTo 6 with
    | 0 => return .ctorInfo { k with numParams := ← near k.numParams }
    | 1 => return .ctorInfo { k with numFields := ← near k.numFields }
    | 2 => return .ctorInfo { k with induct := ← oneOf [`V.T, `V.P2, `V.N, `V.One] }
    | 3 => return .axiomInfo { toConstantVal := v, isUnsafe := false }
    | _ => return .defnInfo { toConstantVal := v, value := ← anything, hints := .abbrev, safety := .safe }
  | .defnInfo d => match ← upTo 6 with
    | 0 => return .axiomInfo { toConstantVal := v, isUnsafe := false }
    | 1 => return .ctorInfo { toConstantVal := v, induct := ← oneOf [`V.T, `V.P2, `V.N], cidx := 0, numParams := 0, numFields := ← upTo 3, isUnsafe := false }
    | 3 => return .defnInfo { d with value := ← oneOf [c ``Bool, c `V.T, c `V.R, c `V.K] }
    | 2 => return .defnInfo { d with type := ← oneOf [c `V.T, c ``Bool, c `V.K, .sort 0, .sort 1, c `V.R, c `V.R1] }
    | _ => return .defnInfo { d with value := ← anything }
  | .inductInfo t => match ← upTo 6 with
    | 3 => -- (too few binders)
      let rec less : Nat → Expr → Expr
        | n + 1, .forallE _ _ b _ => less n b
        | _, e => e
      return .inductInfo { t with type := less 1 t.type }
    | 4 => return .inductInfo { t with type := ← oneOf [c `V.T, c ``Bool, c `V.R, c `V.k] }
    | 5 => -- (an end that's no sort)
      let e ← oneOf [c `V.T, c ``Bool, c `V.R, c `V.k, .app (c `V.f) (c ``true)]
      let rec to : Expr → Expr
        | .forallE x a b i => .forallE x a (to b) i
        | _ => e
      return .inductInfo { t with type := to t.type }
    | 0 => return .inductInfo { t with ctors := t.ctors.reverse }
    | 1 => return .inductInfo { t with ctors := (← other) :: t.ctors }
    | _ => return .inductInfo { t with isRec := !t.isRec }
  | .axiomInfo a =>
    if ← chance 30 then return i
    if ← chance 50 then
      let ty ← oneOf [mkApp2 (c `V.Q) (← oddProof) (← gen 1 [] .r), c `V.R, c `V.R1, c `V.T, c ``Bool, c `V.K, .sort 0, mkApp2 (c `V.I) (← anything) (← anything), .app (c `V.J) (← anything), .app (c `V.Num) (← anything), mkApp2 (c `V.Q) (← gen 1 [] .r) (← gen 1 [] .r)]
      return .axiomInfo { a with type := ty }
    return .defnInfo { toConstantVal := a.toConstantVal, value := ← anything, hints := .abbrev, safety := .safe }
  | _ => return i

/-- Whether a constant comes back to itself. -/
partial def circular (all : HashMap Name ConstantInfo) (at_ : List Name) (n : Name) : Bool :=
  if at_.contains n then true else match all[n]? with
    | some (.defnInfo d) => d.value.getUsedConstants.any (circular all (n :: at_))
    | _ => false

/-! ## The steps of a term -/

/-- One step somewhere in a term: its rule, the whole after it, and the smallest part around it that's closed before and after. -/
structure Way where
  rule : String
  after : Tm
  ask : Option (Tm × Tm)

def Way.up (t : Tm) (f : Tm → Tm) (w : Way) : Way :=
  let t' := f w.after
  { w with after := t', ask := w.ask.orElse fun _ => if t.isBelow 0 && t'.isBelow 0 then some (t, t') else none }

/-- `kv`: what `K` gives by values for a recursor and its proof. -/
def ways (w : Option Cond) (E : World String) (all : Nat → List Nat) (anySteps : Tm → List Tm) (kv : Tm → Tm → List (String × Tm)) (t : Tm) : List Way :=
  let k := match t with
    | .app g p => if t.isBelow 0 then kSteps w E all anySteps g p ++ kv g p else []
    | _ => []
  let here := (steps w E t ++ k).filterMap fun (r, u) =>
    let (a, b) := (t.isBelow 0, u.isBelow 0)
    if (a || w == some .closed) && (b || w == some .closedAfter || !a) then some { rule := r, after := u, ask := if a && b then some (t, u) else none } else none
  here ++ match t with
    | .app f a => (ways w E all anySteps kv f).map (·.up t (.app · a)) ++ (ways w E all anySteps kv a).map (·.up t (.app f ·))
    | .lam ty b => (ways w E all anySteps kv b).map (·.up t (.lam ty ·))
    | .pi ty b => (ways w E all anySteps kv b).map (·.up t (.pi ty ·))
    | .letE ty v b => (ways w E all anySteps kv v).map (·.up t (.letE ty · b)) ++ (ways w E all anySteps kv b).map (·.up t (.letE ty v ·))
    | .proj s i x => (ways w E all anySteps kv x).map (·.up t (.proj s i ·))
    | .data m x => (ways w E all anySteps kv x).map (·.up t (.data m ·))
    | _ => []

/-- What a closed term comes to by one step anywhere in it that isn't of `K`'s kind. -/
def anywhere (E : World String) (t : Tm) : List Tm := ((ways none E (fun _ => []) (fun _ => []) (fun _ _ => []) t).filter (·.rule != "K")).map (·.after) |>.filter (·.isBelow 0)

def size : Tm → Nat
  | .app a b | .lam a b | .pi a b => size a + size b + 1
  | .letE a b c => size a + size b + size c + 1
  | .proj _ _ x | .data _ x => size x + 1
  | _ => 1

/-- Whether a recursor is applied in `t` whose declared type has no inductive type where its last argument stands. (`get_major_induct` reads a name there all the same: official Lean ends
with "unknown constant '[anonymous]'" or a crash on each application of it, whatever its rules say. So it has no answer for what the rules give.) -/
def Tab.isOdd (s : Tab) (t : Tm) : Bool := (parts t []).any fun (c, _) => s.odd.contains c

def Tab.all (s : Tab) (c : Nat) : List Nat := (s.ctorsOf[c]?).getD []

inductive Says where | yes | byParts | no (why : String) | nothing (why : String)

/-- Whether two terms come to one by the steps of Lean's kernel, part by part: `whnf` has to end on both sides, wherever it's asked, and what it gives has to be one term, or two that the
kernel finds equal, or two calls or fields whose parts are like that. So no error is passed over but the one that comes from comparing: there the kernel infers types, and ends with an error over
a term without one, whatever the two are. (`0 a` and `Nat.zero a`: it finds `0` and `Nat.zero` equal, and has no type for `0 a`.) -/
partial def oneBySteps (env : Environment) (a b : Expr) : Bool := a == b || match Kernel.whnf env {} a, Kernel.whnf env {} b with
  | .ok x, .ok y => x == y || match Kernel.isDefEq env {} x y with
    | .ok r => r
    | .error _ => match x, y with
      | .app f a, .app g b => oneBySteps env f g && oneBySteps env a b
      | .proj s i a, .proj t j b => s == t && i == j && oneBySteps env a b
      | .mdata _ a, .mdata _ b => oneBySteps env a b
      | _, _ => false
  | _, _ => false

/-- What Lean's kernel says of two closed terms, of which the second one is the first one after a step: that both come to one, or that they're equal. It denies the step, too, where it finds an
end for one of them alone, or ends with an error as it compares the two. Where it finds none for either (a forged type that isn't one, a term that nobody can compute) there's no answer.
`forged`: whether the environment is. -/
def leans (env : Environment) (forged : Bool) (a b : Expr) : Says :=
  let whnf (e : Expr) : Except String Expr := match Kernel.whnf env {} e with
    | .ok e => .ok e
    | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => .error "a limit"
    | .error _ => .error "an error"
  match whnf a, whnf b with
  | .ok x, .ok y => if x == y then .yes else match Kernel.isDefEq env {} a b with
    | .ok true => .yes
    | .ok false => .no s!"{x} | {y}"
    | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => .nothing "a limit as it compares"
    -- (An error as it compares denies the step, for it's what tells some rules' conditions, and from a term that the kernel accepts it would break the law `step`: soundness-redteam. But for a
    -- first term that it doesn't accept, or over a forged import, where both come to one by its own steps. There a rule can give a term without a type for one that has a type:
    -- `fun motive zero succ => zero` for `Nat.succ`, which it gives an argument more.)
    | .error _ =>
      let hasNoType := forged || match Kernel.check env {} a with | .error _ => true | .ok _ => false
      if hasNoType && oneBySteps env x y then .byParts else .no s!"an error: {x} | {y}"
  | .error e, .error f => .nothing s!"{e}, then {f}"
  | .error e, .ok y => if e == "a limit" then .nothing s!"{e} on the left" else .no s!"{e} | {y}"
  | .ok x, .error e => if e == "a limit" then .nothing s!"{e} on the right" else .no s!"{x} | {e}"

def same (i j : ConstantInfo) : Bool := i.type == j.type && match i, j with
  | .defnInfo a, .defnInfo b => a.value == b.value
  | .recInfo a, .recInfo b => a.rules == b.rules && a.numMinors == b.numMinors && a.numIndices == b.numIndices && a.k == b.k
  | .ctorInfo a, .ctorInfo b => a.numParams == b.numParams && a.numFields == b.numFields && a.induct == b.induct
  | .axiomInfo _, .axiomInfo _ | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ => true
  | .inductInfo a, .inductInfo b => a.ctors == b.ctors
  | _, _ => false

structure Sum where
  asked : HashMap String Nat := {}
  no : Nat := 0
  odd : Nat := 0
  /-- `K` by any steps, over a forged import: what Lean's kernel denies there. The relation allows more than the kernel does (`Red.ruleK`, `whnf`), and the maker doesn't use it. -/
  wider : Nat := 0
  nothing : Nat := 0
  /-- The kernel ends with an error as it compares the two, for they have no type, and both come to one by its steps (`oneBySteps`). -/
  byParts : Nat := 0
  ends : Nat := 0
  /-- Of these: Lean's `whnf` of the first term ends in neither `true` nor `false`: in an error or at a limit, or in another term. -/
  silent : Nat := 0
  silentForged : Nat := 0
  /-- The laws asked, by their names; those that Lean's kernel denies. -/
  laws : HashMap String Nat := {}
  broken : Nat := 0

/-! ## The laws -/

/-- Whether Lean's kernel accepts the term: `none` at a limit. -/
def good (env : Environment) (e : Expr) : Option Bool := match Kernel.check env {} e with
  | .ok _ => some true
  | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => none
  | .error _ => some false

def equal (env : Environment) (a b : Expr) : Option Bool := match Kernel.isDefEq env {} a b with
  | .ok x => some x
  | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => none
  | .error _ => some false

/-- The type that Lean's kernel finds for a term, if it accepts it. -/
def typeOf (env : Environment) (e : Expr) : Option Expr := (Kernel.check env {} e).toOption

/-- Whether two terms that it accepts are of one type. -/
def ofOneType (env : Environment) (a b : Expr) : Option Bool := match typeOf env a, typeOf env b with
  | some t, some u => equal env t u
  | _, _ => none

/-- What `K` gives by values for this recursor, whose proof is this one, if Lean's kernel accepts the two together. -/
def byValues (env : Environment) (tab : Tab) (E : World String) (g p : Tm) : List (String × Tm) :=
  match valueSteps none E (fun t u => equal env (tab.ex t) (tab.ex u) == some true) g with
  | [] => []
  | l => if good env (tab.ex (.app g p)) == some true then l else []

/-- The largest closed parts of a term, in their order, with a variable for each in its place: what `Tm.inst` puts in again. -/
def holes (t : Tm) : Tm × Array Tm := go t 0 #[]
where
  go : Tm → Nat → Array Tm → Tm × Array Tm
  | t, d, a => if d > 0 && t.isBelow 0 && size t > 1 then (.bvar (d + a.size), a.push t) else match t with
    | .app f x => let (f, a) := go f d a; let (x, a) := go x d a; (.app f x, a)
    | .lam b x => let (b, a) := go b d a; let (x, a) := go x (d + 1) a; (.lam b x, a)
    | .pi b x => let (b, a) := go b d a; let (x, a) := go x (d + 1) a; (.pi b x, a)
    | .letE b v x => let (b, a) := go b d a; let (v, a) := go v d a; let (x, a) := go x (d + 1) a; (.letE b v x, a)
    | .proj s i x => let (x, a) := go x d a; (.proj s i x, a)
    | .data m x => let (x, a) := go x d a; (.data m x, a)
    | t => (t, a)

/-- What `Theory` says of a good term and one step of it, asked of Lean's kernel: each with its name, and the terms if it's denied. `a` is good, and `b` is `a` after a step at `a`'s head or in
a part of it. `others`: terms beside it, of its type or not. -/
def laws (env : Environment) (tab : Tab) (E : World String) (t : Tm) (steps : Tm → List Tm) (others : List Tm) : List (String × Bool × String) := Id.run do
  let ex := tab.ex
  let mut out := []
  let ask (law : String) (x : Option Bool) (say : String) : List (String × Bool × String) := match x with
    | some y => [(law, y, say)]
    | none => []
  if good env (ex t) != some true then return []
  -- the parts that the machine goes on with
  match t with
  | .app f a => out := ask "fn" (good env (ex f)) s!"{ex f}" ++ ask "arg" (good env (ex a)) s!"{ex a}" ++ out
  | .letE _ v _ => out := ask "value" (good env (ex v)) s!"{ex v}" ++ out
  | .proj _ _ x => out := ask "inner" (good env (ex x)) s!"{ex x}" ++ out
  | .pi a _ => out := ask "dom" (good env (ex a)) s!"{ex a}" ++ out
  | _ => pure ()
  -- the declared type, and for a type of `K`'s kind its first constructor with its parameters
  if let some ty := tyOf E t then
    out := ask "type" ((good env (ex ty)).map (· && match Kernel.check env {} (ex ty) with
      | .ok s => match Kernel.whnf env {} s with | .ok (.sort _) => true | _ => false
      | _ => false)) s!"{ex t} : {ex ty}" ++ out
  if let (.const i us, its) := t.spine [] then
    if let some d := E.firstCtor i then
      for (_, r) in tab.recs.toList do
        if r.of == i && r.k && r.params ≤ its.length then
          let m := (Tm.const d us).apps (its.take r.params)
          out := ask "first" (good env (ex m)) s!"{ex t} has {ex m}" ++ out
  -- a step at its head
  let byValue := match t with
    | .app g p => byValues env tab E g p
    | _ => []
  for (rule, u) in Rules.steps none E t ++ byValue do
    if u.isBelow 0 then
      out := ask s!"step {rule}" ((good env (ex u)).bind fun g => (equal env (ex t) (ex u)).map (g && ·)) s!"{ex t}   ==>   {ex u}" ++ out
      -- (equal ones are of equal types)
      out := ask "one_eq" (some (ofOneType env (ex t) (ex u) != some false)) s!"{ex t} and {ex u}" ++ out
  -- what two equal functions get is of one type
  if let .app f a := t then
    for g in f :: (steps f).take 2 do
      for b in others do
        if good env (ex (.app g b)) == some true then out := ask "one_arg" (some (ofOneType env (ex a) (ex b) != some false)) s!"{ex a} and {ex b}, for {ex f} and {ex g}" ++ out
  if let (.const c ls, as) := t.spine [] then
    -- two of one type are equal where the function takes a proof by what's declared
    for type in (E.type c ls).toList ++ (E.says c).toList do
      for (is, a) in (takesProofs E [] type).zip as do
        if is then
          for b in others do
            if ofOneType env (ex a) (ex b) == some true then out := ask "proof" (equal env (ex a) (ex b)) s!"{ex a} and {ex b}, of {ex t}" ++ out
    -- one constructor in two terms of one type
    if let some (_, np, _) := E.ctor c then
      for b in others do
        if let (.const c' ls', bs) := b.spine [] then
          if c' == c && np ≤ as.length && bs.length == as.length && ofOneType env (ex t) (ex b) == some true then
            let u := (Tm.const c ls).apps (as.take np ++ bs.drop np)
            out := ask "con" ((good env (ex u)).bind fun g => (equal env (ex ((Tm.const c ls').apps bs)) (ex u)).map (g && ·)) s!"{ex b} and {ex u}" ++ out
  -- closed parts under its binders, each exchanged for what a step makes of it
  let (t', parts) := holes t
  if parts.size > 0 then
    let next := parts.map fun p => ((steps p).head?).getD p
    if next != parts then
      let u := t'.inst (fun i => (next[i]?).getD (.sort 0)) 0
      let back := t'.inst (fun i => (parts[i]?).getD (.sort 0)) 0
      if back == t then out := ask "vars" ((good env (ex u)).bind fun g => (equal env (ex t) (ex u)).map (g && ·)) s!"{ex t}   ==>   {ex u}" ++ out
  return out

/-- A term's closed parts, the term itself first. -/
def closedParts (t : Tm) : List Tm := (if t.isBelow 0 then [t] else []) ++ match t with
  | .app a b | .lam a b | .pi a b => closedParts a ++ closedParts b
  | .letE a b c => closedParts a ++ closedParts b ++ closedParts c
  | .proj _ _ x | .data _ x => closedParts x
  | _ => []

/-- An application of a constructor with parameters, whose levels and parameters are others that come to the same. -/
def otherwise (env : Environment) (e : Expr) : Option Expr := match e.getAppFn with
  | .const c ls => match env.toKernelEnv.find? c with
    | some (.ctorInfo k) =>
      let as := e.getAppArgs
      if k.numParams == 0 || as.size < k.numParams then none else
      let ps := (as.extract 0 k.numParams).map fun p => match typeOf env p with
        | some t => .app (.lam `x t (.bvar 0) .default) p
        | none => p
      some (mkAppN (.const c (ls.map fun l => .max l l)) (ps ++ as.extract k.numParams as.size))
    | _ => none
  | _ => none

/-- The closed parts of a term. -/
partial def closedOf (e : Expr) : List Expr := (if e.hasLooseBVars then [] else [e]) ++ match e with
  | .app a b | .lam _ a b _ | .forallE _ a b _ => closedOf a ++ closedOf b
  | .letE _ a b c _ => closedOf a ++ closedOf b ++ closedOf c
  | .proj _ _ x | .mdata _ x => closedOf x
  | _ => []

/-! ## A case for each condition -/

structure Case where
  cond : Cond
  what : String
  /-- Whether it's one where everything has been checked. -/
  grounded : Bool := false
  /-- What a wrong import says. -/
  change : ConstantInfo → ConstantInfo := id
  term : Expr

def isT (a : List Expr) : Expr := mkAppN (c `V.T.rec [1]) (lam (c `V.T) (c ``Bool) :: a).toArray
def onType (n : Name) (as : List Expr) : Expr := mkAppN (c n) as.toArray
/-- `Quot.mk` with these arguments behind the relation, and whether a quotient was made of `V.T.a`. -/
def quotOf (as : List Expr) : Expr := mkAppN (c ``Quot.mk [1]) (c `V.T :: c `V.never :: as).toArray
def onQuot (q : Expr) : Expr := mkAppN (c ``Quot.lift [1, 1]) #[c `V.T, c `V.never, c ``Bool, c `V.isA, mkApp2 (c `V.same [1]) (c ``Bool) (c `V.isA), q]
def on (n : Name) (f : ConstantInfo → ConstantInfo) (i : ConstantInfo) : ConstantInfo := if i.name == n then f i else i
def says (n : Name) (type : Expr) : ConstantInfo → ConstantInfo := on n fun _ => .axiomInfo { name := n, levelParams := [], type, isUnsafe := false }
def defines (n : Name) (value : Expr) : ConstantInfo → ConstantInfo := on n fun i => .defnInfo { name := n, levelParams := [], type := i.type, value, hints := .regular 1, safety := .safe }
def rules (n : Name) (f : List RecursorRule → List RecursorRule) : ConstantInfo → ConstantInfo := on n fun | .recInfo r => .recInfo { r with rules := f r.rules } | i => i

/-- A type whose first so many binders stand before `last`. -/
def endsIn : Nat → Expr → Expr → Expr
  | n + 1, last, .forallE x t b i => .forallE x t (endsIn n last b) i
  | _, last, _ => last

/-- Each condition of the rules, and what there would be without it. Most were found the hard way, on Dec 28: under a binder a value with a loose variable, a definition under a constructor's
name (soundness-redteam); a first constructor that's a definition, proofs whose types say something else than what they come to (adversarial-tests). And on Dec 30 by this test: a successor of
what nobody can compute (big-numbers). -/
def cases : List Case :=
  let (yes, no) := (c ``true, c ``false)
  let (a, b, t) := (c `V.T.a, c `V.T.b, c `V.T)
  let num (n : Nat) : Expr := .lit (.natVal n)
  [{ cond := .closed, what := "a step under a binder, whose argument is that binder's variable", term := lam t (.app (lam t (lam t (.bvar 1))) (.bvar 0)) },
   { cond := .closedAfter, what := "a definition whose value is a loose variable, under a binder", change := defines `V.ab (.bvar 0), term := lam t (c `V.ab) },
   { cond := .itsStructure, what := "a field of another structure", term := .proj `V.One 0 (mkApp2 (c `V.P2.mk) a yes) },
   { cond := .noQuotient, what := "a field of a quotient", term := .proj ``Quot 0 (quotOf [a]) },
   { cond := .quotientsArguments, what := "a quotient with an argument more", term := onQuot (quotOf [b, a]) },
   { cond := .aConstructor, what := "a rule for a name that's a definition's", change := defines `V.T.a b, term := isT [yes, no, no, a] },
   { cond := .computed, what := "a rule for the successor of a number that nobody can compute: the kernel computes that first", change := defines `V.P2.mk (.bvar 0),
     term := mkAppN (c `V.natRec [1]) #[lam (c ``Nat) (c ``Bool), yes, lam (c ``Nat) (lam (c ``Bool) no),
       .app (c ``Nat.succ) (mkAppN (c `V.P2.rec [1]) #[lam (c `V.P2) (c ``Nat), lam t (lam (c ``Bool) (num 2)), mkApp2 (c `V.P2.mk) a yes])] },
   { cond := .notK, what := "a rule by the constructor's name in a recursor that says that it's of K's kind", change := on `V.T.rec (fun | .recInfo r => .recInfo { r with k := true } | i => i),
     term := isT [yes, no, no, b] },
   { cond := .arguments, what := "a recursor with an argument less", term := isT [yes, no, a] },
   { cond := .firstRule, what := "a second rule for a constructor", change := rules `V.T.rec (fun l => l ++ (l.drop 1).map (fun x => { x with ctor := `V.T.a })), term := isT [yes, no, no, a] },
   { cond := .fields, what := "a rule for more fields than the constructor has", change := rules `V.T.rec (·.map (fun x => { x with nfields := 1 })), term := isT [yes, no, no, a] },
   { cond := .numbersFields, what := "a rule for a successor that says that it has no field", change := rules `V.natRec (·.map (fun x => { x with nfields := 0 })),
     term := mkAppN (c `V.natRec [1]) #[lam (c ``Nat) (c ``Bool), yes, lam (c ``Nat) (lam (c ``Bool) no), num 3] },
   { cond := .noLevels, what := "an operation on numbers with a level", term := mkApp2 (c ``Nat.add [.zero]) (num 2) (num 3) },
   { cond := .isK, what := "a recursor that isn't of K's kind, on an axiom", term := isT [yes, no, no, c `V.ax] },
   { cond := .kArguments, what := "a recursor of K's kind with an argument less", term := mkAppN (c `V.J.rec [1]) #[lam (c ``Bool) (lam (.app (c `V.J) (.bvar 0)) (c ``Bool)), no, c `V.jt] },
   { cond := .itsType, what := "a rule for another type's constructor, and a proof of that type", change := rules `V.I.rec (·.map (fun x => { x with ctor := `V.Q.mk })), term := onType `V.onI [a, a, c `V.qrr, yes] },
   { cond := .firstOfType, what := "a type whose first constructor is another one", change := on `V.J (fun | .inductInfo t => .inductInfo { t with ctors := `V.K.mk :: t.ctors } | i => i),
     term := onType `V.onJ [yes, c `V.jt, yes] },
   { cond := .kConstructor, what := "a first constructor that's a definition", change := defines `V.J.mk (c `V.jf), term := onType `V.onJ [yes, c `V.jt, yes] },
   { cond := .kFirstRule, what := "a second rule for the first constructor", change := rules `V.J.rec (fun l => l ++ l.map (fun x => { x with rhs := lam (arrow (c ``Bool) (.sort 1)) (lam (c ``Bool) no) })),
     term := onType `V.onJ [yes, c `V.jt, yes] },
   { cond := .kFields, what := "a rule for the first constructor that says that it has a field", change := rules `V.I.rec (·.map (fun x => { x with nfields := 1 })), term := onType `V.onI [a, a, c `V.paa, yes] },
   { cond := .oneType, what := "a proof of J false, where the constructor says J true", term := onType `V.onJ [no, c `V.jf, yes] },
   { cond := .proposition, what := "two of one type that's no proposition", term := onType `V.onI [a, b, c `V.pab, yes] },
   { cond := .oneProp, what := "two proofs of two propositions", change := says `V.fq0 (mkApp2 (c `V.Q) (c `V.r) (c `V.k)), term := onType `V.onQ [c `V.r, c `V.k, c `V.fq0, yes] },
   { cond := .still, what := "a recursor whose type says that it gives a proof, and that gives something else",
     change := fun i => says `V.fq0 (mkApp2 (c `V.Q) (c `V.r) (mkAppN (c `V.T.rec [0]) #[lam t (c `V.R), a, a, a, a]))
       (on `V.T.rec (fun | .recInfo r => .recInfo { r with type := endsIn (r.getMajorIdx + 1) (c `V.R) r.type } | i => i) i),
     term := onType `V.onQ [c `V.r, c `V.r, c `V.fq0, yes] },
   { cond := .still, what := "`Quot.lift` of a function that says that it gives a proof, and gives something else",
     change := says `V.fq0 (mkApp2 (c `V.Q) (c `V.r) (mkAppN (c ``Quot.lift [1, 0]) #[t, lam t (lam t (c `V.R)), c `V.R, lam t a, c `V.r, mkApp3 (c ``Quot.mk [1]) t (lam t (lam t (c `V.R))) a])),
     term := onType `V.onQ [c `V.r, c `V.r, c `V.fq0, yes] },
   { cond := .still, what := "a proof that nobody can compute, beside `true`",
     change := fun i => says `V.fq0 (mkApp2 (c `V.Q) yes (c `V.r1)) (defines `V.R1 (c ``Bool)
       (defines `V.r1 (mkAppN (c `V.J.rec [1]) #[lam (c ``Bool) (lam (.app (c `V.J) (.bvar 0)) (c ``Bool)), yes, yes, .app (num 3) (num 1)]) i)),
     term := onType `V.onQ [yes, c `V.r1, c `V.fq0, yes] },
   { cond := .sort, what := "two proofs in a type that says that it takes one argument less: Lean's kernel infers no sort for it", change := on `V.Q (fun | .inductInfo t => .inductInfo { t with type := arrow (c `V.R) (.sort 0) } | i => i),
     term := onType `V.onQ [c `V.r, c `V.r1, c `V.qrs, yes] },
   { cond := .grounded, what := "a proof that says that it's of J false where one of J true is taken", change := says `V.jt (.app (c `V.J) no), term := onType `V.onJ [yes, c `V.jt, yes] },
   { cond := .byValues, what := "a recursor that takes a proof of J false, where the constructor says J true", grounded := true, term := onType `V.onJ [no, c `V.jf, yes] }]

/-- What the relation allows, over a wrong import, and Lean's kernel doesn't: a definition that says that it's a proof is unfolded in `K`'s type, where the kernel first asks for its type.
The maker doesn't take it: it brings the type to its name by the kernel's own steps, and compares the parts as they stand. -/
def wider : Case := {
  cond := .oneType
  what := "K where the type has to be changed inside, by a definition that says that it's a proof"
  change := on `V.ba fun _ => .defnInfo { name := `V.ba, levelParams := [], type := c `V.R, value := c `V.T.a, hints := .regular 1, safety := .safe }
  term := onType `V.onI [c `V.T.a, c `V.ba, c `V.pba, c ``true] }

end RulesAtRandom

open RulesAtRandom in
/-- `rules cases`: the case of each condition. `rules FROM MANY TERMS STEPS CONDITION|- right|forged|both|lawless`: the environments with these numbers, so many terms over each, and of each term
at most so many steps; without a condition of the rules, if one is named. `both`: those with odd numbers are forged. `lawless`: forged ones, and the laws are asked there, too: they needn't hold,
and that they're seen to break shows that this test can see it. A line for each environment as it begins, one for each step that's denied (`RED`), each law that's broken (`LAW`), each step of
which Lean says nothing (`NONE`) and each end where Lean's has none (`SILENT`), and two with the sums. -/
unsafe def main (args : List String) : IO UInt32 := do
  let args := if args == ["cases"] then ["cases", "0", "0", "0", "-", "both"] else args
  let [from_, many, terms, long, cond, kind] := args | throw (.userError "rules cases | FROM MANY TERMS STEPS CONDITION|- right|forged|both|lawless")
  let w := Cond.all.find? fun x => (toString (repr x)).endsWith ("." ++ cond)
  if cond != "-" && w.isNone then throw (.userError s!"no condition {cond}")
  initSearchPath (← findSysroot) [(← IO.appPath).parent.get!.parent.get! / "lib" / "lean"]
  let lawless := kind == "lawless"
  let base ← importModules (loadExts := false) #[{ module := `Init }] {}
  let some file ← (← searchPathRef.get).findWithExt "olean" `Vocab | throw (.userError "no Vocab.olean")
  let (vocab, _) ← readModuleData file
  let consts := vocab.constants.filter fun i => !(i.name.components.any fun p => (toString p).startsWith "injEq" || (toString p).startsWith "sizeOf" || (toString p).startsWith "noConf")
  let some (.recInfo r) := base.find? ``Nat.rec | throw (.userError "no Nat.rec")
  let consts := consts.push (.recInfo { r with name := `V.natRec })
  let named := consts.filter fun i => !i.name.isInternalDetail
  if from_ == "cases" then
    let mut bad := 0
    for x in cases do
      let env := Environment.ofKernelEnv ((consts.map x.change).foldl addRaw base.toKernelEnv)
      -- each step of the term's, and each of what comes after it, nine times over
      let denied (w : Option Cond) : List String := Id.run do
        let ((t0 : Tm), tab) := (do for n in [``Nat.zero, ``Nat.succ, ``Bool.true, ``Bool.false] do discard (name n)
                                    let t ← toTm x.term; meet env (parts t []); return t : M Tm).run {}
        let mut out := []
        let mut now := [t0]
        let E := tab.world x.grounded
        for _ in [0:9] do
          let mut next := []
          for t in now do
            for way in ways w E tab.all (fun _ => []) (fun g _ => valueSteps w E (fun t u => equal env (tab.ex t) (tab.ex u) == some true) g) t do
              if let some (a, b) := way.ask then
                if let .no why := leans env true (tab.ex a) (tab.ex b) then out := s!"{way.rule}: {tab.ex a}  ==>  {tab.ex b}  (Lean's: {why})" :: out
              if !next.contains way.after then next := way.after :: next
          now := next.take 200
        return out.reverse
      let (as_is, without) := (denied none, denied (some x.cond))
      let right := as_is.isEmpty && !without.isEmpty
      IO.println s!"{if right then "right" else "WRONG"} {repr x.cond}: {x.what}{if as_is.isEmpty then "" else s!"; denied as it is: {as_is.take 2}"}{if without.isEmpty then "; nothing is denied without the condition" else ""}"
      if !right then bad := bad + 1
    let env := Environment.ofKernelEnv ((consts.map wider.change).foldl addRaw base.toKernelEnv)
    IO.println s!"what the relation allows beyond Lean's kernel, over a wrong import alone: {wider.what}: Lean's kernel says {(Kernel.whnf env {} wider.term).toOption}"
    let left := Cond.all.filter fun w => !cases.any (·.cond == w)
    IO.println s!"{cases.length} cases, {bad} wrong; conditions without a case: {left.map fun w => toString (repr w)}"
    return if bad == 0 && left.isEmpty then 0 else 1
  let mut sum : Sum := {}
  for seed in [num from_ : num from_ + num many] do
    IO.println s!"at {seed}"
    (← IO.getStdout).flush
    let forged := kind == "forged" || lawless || (kind == "both" && seed % 2 == 1)
    let mut g := mkStdGen (seed * 7919 + 13)
    let mut cs := consts
    if forged then
      for _ in [0:8] do
        let draw : R (Array ConstantInfo) := do
          let mut cs := consts
          for i in consts do
            if let some ty ← oddType i.name then cs := cs.map fun k => if k.name == i.name then .axiomInfo { name := i.name, levelParams := [], type := ty, isUnsafe := false } else k
          if ← chance 40 then
            let x ← oneOf [`V.I.rec, `V.J.rec, `V.K.rec, `V.Q.rec, `V.R.rec, `V.Num.rec]
            let d ← oneOf [`V.I.mk, `V.J.mk, `V.K.mk, `V.Q.mk, `V.R.mk, `V.Num.mk]
            let some i := consts.find? (·.name == x) | pure ()
            let j ← if ← chance 50 then forge consts i else match i with
              | .recInfo r => pure (.recInfo { r with rules := r.rules.map ({ · with ctor := d }) })
              | _ => pure i
            cs := cs.map fun k => if k.name == x then j else k
          if ← chance 15 then
            let x ← oneOf [`V.I, `V.J, `V.K, `V.Q, `V.R, `V.Num]
            let some (.inductInfo t) := consts.find? (·.name == x) | pure ()
            let d ← oneOf [`V.I.mk, `V.J.mk, `V.K.mk, `V.T.a, `V.r]
            cs := cs.map fun k => if k.name == x then .inductInfo { t with ctors := d :: t.ctors } else k
          if ← chance 15 then
            -- the type of a type of `K`'s kind, which the kernel infers before it looks at the parts
            let x ← oneOf [`V.I, `V.J, `V.Q, `V.Q, `V.Num]
            let v ← oneOf [c `V.T, c ``Bool, c `V.R, .sort 0, arrow (c `V.R) (.sort 0), arrow (c `V.R) (arrow (c `V.R) (c `V.T)), arrow (c `V.T) (arrow (c `V.T) (c `V.R))]
            cs := cs.map fun k => match k with
              | .inductInfo t => if t.name == x then .inductInfo { t with type := v } else k
              | _ => k
          if ← chance 30 then
            let v ← oneOf [c ``Bool, c `V.T]
            cs := cs.map fun k => if k.name == `V.R1 then .defnInfo { name := `V.R1, levelParams := [], type := .sort 0, value := v, hints := .regular 1, safety := .safe } else k
          for _ in [0:(← upTo 4) + 1] do
            let i ← oneOf named.toList
            let j ← forge named i
            cs := cs.map fun k => if k.name == i.name then j else k
          return cs
        let (cs', g') := draw.run g
        g := g'
        let all : HashMap Name ConstantInfo := cs'.foldl (fun m i => m.insert i.name i) {}
        unless cs'.any (fun i => circular all [] i.name) do
          cs := cs'
          break
    let env := Environment.ofKernelEnv (cs.foldl addRaw base.toKernelEnv)
    let mut tab : Tab := (do for n in [``Nat.zero, ``Nat.succ, ``Bool.true, ``Bool.false] do discard (name n) : M Unit).run {} |>.2
    for _ in [0:num terms] do
      let draw : R (Expr × List Expr) := do
        let s ← if ← chance 70 then pure .bool else oneOf small
        let e ← gen (3 + (← upTo 2)) [] s
        let mut beside := []
        for _ in [0:4] do beside := (← gen 1 [] (← oneOf [.r, .iaa, .quotR, .quot, .list, .t, .bool, .r])) :: beside
        return (e, beside)
      let ((e, beside), g') := draw.run g
      g := g'
      if e.hasLooseBVars then continue
      let beside := ((closedOf e).filterMap (otherwise env)).take 4 ++ beside
      let ((t0, beside), tab') := (do
        let t ← toTm e
        meet env (parts t [])
        let us ← beside.mapM toTm
        for u in us do meet env (parts u [])
        return (t, us) : M (Tm × List Tm)).run tab
      tab := tab'
      let grounded := !forged || lawless
      let E := tab.world grounded
      let kv := if forged then fun _ _ => [] else byValues env tab E
      let mut t := t0
      let mut wide := false
      if !forged || lawless then
        let parts := (closedParts t0).take 40
        let others := beside.filter (·.isBelow 0) ++ parts.take 8
        for p in parts do
          for (law, yes, say) in laws env tab E p (anywhere E) others do
            sum := { sum with laws := sum.laws.insert law ((sum.laws[law]?).getD 0 + 1) }
            if !yes then
              sum := { sum with broken := sum.broken + 1 }
              IO.println s!"LAW {law} at {seed}: {say}"
      for _ in [0:num long] do
        if size t > 300 then break
        let next := (ways w E tab.all (anywhere E) kv t).filter (·.ask.isSome)
        if next.isEmpty then break
        let (k, g') := (upTo next.length).run g
        g := g'
        let some way := next[k]? | break
        let some (a, b) := way.ask | break
        sum := { sum with asked := sum.asked.insert way.rule ((sum.asked[way.rule]?).getD 0 + 1) }
        -- (no term is drawn that begins with a recursor of `K`'s kind: they come out of the steps, so the law for these is asked here)
        if grounded && way.rule.startsWith "K" && good env (tab.ex a) == some true then
          if let some yes := (good env (tab.ex b)).bind fun g => (equal env (tab.ex a) (tab.ex b)).map (g && ·) then
            sum := { sum with laws := sum.laws.insert s!"step {way.rule}" ((sum.laws[s!"step {way.rule}"]?).getD 0 + 1) }
            if !yes then
              sum := { sum with broken := sum.broken + 1 }
              IO.println s!"LAW step {way.rule} at {seed}: {tab.ex a}   ==>   {tab.ex b}"
        match leans env forged (tab.ex a) (tab.ex b) with
        | .yes => pure ()
        | .byParts => sum := { sum with byParts := sum.byParts + 1 }
        | .no why => if tab.isOdd a then sum := { sum with odd := sum.odd + 1 } else if forged && way.rule == "Ksteps" then sum := { sum with wider := sum.wider + 1 } else
          sum := { sum with no := sum.no + 1 }
          for (i, j) in cs.zip consts do
            if forged && !same i j then IO.println s!"  forged {i.name} : {i.type}{match i with | .defnInfo d => s!" := {d.value}" | .recInfo r => s!" (params {r.numParams}, motives {r.numMotives}, minors {r.numMinors}, indices {r.numIndices}, k {r.k}, rules {r.rules.map fun (ru : RecursorRule) => (ru.ctor, ru.nfields)})" | .ctorInfo c => s!" (a constructor of {c.induct}, {c.numParams} {c.numFields})" | _ => ""}"
          IO.println s!"RED {way.rule} at {seed} {if forged then "forged" else "right"}: {tab.ex a}   ==>   {tab.ex b}   (Lean's: {why})"
        | .nothing why =>
          sum := { sum with nothing := sum.nothing + 1 }
          IO.println s!"NONE {way.rule} at {seed} {if forged then "forged" else "right"}: {tab.ex a}   ==>   {tab.ex b}   ({why})"
        t := way.after
        if forged && way.rule == "Ksteps" then wide := true
      -- the whole way
      if let .const c 0 := t then
        if c == E.bool true || c == E.bool false then
          sum := { sum with ends := sum.ends + 1 }
          let end_ : Option Expr := match Kernel.whnf env {} e with
            | .ok x => if x.isConstOf ``true || x.isConstOf ``false then some x else none
            | _ => none
          match end_ with
          | some x =>
            if x != tab.ex t && !tab.isOdd t0 && !wide then
              sum := { sum with no := sum.no + 1 }
              IO.println s!"RED the whole way at {seed} {if forged then "forged" else "right"}: {e}   ==>   {tab.ex t}   (Lean's: {x})"
          | none =>
            sum := if forged then { sum with silentForged := sum.silentForged + 1 } else { sum with silent := sum.silent + 1 }
            let said := match Kernel.whnf env {} e with
              | .ok x => s!"{x}"
              | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => "a limit"
              | .error _ => "an error"
            IO.println s!"SILENT at {seed} {if forged then "forged" else "right"}{if tab.isOdd t0 then ", a recursor without a type for its last argument" else ""}{if wide then ", K by any steps" else ""}: {e}   ==>   {tab.ex t}   (Lean's: {said})"
  IO.println s!"asked {sum.asked.toList.map fun (a, b) => s!"{a} {b}"}; denied {sum.no}; no answer {sum.nothing}; a recursor without a type for its last argument {sum.odd}; K by any steps, forged {sum.wider}; ways to the end {sum.ends}"
  IO.println s!"laws {sum.laws.toList.map fun (a, b) => s!"{a.replace " " "_"} {b}"}; broken {sum.broken}; silent {sum.silent}, forged {sum.silentForged}; by parts {sum.byParts}"
  return if sum.no == 0 && sum.broken == 0 && sum.silent == 0 then 0 else 1
