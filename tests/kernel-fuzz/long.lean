import Lean
open Lean
set_option linter.unusedVariables false

/-! spec 040 FR100: random questions for the kernel about long terms, whose answers `cargo xtask oracle
kernel-fuzz` compares with stock Lean's. A case is its number: the same two terms in every run, and what
`Kernel.whnf` and `Kernel.check` make of each and `Kernel.isDefEq` of both.

The terms are applications to up to 300 arguments, under up to 600 binders, of constants, definitions and
lambdas, whose parts name variables near and far: slean's kernel keeps an application's arguments and a
term's environment in parts, and only the slots of an environment that a term reads. The second term is the
first with a part exchanged, or written another way: an application's last arguments bound by a lambda, a
lambda's arguments put in, a definition unfolded, its binders named otherwise.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself). -/

noncomputable section
axiom Fn : (Nat → Nat) → Nat
axiom Fn2 : (Nat → Nat → Nat) → Nat → Nat
axiom fN : Nat → Nat
axiom n : Nat
def Arity : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → Arity n
axiom F : (n : Nat) → Arity n
/-- `run n f` applies `f` to `n` numbers, one after another. -/
def run : (n : Nat) → Arity n → Nat → Nat
  | 0, x, _ => x
  | n + 1, f, x => run n (f x) (Nat.succ x)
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


def arities := [2, 7, 20, 31, 32, 33, 34, 40, 63, 64, 65, 70, 96, 97, 130, 300]
def widths := [1, 5, 6, 7, 8, 14, 31, 62, 63, 64, 65, 66, 70, 100, 200, 249, 255, 256, 257, 258, 262, 263, 264, 300, 515, 600]

/-- A variable among `k`, near or far. -/
def var (k : Nat) : M Expr := do
  if k == 0 then return mkConst ``n
  match ← rnd 4 with
  | 0 => return .bvar (← rnd (min k 8))
  | 1 => return .bvar (k - 1 - (← rnd (min k 8)))
  | _ => return .bvar (← rnd k)

def atom (k : Nat) : M Expr := do
  match ← rnd 5 with
  | 0 => return lit (← rnd 4)
  | 1 => return mkConst ``n
  | _ => var k

/-- A number, a term under `k` variables, all numbers, with some `size` parts. -/
partial def term (size k : Nat) : M Expr := do
  if size == 0 then atom k
  else
    let some_ (n : Nat) : M (Array Expr) := do
      let mut xs := #[]
      let mut left := size
      for _ in [0:n] do
        let s ← if left > 0 && (← oneIn (n / 3 + 1)) then rnd left else pure 0
        left := left - s
        xs := xs.push (← term s k)
      return xs
    let rec lams (n : Nat) (b : Expr) : Expr := match n with
      | 0 => b
      | n + 1 => .lam (.num `x n) nat (lams n b) .default
    match ← rnd 14 with
    | 0 | 1 | 2 =>
      let a ← choose arities
      return mkAppN (mkConst (.num `g a)) (← some_ a)
    | 3 | 4 =>
      let a ← choose arities
      return mkAppN (mkConst (.num `h a)) (← some_ a)
    | 5 | 6 =>
      let a ← choose arities
      let b ← term (size / 2) (k + a)
      return mkAppN (lams a b) (← some_ a)
    | 7 | 8 => return mkApp (mkConst ``Fn) (.lam `z nat (← term (size - 1) (k + 1)) .default)
    | 9 =>
      let b ← term (size - 1) (k + 2)
      return mkApp2 (mkConst ``Fn2) (.lam `y nat (.lam `z nat b .default) .default) (← atom k)
    | 10 => return .letE `l nat (← term (size / 2) k) (← term (size / 2) (k + 1)) false
    | 11 => return mkApp2 (mkConst ``Nat.add) (← term (size / 2) k) (← atom k)
    | 12 =>
      let a ← choose arities
      return mkApp3 (mkConst ``run) (mkNatLit a) (mkApp (mkConst ``F) (mkNatLit a)) (← term (size - 1) k)
    | _ => return mkApp (mkConst ``fN) (← term (size - 1) k)

partial def nodes (e : Expr) : Nat := match e with
  | .app f a => nodes f + nodes a + 1
  | .lam _ _ b _ | .forallE _ _ b _ => nodes b + 1
  | .letE _ _ v b _ => nodes v + nodes b + 1
  | _ => 1

/-- `e` with its part of number `i`, under `k` variables, made another by `f`. -/
partial def at_ (e : Expr) (i k : Nat) (f : Nat → Expr → M Expr) : M Expr := do
  if i == 0 then f k e
  else match e with
  | .app g a =>
    let m := nodes a
    if i ≤ m then return .app g (← at_ a (i - 1) k f)
    else
      -- Not a function: what is there is no number.
      let j := i - m - 1
      match g with
      | .app .. => if j == 0 then f k e else return .app (← at_ g j k f) a
      | .lam .. => if j == 0 then f k e else return .app (← at_ g j k f) a
      | _ => f k e
  | .lam x t b i' => return .lam x t (← at_ b (i - 1) (k + 1) f) i'
  | .letE x t v b d =>
    let m := nodes v
    if i ≤ m then return .letE x t (← at_ v (i - 1) k f) b d
    else return .letE x t v (← at_ b (i - m - 1) (k + 1) f) d
  | _ => f k e

/-- Whether `e` stands for a number, by its form. -/
def isNumber (e : Expr) : Bool := match e.getAppFn with
  | .const (.num `g a) _ | .const (.num `h a) _ => e.getAppNumArgs == a
  | .const ``n _ | .lit _ => true
  | .const ``fN _ | .const ``Fn _ => e.getAppNumArgs == 1
  | .const ``Fn2 _ | .const ``Nat.add _ => e.getAppNumArgs == 2
  | .const ``run _ => e.getAppNumArgs == 3
  | .bvar _ | .letE .. => true
  | _ => false

/-- `e` written another way, or another term. -/
def other (env : Environment) (same : Bool) (k : Nat) (e : Expr) : M Expr := do
  match ← rnd (if same then 5 else 9) with
  | 0 => return e.headBeta
  | 1 =>
    -- Some last arguments bound by a lambda, or all but the first ones.
    let as := e.getAppArgs
    if as.size == 0 then return e
    let j := 1 + (← rnd as.size)
    let f := (mkAppN e.getAppFn as[0:as.size - j]).liftLooseBVars 0 j
    if as[as.size - j:].any (fun a => a.isLambda) || f.isLambda then return e
    if (e.getAppFn.isConstOf ``Fn || e.getAppFn.isConstOf ``Fn2 || e.getAppFn.isConstOf ``run) then return e
    let b := mkAppN f ((List.range j).map fun i => Expr.bvar (j - 1 - i)).toArray
    let l := (List.range j).foldl (fun b i => Expr.lam (.num `w i) nat b .default) b
    return mkAppN l as[as.size - j:]
  | 2 =>
    match e.getAppFn with
    | .const (.num `h a) _ => match env.find? (.num `h a) with
      | some (.defnInfo d) => return d.value.beta e.getAppArgs
      | _ => return e
    | _ => return e
  | 3 => return e.replace fun
    | .lam x t b i => if b.looseBVarRange > 400 then none else some (.lam (.num `r 0) t b i)
    | _ => none
  | 4 => if isNumber e then return .app (.lam `v nat (.bvar 0) .default) e else return e
  | 5 | 6 => if isNumber e then atom k else return e
  | 7 =>
    -- One argument exchanged for another.
    let as := e.getAppArgs
    if as.size < 2 then return e
    let (i, j) := (← rnd as.size, ← rnd as.size)
    if (as[i]!.isLambda || as[j]!.isLambda || !e.getAppFn.isConst || e.getAppFn.isConstOf ``run || e.getAppFn.isConstOf ``Fn2) then return e
    return mkAppN e.getAppFn (as.set! i as[j]!)
  | _ => if isNumber e then term 2 k else return e

/-- The constants `g a` and `h a` of `a` arguments, `h` a definition. -/
def constants (env : Environment) : Environment := Id.run do
  let mut env := env
  let add (env : Environment) (d : Declaration) := match env.addDeclCore 0 0 d none with
    | .ok env => env
    | .error _ => env
  let type (a : Nat) := (List.range a).foldl (fun t _ => Expr.forallE `x nat t .default) nat
  for a in arities do
    env := add env (.axiomDecl { name := .num `g a, levelParams := [], type := type a, isUnsafe := false })
  for a in arities do
    let t := type a
    let (b, _) := (term 6 a).run { s := UInt64.ofNat (a * 7919 + 88172645463325252) }
    -- (A definition that names no other `h`.)
    let b := b.replace fun
      | .const (.num `h k) _ => some (mkConst (.num `g k))
      | _ => none
    let mut v := b
    for _ in [0:a] do v := .lam `x nat v .default
    env := add env (.defnDecl { name := .num `h a, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe })
  return env

def questions (env : Environment) : M (Expr × Expr) := do
  let w ← choose widths
  let a ← term (4 + (← rnd 24)) w
  let same ← oneIn 2
  let mut b := a
  for _ in [0 : 1 + (← rnd 3)] do
    b ← at_ b (← rnd (nodes b)) w (other env same)
  -- Under `w` binders, applied to some arguments, or to none.
  let binders (e : Expr) (x : Name) := (List.range w).foldl (fun e i => Expr.lam (.num x i) nat e .default) e
  let n ← match ← rnd 3 with
    | 0 => pure 0
    | 1 => pure w
    | _ => rnd (w + 1)
  let mut args := #[]
  for _ in [0:n] do args := args.push (← term (if ← oneIn 20 then 2 else 0) 0)
  return (mkAppN (binders a `a) args, mkAppN (binders b `b) args)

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
  let env := constants (← getEnv)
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
