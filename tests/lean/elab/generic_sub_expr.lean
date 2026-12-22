import Lean
/-!
spec 023 FR50: the monad-generic helpers of `Lean.PrettyPrinter.Delaborator.SubExpr` (`descend`, the
`with*` navigators, `nextExtraPos`), run through the caller's dictionaries. A call of one in this file
is specialized, so each is taken by its name (`evalConst`): in slean that is the Rust port. They run
in `ReaderT SubExpr (StateT HoleIterator MetaM)` and print what the navigated action observes: the
expression and position at each step, the local declarations the binder navigators introduce, the
folds' order, the hole iterator's positions.
-/
open Lean Meta PrettyPrinter.Delaborator

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f
macro "compiled% " env:ident f:ident : term => `(@code _ @$f $env ``$f)

abbrev M := ReaderT SubExpr (StateT SubExpr.HoleIterator MetaM)

/-- What an action sees: the expression and the position. -/
def here (tag : String) : M String := do
  return s!"{tag}: {← SubExpr.getExpr} @ {((← SubExpr.getPos) : Nat)}"

/-- What a binder navigator's body sees: the local declaration of the free variable too. -/
def underBinder (fvar : Expr) : M String := do
  let d ← fvar.fvarId!.getDecl
  return s!"{← here "body"} [{d.userName} : {d.type}]"

def nat : Expr := .const ``Nat []
def app3 : Expr := mkAppN (.const ``Nat.add []) #[mkNatLit 1, mkNatLit 2]
def app5 : Expr :=
  mkAppN (.const ``ite [1]) #[nat, .const ``True [], .const ``instDecidableTrue [], mkNatLit 7,
    mkNatLit 8]
def lam : Expr := .lam `y nat (mkApp2 (.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default
def pi : Expr := .forallE `z nat (mkApp2 (.const ``Eq [1]) nat (.bvar 0) |>.app (.bvar 0)) .implicit
def letE : Expr := .letE `w nat (mkNatLit 3) (mkApp2 (.const ``Nat.add []) (.bvar 0) (.bvar 0)) false
def letNd : Expr := .letE `v nat (mkNatLit 4) (.bvar 0) true
def md : Expr := .mdata (KVMap.empty.insert `k (.ofNat 1)) (mkNatLit 5)
def proj : Expr :=
  .proj ``Prod 1 (mkAppN (.const ``Prod.mk [1, 1]) #[nat, nat, mkNatLit 1, mkNatLit 2])

/-- Runs `x` at the root of `e`, from a name generator of its own: the free variables print alike. -/
def at' (name : String) (e : Expr) (x : M String) : MetaM Unit := do
  let ngen ← getNGen
  setNGen { namePrefix := `_test }
  let (s, it) ← (x { expr := e, pos := SubExpr.Pos.root }).run {}
  let used := (← getNGen).idx
  setNGen ngen
  IO.println s!"{name}: {s} (holes {it.curr} {it.top}, names {used})"

run_meta do
  let env ← getEnv
  let descend := compiled% env SubExpr.descend
  at' "descend" app3 (descend (mkNatLit 9) 1 (here "x"))
  let withAppFn := compiled% env SubExpr.withAppFn
  at' "withAppFn" app3 (withAppFn (here "x"))
  let withAppArg := compiled% env SubExpr.withAppArg
  at' "withAppArg" app3 (withAppArg (here "x"))
  let withType := compiled% env SubExpr.withType
  at' "withType" app3 (withType (here "x"))
  at' "withType (lam)" lam (withType (here "x"))
  let withAppFnArgs := compiled% env SubExpr.withAppFnArgs
  let fold : M String := do
    let r ← withAppFnArgs (return [← here "head"]) fun acc => return acc ++ [← here "arg"]
    return ", ".intercalate r
  at' "withAppFnArgs" app5 fold
  at' "withAppFnArgs (const)" nat fold
  let withBoundedAppFnArgs := compiled% env SubExpr.withBoundedAppFnArgs
  let withBoundedAppFn := compiled% env SubExpr.withBoundedAppFn
  for n in [0, 1, 2, 5, 9] do
    at' s!"withBoundedAppFnArgs {n}" app5 do
      let r ← withBoundedAppFnArgs n (return [← here "fn"]) fun acc => return acc ++ [← here "arg"]
      return ", ".intercalate r
    at' s!"withBoundedAppFn {n}" app5 (withBoundedAppFn n (here "x"))
  let withBindingDomain := compiled% env SubExpr.withBindingDomain
  at' "withBindingDomain" pi (withBindingDomain (here "x"))
  let withBindingBody' := compiled% env SubExpr.withBindingBody'
  at' "withBindingBody'" lam (withBindingBody' `a (fun fv => return fv) underBinder)
  at' "withBindingBody' (pi)" pi (withBindingBody' `b (fun fv => return fv) underBinder)
  let withBindingBody := compiled% env SubExpr.withBindingBody
  at' "withBindingBody" lam (withBindingBody `c (here "x"))
  let withProj := compiled% env SubExpr.withProj
  at' "withProj" proj (withProj (here "x"))
  let withMDataExpr := compiled% env SubExpr.withMDataExpr
  at' "withMDataExpr" md (withMDataExpr (here "x"))
  let withLetVarType := compiled% env SubExpr.withLetVarType
  at' "withLetVarType" letE (withLetVarType (here "x"))
  let withLetValue := compiled% env SubExpr.withLetValue
  at' "withLetValue" letE (withLetValue (here "x"))
  let withLetBody := compiled% env SubExpr.withLetBody
  at' "withLetBody" letE (withLetBody (here "x"))
  at' "withLetBody (nondep)" letNd (withLetBody (here "x"))
  let withNaryFn := compiled% env SubExpr.withNaryFn
  at' "withNaryFn" app5 (withNaryFn (here "x"))
  let withNaryArg := compiled% env SubExpr.withNaryArg
  for i in [0, 2, 4] do
    at' s!"withNaryArg {i}" app5 (withNaryArg i (here "x"))
  let nextExtraPos := compiled% env SubExpr.nextExtraPos
  at' "nextExtraPos" nat do
    let a ← nextExtraPos
    let b ← nextExtraPos
    let c ← nextExtraPos
    return s!"{(a : Nat)} {(b : Nat)} {(c : Nat)}"
