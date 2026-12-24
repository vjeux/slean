import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR78, spec 027 FR41): projections of fields that no structure has,
up to 2^65. Any natural number can stand in one, though `addDecl` refuses it. Two of them are two terms, the same only
if their numbers are, to the kernel and to `Meta`: from 2^32 - 1 on they were all one field to the kernel.
-/
open Lean Meta

namespace Adv.FieldsPast32

structure P where
  a : Nat
  b : Nat

def p : P := ⟨3, 4⟩

def fields : List Nat :=
  [0, 1, 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32 - 2, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 33, 2 ^ 63, 2 ^ 64 - 1,
    2 ^ 64, 2 ^ 64 + 1, 2 ^ 65, 2 ^ 65 + 1]

def first (s : String) : String := (s.splitOn "\n").headD ""

def said (show_ : α → MetaM String) : Except Kernel.Exception α → MetaM String
  | .ok a => show_ a
  | .error e => return first (← (e.toMessageData {}).toString)

def saidOfMeta (x : MetaM String) : MetaM String :=
  try x catch e => return first (← e.toMessageData.toString)

run_meta do
  let ty := mkConst ``P
  let made := mkApp2 (mkConst ``P.mk) (mkRawNatLit 3) (mkRawNatLit 4)
  withLCtx (({} : LocalContext).mkLocalDecl ⟨`x⟩ `x ty) #[] do
    let env ← getEnv
    let lctx ← getLCtx
    let shown (e : Expr) : MetaM String := return s!"{e}"
    let of (i : Nat) (e : Expr) := Expr.proj ``P i e
    let fn (i : Nat) := Expr.lam `y ty (of i (.bvar 0)) .default
    for (what, e) in [("a constant", mkConst ``p), ("two numbers", made), ("a variable", .fvar ⟨`x⟩),
        ("a loose variable", .bvar 0)] do
      for i in fields do
        IO.println s!"{what}, field {i}: whnf {← said shown (Kernel.whnf env lctx (of i e))}; \
          applied {← said shown (Kernel.whnf env lctx (mkApp (fn i) e))}; \
          check {← said shown (Kernel.check env lctx (of i e))}"
        unless e.hasLooseBVars do
          IO.println s!"  Meta: whnf {← saidOfMeta do shown (← whnf (of i e))}; \
            applied {← saidOfMeta do shown (← whnf (mkApp (fn i) e))}; \
            type {← saidOfMeta do shown (← inferType (of i e))}"
      -- of two fields, only the pairs that aren't refused or different
      for i in fields do
        for j in fields do
          let r ← said (fun b => return toString b) (Kernel.isDefEq env lctx (of i e) (of j e))
          let m ← if e.hasLooseBVars then pure "" else saidOfMeta do return toString (← isDefEq (of i e) (of j e))
          if i == j || r == "true" || m == "true" then IO.println s!"{what}, fields {i} and {j}: {r} {m}"
    for i in fields do
      let succ (i : Nat) := mkApp (mkConst ``Nat.succ) (of i (.fvar ⟨`x⟩))
      let same (s : Nat → Expr) := said (fun b => return toString b) (Kernel.isDefEq env lctx (s i) (s (i + 1)))
      let sameToMeta (s : Nat → Expr) := saidOfMeta do return toString (← isDefEq (s i) (s (i + 1)))
      IO.println s!"{i} and the next: in functions {← same fn}, {← sameToMeta fn}; \
        in arguments {← same succ}, {← sameToMeta succ}"
      let value := of i (mkConst ``p)
      let d := Declaration.defnDecl
        { name := `d, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }
      IO.println s!"a definition: {← said (fun _ => return "yes") (env.toKernelEnv.addDeclCore 0 0 d none)}"

/-!
Constants with such fields, which got into an environment without a check: what a later one reads of each, twice and beside
the others, is what got in (spec 014 FR98). The field itself nobody reads. (Stock Lean refuses a module that has them, so this
file's own environment stays without.)
-/

/-- `e`, and beside it a projection of the field `i`. -/
def beside (e : Expr) (i : Nat) : Expr := mkApp (.lam `x (mkConst ``Nat) e .default) (.proj ``P i (mkConst ``p))

def defn (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

run_meta do
  let nat := mkConst ``Nat
  let mut env := (← getEnv).toKernelEnv
  for (n, i) in [(`c0, 2 ^ 40), (`c1, 2 ^ 41), (`c2, 2 ^ 40), (`c3, 2 ^ 70)] do
    let .ok env' := env.addDeclWithoutChecking (defn n (beside nat i) (beside (mkRawNatLit 3) i)) | throwError "not added"
    env := env'
  for n in [`c0, `c1, `c2, `c3, `c1, `c0] do
    let add (d : Declaration) := said (fun _ => return "yes") (env.addDeclCore 0 0 d none)
    let three := mkApp3 (mkConst ``Eq [1]) nat (mkConst n) (mkRawNatLit 3)
    IO.println s!"{n}: its type read {← add (defn `d nat (mkConst n))}, \
      its value too {← add (defn `d three (mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 3)))}"

end Adv.FieldsPast32
