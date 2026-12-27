-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR84): terms whose metadata is equal to Lean's `==` and not the same, since it holds a syntax and
`Syntax.structEq` leaves out where that stands in the source. What the kernel makes of terms (an inductive type's constructors and recursor, the answers
of `Kernel.whnf` and `Kernel.check`) has each one's own metadata, as official Lean's; what it finds equal doesn't depend on it.

slean's kernel had one of them for all that are equal, the first one it read.
-/
open Lean Meta

namespace Places

/-- `e` with the metadata that the elaborator writes for a pattern's hole at `pos`. -/
def at_ (pos : Nat) (e : Expr) : Expr :=
  let info := SourceInfo.synthetic ⟨pos⟩ ⟨pos + 6⟩
  .mdata (KVMap.insert {} `_patWithRef (.ofSyntax (.node info ``Parser.Term.hole #[.atom info "_"]))) e

/-- The places that the metadata in `e` names, in order. -/
partial def places (e : Expr) : List Nat :=
  match e with
  | .app f a => places f ++ places a
  | .lam _ t b _ | .forallE _ t b _ => places t ++ places b
  | .letE _ t v b _ => places t ++ places v ++ places b
  | .mdata d b =>
    let its := d.entries.filterMap fun (_, v) => match v with | .ofSyntax s => s.getPos?.map (·.byteIdx) | _ => none
    its ++ places b
  | .proj _ _ b => places b
  | _ => []

def nat := mkConst ``Nat

run_meta do
  let u := mkConst `U
  let ctor (n : Name) (p : Nat) : Constructor :=
    { name := `U ++ n, type := .forallE `a (at_ p nat) (.forallE `b (at_ (p + 1) nat) u .default) .default }
  addDecl (.inductDecl [] 0 [{ name := `U, type := mkSort 1, ctors := [ctor `one 10, ctor `two 20, ctor `three 30] }] false)
  for n in [`U.one, `U.two, `U.three, `U.rec] do
    let c ← getConstInfo n
    IO.println s!"{n}: {places c.type}"
    if let .recInfo r := c then IO.println s!"  its rules: {r.rules.map fun r => places r.rhs}"

run_meta do
  let pair := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  for (name, pos) in [(`first, 10), (`second, 20), (`third, 30)] do
    let value := .lam `n nat (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (at_ pos (.bvar 0)) (.bvar 0)) .default
    addDecl (.defnDecl { name, levelParams := [], type := .forallE `n nat pair .default, value, hints := .abbrev, safety := .safe })
  for name in [`second, `first, `third, `second] do
    withLocalDeclD `x nat fun x => do
      let e := .app (mkConst name) x
      IO.println s!"{name}: whnf {places (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e))}"
      let equal ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) e (.app (mkConst `first) x))
      IO.println s!"  equal to first's: {equal}"
  let e := .lam `x (at_ 70 nat) (.lam `y (at_ 80 nat) (.bvar 0) .default) .default
  IO.println s!"the type of a function: {places (← ofExceptKernelException (Kernel.check (← getEnv) {} e))}"

end Places
