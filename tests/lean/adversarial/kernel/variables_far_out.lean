import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR6, FR10, FR24): the kernel's questions, and `Meta`'s, on terms
whose variables are bound far out or not at all. Terms that nest 65,535 binders were refused, and a loose variable of
number 65,534 filled the memory. A loose variable that a function was given and doesn't read was taken for one that it
reads, beside 255 others.
-/
open Lean Meta

namespace Adv.FarOut

opaque f (g : Nat → Nat) : Nat

def nat : Expr := mkConst ``Nat
def under (n : Nat) (e : Expr) : Expr := n.repeat (fun e => .lam `x nat e .default) e

/-- A term, or what tells it from others where it's long. -/
def short : Expr → String
  | e@(.lam ..) => s!"a function {e.hash}"
  | e@(.forallE ..) => s!"a type {e.hash}"
  | e => toString e

def said (show_ : α → String) : Except Kernel.Exception α → String
  | .ok a => show_ a
  | .error (.other m) => if m.startsWith "type checker does not support loose" then "refused" else "error: " ++ m
  | .error _ => "another error"

run_meta do
  let env ← getEnv
  for i in [0, 1, 62, 63, 64, 254, 255, 16383, 16384, 65532, 65533, 65534, 65535, 65536, 100000, 1048573] do
    let v := Expr.bvar i
    let id := Expr.lam `x nat (.bvar 0) .default
    IO.println s!"#{i}: whnf {said short (Kernel.whnf env {} v)}, {said short (Kernel.whnf env {} (mkApp id v))}, \
      {said short (Kernel.whnf env {} (.lam `x nat (.bvar (i + 1)) .default))}; \
      isDefEq {said toString (Kernel.isDefEq env {} v v)}, {said toString (Kernel.isDefEq env {} v nat)}, \
      {said toString (Kernel.isDefEq env {} (mkApp id v) v)}; check {said short (Kernel.check env {} v)}"

run_meta do
  let env ← getEnv
  for n in [1, 31, 32, 63, 64, 65, 255, 256, 257, 16384, 16385, 65534, 65535, 65536, 100000] do
    let outermost := under n (.bvar (n - 1))
    let redex := under n (mkApp (.lam `y nat (.bvar 0) .default) (.bvar (n - 1)))
    let next := under n (.bvar (n - 2))
    let given := mkApp outermost (mkRawNatLit 1)
    let all := mkAppN outermost (Array.replicate n (mkRawNatLit 7))
    IO.println s!"{n} binders: whnf {said short (Kernel.whnf env {} outermost)}, \
      {said short (Kernel.whnf env {} given)}, {said short (Kernel.whnf env {} all)}; \
      isDefEq {said toString (Kernel.isDefEq env {} outermost redex)}, \
      {said toString (Kernel.isDefEq env {} outermost next)}; check {said short (Kernel.check env {} outermost)}"
    IO.println s!"  Meta: whnf {short (← whnf given)}; type {short (← inferType given)}; \
      isDefEq {← isDefEq outermost redex}"
    if n ≤ 65536 then
      let type ← inferType outermost
      let d := Declaration.defnDecl
        { name := `d, levelParams := [], type, value := outermost, hints := .abbrev, safety := .safe }
      IO.println s!"  a definition: {said (fun _ => "yes") (env.toKernelEnv.addDeclCore 0 0 d none)}"

/-- `(fun x₀ z x₁ … xₙ => f (fun y => x₀ + x₁ + … + xₙ + y)) 0 a 1 … n`: `z` isn't read. -/
def unread (n : Nat) (a : Expr) : Expr :=
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let sum := n.fold (fun i _ s => add s (.bvar (n - i))) (.bvar (n + 2))
  let body := mkApp (mkConst ``f) (.lam `y nat (add sum (.bvar 0)) .default)
  mkAppN (under (n + 2) body) (#[mkRawNatLit 0, a] ++ (Array.range n).map mkRawNatLit)

run_meta do
  let env ← getEnv
  let lctx := ({} : LocalContext).mkLocalDecl ⟨`w⟩ `w nat
  let other := mkApp (mkConst ``f) (.lam `y nat (.bvar 0) .default)
  for n in [1, 5, 29, 60, 70, 252, 253, 254, 255, 256, 300, 1000] do
    let (loose, free) := (unread n (.bvar 0), unread n (.fvar ⟨`w⟩))
    let eq (s t : Expr) := said toString (Kernel.isDefEq env lctx s t)
    IO.println s!"{n} read beside one that isn't: {eq loose other} {eq other loose} {eq loose loose} {eq loose free} \
      {eq free loose} {eq free other}"

end Adv.FarOut
