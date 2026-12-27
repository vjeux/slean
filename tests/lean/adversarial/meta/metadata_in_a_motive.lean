-- min-lean: 4.37.0 the check of a motive that visits each subterm once is new there
-- check-output
import Lean
/-! spec 027 FR77: `rw`'s check of its motive (`checkMotive?`) visits a subterm once, by a table that goes by `Expr.equal`. That
leaves out where a syntax in a metadata stands in the source, so of two subterms that differ in that alone the second one gets
what was made of the first one, and nothing is worked out again. Printed is which places the new goal has, and how many names
were taken. -/
open Lean Meta
def at_ (pos : Nat) (e : Expr) : Expr :=
  let info := SourceInfo.synthetic ⟨pos⟩ ⟨pos + 6⟩
  .mdata (KVMap.insert {} `_patWithRef (.ofSyntax (.node info ``Parser.Term.hole #[.atom info "_"]))) e
partial def places (e : Expr) : List Nat :=
  match e with
  | .app f a => places f ++ places a
  | .lam _ t b _ | .forallE _ t b _ => places t ++ places b
  | .letE _ t v b _ => places t ++ places v ++ places b
  | .mdata d b => (d.entries.filterMap fun (_, v) => match v with
      | .ofSyntax s => s.getPos?.map (·.byteIdx)
      | _ => none) ++ places b
  | .proj _ _ b => places b
  | _ => []
def g (n : Nat) : Nat := n
def two (a _ : Nat) : Nat := a
axiom g_ax (n : Nat) : g n = n + 0
opaque P : (Nat → Nat) → Nat → (Nat → Nat) → Nat → Prop
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let gx := mkApp (mkConst ``g) x
  -- `P (fun k => two (g x) k) y (fun k => two (g x) k) y`, with metadata in the `fun`s, on them, or around what's rewritten
  let f (what p : Nat) : Expr :=
    let l (b : Expr) := .lam `k (mkConst ``Nat) b .default
    match what with
    | 0 => l (at_ p (mkApp2 (mkConst ``two) gx (.bvar 0)))
    | 1 => at_ p (l (mkApp2 (mkConst ``two) gx (.bvar 0)))
    | 2 => l (mkApp2 (mkConst ``two) (at_ p gx) (.bvar 0))
    | _ => l (.app (at_ p (l (mkApp2 (mkConst ``two) gx (.bvar 0)))) gx)
  for what in [0, 1, 2, 3] do for (p, q) in [(1, 1), (1, 2), (2, 1)] do
    let e := mkApp4 (mkConst ``P) (f what p) y (f what q) y
    let m ← mkFreshExprMVar e
    let before := (← getNGen).idx
    let r ← m.mvarId!.rewrite e (mkApp (mkConst ``g_ax) x)
    IO.println s!"{what}, {p} and {q}: {places (← instantiateMVars r.eNew)}, {(← getNGen).idx - before} names"
