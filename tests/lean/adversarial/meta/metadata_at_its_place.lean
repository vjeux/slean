-- check-output
import Lean
/-!
Adversarial test of `Meta` (spec 006 FR16, spec 027 FR76): terms of several constants whose metadata is equal to Lean's `==` and
not the same, since it holds a syntax and `Syntax.structEq` leaves out where that stands in the source. The elaborator writes such
metadata into a statement for a pattern like `fun (x, y) => …` (`_patWithRef`). What `Meta` makes of a constant's term has that
constant's own.

slean's engine had one of them for all that are equal, the first one met: `second x` unfolded to `first`'s place.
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

/-- `def name (n : Nat) : Nat := n + pos` with metadata at `pos` around `n`, `theorem name.rule : ∀ n, name n = n + pos` with the
same at `pos + 1`, and `instance name.inst : Inhabited (Fin (pos + 1))` with it at `pos + 2`. -/
def add (name : Name) (pos : Nat) : MetaM Unit := do
  let sum (pos' : Nat) (x : Expr) := mkApp2 (mkConst ``Nat.add) (at_ pos' x) (mkRawNatLit pos)
  let value := .lam `n nat (sum pos (.bvar 0)) .default
  addDecl (.defnDecl { name, levelParams := [], type := .forallE `n nat nat .default, value, hints := .abbrev, safety := .safe })
  let its := .app (mkConst name) (.bvar 0)
  let type := .forallE `n nat (mkApp3 (mkConst ``Eq [1]) nat its (sum (pos + 1) (.bvar 0))) .default
  let value := .lam `n nat (mkApp2 (mkConst ``Eq.refl [1]) nat its) .default
  addDecl (.thmDecl { name := name ++ `rule, levelParams := [], type, value })
  let fin := .app (mkConst ``Fin) (mkRawNatLit (pos + 1))
  let (zero, bound) := (mkRawNatLit 0, mkRawNatLit (pos + 1))
  let value ← mkAppOptM ``Fin.mk #[bound, at_ (pos + 2) zero, ← mkDecideProof (← mkLt zero bound)]
  let (name, type) := (name ++ `inst, .app (mkConst ``Inhabited [1]) fin)
  let value := mkApp2 (mkConst ``Inhabited.mk [1]) fin value
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  setReducibilityStatus name .instanceReducible
  addInstance name .global 1000

def say (what : String) (e : Expr) : MetaM Unit := do IO.println s!"  {what}: {places (← instantiateMVars e)}"

run_meta do
  for (name, pos) in [(`first, 10), (`second, 20), (`third, 30)] do add name pos

/-- What `Meta` makes of `name`'s terms. -/
def ask (name : Name) (pos : Nat) : MetaM Unit := withLocalDeclD `x nat fun x => do
  IO.println s!"{name}"
  let its := .app (mkConst name) x
  let rule := name ++ `rule
  say "unfoldDefinition" (← unfoldDefinition its)
  say "whnfCore of it" (← whnfCore (← unfoldDefinition its))
  say "whnf of a pair's part" (← whnf (← mkAppM ``Prod.fst #[← mkAppM ``Prod.mk #[at_ 90 its, its]]))
  say "deltaExpand" (← deltaExpand its (· == name))
  say "under a binder" (← lambdaTelescope (.lam `y nat (.app (mkConst name) (.bvar 0)) .default) fun _ b => unfoldDefinition b)
  say "a theorem's type" (← inferType (.app (mkConst rule) x))
  let (_, _, type) ← forallMetaTelescope (← inferType (mkConst rule))
  say "for a metavariable" type
  let goal ← mkFreshExprMVar (← mkEq its (mkRawNatLit 7))
  let r ← goal.mvarId!.rewrite (← goal.mvarId!.getType) (mkConst rule)
  say "rewritten" r.eNew
  say "its proof" r.eqProof
  let ctx ← Simp.mkContext {} (simpTheorems := #[← ({} : SimpTheorems).addConst rule]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp (← goal.mvarId!.getType) ctx
  say "simplified" r.expr
  let inst ← synthInstance (.app (mkConst ``Inhabited [1]) (.app (mkConst ``Fin) (mkRawNatLit (pos + 1))))
  say s!"the instance {inst} unfolded" (← unfoldDefinition inst)
  let m ← mkFreshExprMVar nat
  let other := mkApp2 (mkConst ``Nat.add) (at_ 77 m) (mkRawNatLit pos)
  IO.println s!"  isDefEq with metadata of another place: {← isDefEq (← unfoldDefinition its) other}"
  say "what it assigned" m
  let m ← mkFreshExprMVar nat
  IO.println s!"  isDefEq with a metavariable: {← isDefEq m (← unfoldDefinition its)}"
  say "what it assigned" m

run_meta do
  for (name, pos) in [(`first, 10), (`second, 20), (`third, 30)] do ask name pos
run_meta do
  for (name, pos) in [(`third, 30), (`first, 10), (`second, 20)] do ask name pos

/-- The elaborator's own: two statements with the same pattern at two places, one unfolded, one rewritten with. -/
def all (f : Nat × Nat → Nat) : Nat := f (1, 2)
def one := all fun (x, y) => x + y
def two := all fun (x, y) => x + y
theorem three : two = all fun (x, y) => x + y := rfl

partial def places' (e : Expr) : List Nat :=
  match e with
  | .app f a => places' f ++ places' a
  | .lam _ t b _ | .forallE _ t b _ => places' t ++ places' b
  | .mdata d b =>
    let place := fun (_, v) => match v with | .ofSyntax s => (s.getPos? (canonicalOnly := false)).map (·.byteIdx) | _ => none
    d.entries.filterMap place ++ places' b
  | _ => []

run_meta do
  for n in [``one, ``two] do
    let e ← unfoldDefinition (mkConst n)
    IO.println s!"{n}: {places' e == places' ((← getConstInfo n).value!)}"
  let goal ← mkFreshExprMVar (← mkEq (mkConst ``two) (mkRawNatLit 3))
  let r ← goal.mvarId!.rewrite (← goal.mvarId!.getType) (mkConst ``three)
  IO.println s!"three: {places' r.eNew == places' ((← getConstInfo ``three).type)}"

end Places
