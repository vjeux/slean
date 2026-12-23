import Lean
/-!
spec 027 FR43: what `Meta` still says of a closed term after its environment changed while its caches stayed: each kind of
change that goes through `CoreM`, asked before and after it, after it alone, and once it is undone. A constant that one
declares, undoes and declares otherwise keeps its first `whnf`.
-/
open Lean Meta

def tell (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"throws {(← e.toMessageData.toString).replace "\n" " "}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat
def pr (e : Expr) : MetaM String := return (s!"{← ppExpr e}").replace "\n" " "
def defn (n : Name) (ty v : Expr) : Declaration := .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

/-- The questions on `e`, all of them things `Meta` keeps for closed terms. -/
def asked (e : Expr) : MetaM String := do
  let q (x : MetaM String) : MetaM String := try x catch ex => pure s!"throws({(← ex.toMessageData.toString).replace "\n" " "})"
  return s!"whnf {← q do pr (← whnf e)}; R {← q do pr (← whnfR e)}; I {← q do pr (← whnfI e)}; D {← q do pr (← whnfD e)}; type {← q do pr (← inferType e)}; info {← q do return toString (← getFunInfo e.getAppFn).paramInfo.size}; =1 {← q do return toString (← isDefEq e (mkNatLit 1))}; =2 {← q do return toString (← isDefEq e (mkNatLit 2))}; at {← q do pr (← whnf (mkApp3 (mkConst ``ite [1]) nat (mkConst ``True) (mkConst ``instDecidableTrue)))}"

/-- `e` asked, the environment changed by `f`, asked again; and changed without the first asking. -/
def around (what : String) (es : List Expr) (f : CoreM Unit) : MetaM Unit := do
  let s ← saveState
  for first in [true, false] do
    modify fun s => { s with cache := {} }
    if first then for e in es do tell s!"{what} | before | {← pr e}" (asked e)
    f
    for e in es do tell s!"{what} | {if first then "after" else "only after"} | {← pr e}" (asked e)
    s.restore
    for e in es do tell s!"{what} | {if first then "undone" else "undone, not asked before"} | {← pr e}" (asked e)

@[irreducible] def irr : Nat := 1
def semi : Nat := 1
@[reducible] def red : Nat := 1
def two (n : Nat) : Nat := n + 1
structure Pt where (x y : Nat)
def pt : Pt := ⟨1, 2⟩
def rec1 : Nat → Nat | 0 => 1 | n+1 => rec1 n
opaque op : Nat
axiom ax : Nat
def viaSemi : Nat := semi
def viaTwo : Nat := two 1

run_meta do
  let c n := mkConst n
  for (n, l) in [("irreducible", ReducibilityStatus.irreducible), ("semireducible", .semireducible), ("reducible", .reducible)] do
    around s!"{n} by CoreM" [c ``irr, c ``semi, c ``red, mkApp (c ``two) (mkNatLit 1), c ``viaSemi, c ``viaTwo] do
      for d in [``irr, ``semi, ``red, ``two, ``viaSemi, ``viaTwo] do setReducibilityStatus d l
  around "declared" [c `later, mkApp (c `laterF) (mkNatLit 1), mkApp2 (c ``Nat.add) (c `later) (mkNatLit 1), mkApp (c ``two) (c `later)] do
    addDecl (defn `later nat (mkNatLit 2)); addDecl (defn `laterF (.forallE `x nat nat .default) (.lam `x nat (.bvar 0) .default))
  around "an axiom" [c `later, mkApp (c ``two) (c `later)] do addDecl (.axiomDecl { name := `later, levelParams := [], type := nat, isUnsafe := false })
  around "smart unfolding body" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo, c ``semi] do
    addDecl (defn (``two ++ `_sunfold) (.forallE `x nat nat .default) (.lam `x nat (mkNatLit 2) .default)); addDecl (defn (``semi ++ `_sunfold) nat (mkNatLit 2))
  around "class" [.proj ``Pt 0 (c ``pt), mkApp (c ``Pt.x) (c ``pt)] do
    match addClass (← getEnv) ``Pt with | .ok env => setEnv env | .error e => IO.println s!"no class: {← e.toString}"
  around "matcher" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do
    modifyEnv fun env => Match.Extension.addMatcherInfo env ``two { numParams := 0, numDiscrs := 1, altInfos := #[], uElimPos? := none, discrInfos := #[{}], overlaps := {} }
  around "auxiliary recursor" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do modifyEnv fun env => markAuxRecursor env ``two
  around "projection" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do modifyEnv fun env => addProjectionFnInfo env ``two ``Nat.succ 0 0 false
  around "recursive" [mkApp (c ``rec1) (mkNatLit 3), mkApp (c ``rec1) (mkNatLit 0)] do setReducibilityStatus ``rec1 .irreducible
  around "option" [mkApp (c ``rec1) (mkNatLit 3)] do modifyEnv id

-- declared as one thing, asked, undone, declared as another
run_meta do
  let s ← saveState
  let c := mkConst `later
  let es := [c, mkApp (mkConst ``two) c, mkApp2 (mkConst ``Nat.add) c (mkNatLit 1)]
  for (w, d) in [("2", defn `later nat (mkNatLit 2)), ("1", defn `later nat (mkNatLit 1)), ("a type", defn `later (mkSort 1) nat), ("an axiom", .axiomDecl { name := `later, levelParams := [], type := nat, isUnsafe := false }), ("1 again", defn `later nat (mkNatLit 1))] do
    addDecl d
    for e in es do tell s!"later is {w} | {← pr e}" (asked e)
    s.restore
    for e in es do tell s!"later was {w} | {← pr e}" (asked e)
