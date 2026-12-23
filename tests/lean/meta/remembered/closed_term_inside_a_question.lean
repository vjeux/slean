import Lean
/-!
spec 027 FR43: what `Meta` still says of a closed term that it met only inside another question, after its environment
changed while its caches stayed. A question on one of 14 terms around `e`, or on none; the change, through `CoreM`; then each
question about `e` and about the term around it, on the caches the first question left. 43,008 answers, one number for the 16
after a first question. The engine kept these answers only where they read an option: 452 were worked out anew.
-/
open Lean Meta

/-- Whether every answer is printed. -/
def whole := false

def nat := mkConst ``Nat
def defn (n : Name) (ty v : Expr) : Declaration := .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
def one (x : MetaM Expr) : MetaM String := do
  try return (s!"{← ppExpr (← x)}").replace "\n" " " catch e => return s!"throws({(← e.toMessageData.toString).replace "\n" " "})"

@[irreducible] def irr : Nat := 1
def semi : Nat := 1
@[reducible] def red : Nat := 1
def two (n : Nat) : Nat := n + 1
structure Pt where (x y : Nat)
def pt : Pt := ⟨1, 2⟩
def rec1 : Nat → Nat | 0 => 1 | n+1 => rec1 n
def viaSemi : Nat := semi
def viaTwo : Nat := two 1
class K (α : Type) where k : α
instance kNat : K Nat := ⟨semi⟩

/-- Terms that hold `e : Nat`, whose own reductions reduce `e`. -/
def around (e : Expr) : MetaM (List (String × Expr)) := do
  let nl := mkNatLit
  let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat e (nl 2)
  return [("id", mkApp2 (mkConst ``id [1]) nat e), ("add", mkApp2 (mkConst ``Nat.add) e (nl 1)), ("add'", mkApp2 (mkConst ``Nat.add) (nl 1) e), ("two", mkApp (mkConst ``two) e),
    ("fst", .proj ``Prod 0 pair), ("Prod.fst", mkApp3 (mkConst ``Prod.fst [0, 0]) nat nat pair), ("decide", mkApp2 (mkConst ``Decidable.decide) (mkNatEq e (nl 1)) (mkApp2 (mkConst ``Nat.decEq) e (nl 1))),
    ("rec1", mkApp (mkConst ``rec1) e), ("succ", mkApp (mkConst ``Nat.succ) e), ("fun", mkApp (mkLambda `x .default nat (mkApp (mkConst ``two) (.bvar 0))) e),
    ("let", .letE `x nat e (mkApp2 (mkConst ``Nat.add) (.bvar 0) (nl 1)) false), ("ble", mkApp2 (mkConst ``Nat.ble) e (nl 1)),
    ("ofNat", mkApp3 (mkConst ``OfNat.ofNat [0]) nat (nl 5) (mkApp (mkConst ``instOfNatNat) e))]

def qs : List (String × (Expr → MetaM Expr)) := [("whnf", whnf), ("whnfR", whnfR), ("whnfI", whnfI), ("whnfD", whnfD), ("type", inferType),
  ("=?= 1", fun e => return toExpr (← isDefEq e (mkNatLit 1))), ("=?= 2", fun e => return toExpr (← isDefEq e (mkNatLit 2))), ("reduce", fun e => reduce e)]

def ask (what : String) (es : List Expr) (f : CoreM Unit) : MetaM Unit := do
  let s ← saveState
  for e in es do
    for (w, o) in ("nothing", nat) :: (← around e) do
      for (q, qf) in qs do
        modify fun s => { s with cache := {} }
        let r0 ← one (qf o)
        f
        let mut out := #[]
        for (q', qf') in qs do
          -- (each of the second questions alone, on the caches the first left)
          let c := (← get).cache
          out := out.push s!"{q'} {← one (qf' e)}"
          let r ← one (qf' o)
          out := out.push s!"{r}"
          modify fun s => { s with cache := c }
        let answers := s!"{r0} {out.toList}"
        IO.println s!"{what} | {(← one (pure e))} | {w} {q} | {out.size} answers, {hash answers}"
        if whole then IO.println answers
        s.restore

run_meta do
  let c n := mkConst n
  for (n, l) in [("irreducible", ReducibilityStatus.irreducible), ("reducible", .reducible)] do
    ask n [c ``irr, c ``semi, c ``red, c ``viaSemi, c ``viaTwo] do for d in [``irr, ``semi, ``red, ``two, ``viaSemi, ``viaTwo] do setReducibilityStatus d l
  ask "declared" [c `later, mkApp (c ``two) (c `later)] do addDecl (defn `later nat (mkNatLit 2))
  ask "an axiom" [c `later] do addDecl (.axiomDecl { name := `later, levelParams := [], type := nat, isUnsafe := false })
  ask "smart unfolding body" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo, c ``semi] do
    addDecl (defn (``two ++ `_sunfold) (.forallE `x nat nat .default) (.lam `x nat (mkNatLit 2) .default)); addDecl (defn (``semi ++ `_sunfold) nat (mkNatLit 2))
  ask "matcher" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do
    modifyEnv fun env => Match.Extension.addMatcherInfo env ``two { numParams := 0, numDiscrs := 1, altInfos := #[], uElimPos? := none, discrInfos := #[{}], overlaps := {} }
  ask "auxiliary recursor" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do modifyEnv fun env => markAuxRecursor env ``two
  ask "projection" [mkApp (c ``two) (mkNatLit 1), c ``viaTwo] do modifyEnv fun env => addProjectionFnInfo env ``two ``Nat.succ 0 0 false
  ask "recursive" [mkApp (c ``rec1) (mkNatLit 3), mkApp (c ``rec1) (mkNatLit 0)] do setReducibilityStatus ``rec1 .irreducible
