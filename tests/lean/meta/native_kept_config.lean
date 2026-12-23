import Lean

/-!
spec 027 FR20, FR41: what `whnf`, `inferType` and `isDefEq` answer depends on every setting of
`Meta.Config`, and on none of the questions asked before under another one. Each question under each
configuration, alone (`as c`: the same as under `c`), then after the same question under others: a
line `c after c'` would be an answer that depends on the earlier one. The output is reference Lean's.
-/

open Lean Meta

structure Pt where
  a : Nat
  b : Nat
def d (n : Nat) : Nat := n + 1
@[reducible] def r (n : Nat) : Nat := n + 1
@[irreducible] def ir (n : Nat) : Nat := n + 1
@[instance_reducible] def ii (n : Nat) : Nat := n + 1
@[implicit_reducible] def im (n : Nat) : Nat := n + 1
@[match_pattern] def mp : Nat := 0
class Q (α : Type) where q : α
instance iq : Q Nat := ⟨7⟩
def T (n : Nat) : Type := match n with | 0 => Nat | _ + 1 => Bool
def UH (_ : Nat) : Type := Nat
structure Bundle where
  carrier : Type
def natB : Bundle := ⟨Nat⟩
unif_hint (s : Bundle) where s ≟ natB ⊢ Bundle.carrier s ≟ Nat
axiom ax : ∃ n : Nat, n = 0
opaque op : Nat → Nat → Nat
def idl (α : Type) : Type := α

/-- The questions, on terms with fresh metavariables each time. -/
def questions (x z hz h₁ h₂ p α : Expr) : MetaM (Array (String × MetaM String)) := do
  -- (for the names that are drawn before the loops are compiled: which of two equal programs stock Lean
  -- v4.35.0 makes of them follows from those, spec 001 DEC-9)
  let _drawn : Nat := 0
  let n := mkConst ``Nat
  let c (f : Name) (a : Expr) := mkApp (mkConst f) a
  let two := mkNatLit 2
  let terms : List (String × Expr) := [
    ("d 1", c ``d (mkNatLit 1)), ("r 1", c ``r (mkNatLit 1)), ("ir 1", c ``ir (mkNatLit 1)), ("ii 1", c ``ii (mkNatLit 1)),
    ("im 1", c ``im (mkNatLit 1)), ("d x", c ``d x), ("z", z), ("hz", hz), ("d z", c ``d z),
    ("let", .letE `y n two (c ``Nat.succ (.bvar 0)) false), ("have", .letE `y n two (c ``Nat.succ (.bvar 0)) true),
    ("unused let", .letE `y n two (mkNatLit 3) false), ("unused have", .letE `y n two (mkNatLit 3) true),
    ("beta", mkApp (.lam `y n (c ``Nat.succ (.bvar 0)) .default) two),
    ("proj", .proj ``Pt 0 (mkApp2 (mkConst ``Pt.mk) two two)), ("proj p", .proj ``Pt 0 p),
    ("proj fn", c ``Pt.a (mkApp2 (mkConst ``Pt.mk) two two)), ("Q.q", mkApp2 (mkConst ``Q.q) n (mkConst ``iq)),
    ("T 0", c ``T (mkNatLit 0)), ("T mp", c ``T (mkConst ``mp)), ("T (d x)", c ``T (c ``d x)), ("T (r 1)", c ``T (c ``r (mkNatLit 1))),
    ("rec", mkApp4 (mkConst ``Nat.rec [1]) (.lam `y n n .default) two (.lam `y n (.lam `i n (.bvar 0) .default) .default) (mkNatLit 1)),
    ("UH 1", c ``UH (mkNatLit 1)), ("idl", c ``idl n)]
  let show1 (x : MetaM MessageData) : MetaM String := do
    let s ← saveState
    let r ← try let m ← x; (← addMessageContext m).toString catch ex => return s!"throws {← ex.toMessageData.toString}"
    s.restore
    return r
  let mut qs := #[]
  for (what, e) in terms do
    qs := qs.push (s!"whnf {what}", show1 do return m!"{← whnf e} | {← whnfCore e} | {← inferType e}")
  let eq (what : String) (mk : MetaM (Expr × Expr)) :=
    (s!"isDefEq {what}", show1 do
      let (a, b) ← mk
      let r ← isDefEq a b
      return m!"{r} {← instantiateMVars a}")
  let mv (t : Expr) := mkFreshExprMVar t
  let nn := mkForall `y .default n n
  return qs ++ #[
    eq "d 1, 2" (pure (c ``d (mkNatLit 1), two)), eq "r 1, 2" (pure (c ``r (mkNatLit 1), two)),
    eq "ii 1, 2" (pure (c ``ii (mkNatLit 1), two)), eq "im 1, 2" (pure (c ``im (mkNatLit 1), two)),
    eq "ir 1, 2" (pure (c ``ir (mkNatLit 1), two)), eq "z, 5" (pure (z, mkNatLit 5)), eq "hz, 5" (pure (hz, mkNatLit 5)),
    eq "p eta" (pure (p, mkApp2 (mkConst ``Pt.mk) (.proj ``Pt 0 p) (.proj ``Pt 1 p))),
    eq "p eta fn" (pure (p, mkApp2 (mkConst ``Pt.mk) (c ``Pt.a p) (c ``Pt.b p))),
    eq "proofs" (pure (h₁, h₂)), eq "offset" (do return (c ``Nat.succ (← mv n), mkNatLit 5)),
    eq "offset add" (do return (mkNatAdd (← mv n) (mkNatLit 2), mkNatLit 5)),
    eq "fo" (do return (mkApp (← mv nn) x, mkApp2 (mkConst ``op) two x)),
    eq "fo 2" (do return (mkApp (← mv nn) two, mkApp2 (mkConst ``op) two two)),
    eq "quasi" (do return (mkApp2 (← mv (mkForall `y .default n nn)) x x, c ``d x)),
    eq "const" (do return (mkApp (← mv nn) two, mkNatLit 5)),
    eq "ctx" (do let m ← mv n; withLocalDeclD `w n fun w => return (m, mkApp2 (mkConst ``op) w w)),
    eq "hint" (do return (c ``Bundle.carrier (← mv (mkConst ``Bundle)), n)),
    eq "univ" (do let u ← mkFreshLevelMVar; let v ← mkFreshLevelMVar; return (mkSort (.max u v), mkSort (.max v (.param `w)))),
    eq "univ max" (do let u ← mkFreshLevelMVar; return (mkSort (.max u (.succ u)), mkSort (.succ (.param `w)))),
    eq "univ imax" (do let u ← mkFreshLevelMVar; return (mkSort (.imax u (.param `w)), mkSort (.param `w))),
    eq "instance" (do return (mkApp2 (mkConst ``Q.q) n (← mkFreshExprMVar (c ``Q n) .synthetic), mkNatLit 7)),
    eq "opaque mvar" (do return (← mkFreshExprSyntheticOpaqueMVar n `o, two)),
    eq "type" (do return (← mv α, x)), eq "types" (pure (c ``idl n, n)), eq "UH" (pure (c ``UH x, n)),
    eq "T" (pure (c ``T (c ``im (mkNatLit 1)), mkConst ``Bool)), eq "T mp" (pure (c ``T (mkConst ``mp), n))]

/-- The configurations: each setting of `Meta.Config` changed alone. -/
def configs : List (String × (MetaM Unit → MetaM Unit)) :=
  let t (n : String) (m : TransparencyMode) : String × (MetaM Unit → MetaM Unit) := (n, withTransparency m)
  let c (n : String) (f : Meta.Config → Meta.Config) : String × (MetaM Unit → MetaM Unit) := (n, withConfig f)
  [("base", id), t "none" .none, t "reducible" .reducible, t "instances" .instances, t "implicit" .implicit, t "all" .all,
   c "foApprox" ({ · with foApprox := true }), c "ctxApprox" ({ · with ctxApprox := true }),
   c "quasiPatternApprox" ({ · with quasiPatternApprox := true }), c "constApprox" ({ · with constApprox := true }),
   c "isDefEqStuckEx" ({ · with isDefEqStuckEx := true }), c "no unificationHints" ({ · with unificationHints := false }),
   c "no proofIrrelevance" ({ · with proofIrrelevance := false }), c "assignSyntheticOpaque" ({ · with assignSyntheticOpaque := true }),
   c "no offsetCnstrs" ({ · with offsetCnstrs := false }), c "etaStruct none" ({ · with etaStruct := .none }),
   c "etaStruct notClasses" ({ · with etaStruct := .notClasses }), c "no univApprox" ({ · with univApprox := false }),
   c "no iota" ({ · with iota := false }), c "no beta" ({ · with beta := false }), c "proj no" ({ · with proj := .no }),
   c "proj yes" ({ · with proj := .yes }), c "proj yesWithDeltaI" ({ · with proj := .yesWithDeltaI }),
   c "no zeta" ({ · with zeta := false }), c "no zetaDelta" ({ · with zetaDelta := false }), c "no zetaUnused" ({ · with zetaUnused := false }),
   c "no zetaHave" ({ · with zetaHave := false }), c "atMatcher" ({ · with canUnfoldPredicateConfig := .atMatcher }),
   ("approx", approxDefEq), ("full approx", fullApproxDefEq),
   ("tracked zeta delta", fun k => do let _ ← withTrackingZetaDelta k),
   ("custom unfold", withCanUnfoldPred fun _ info => return info.name == ``ir), ("new depth", withNewMCtxDepth)]

-- Every question under every configuration, alone and then after the same question under each
-- other one: prints what it answers alone, and where an answer depends on the one before.
run_meta do
  let n := mkConst ``Nat
  let exn := mkApp2 (mkConst ``Exists [1]) n (.lam `n n (mkApp3 (mkConst ``Eq [1]) n (.bvar 0) (mkNatLit 0)) .default)
  withLocalDeclD `x n fun x => withLetDecl `z n (mkNatLit 5) fun z => withLetDecl `hz n (mkNatLit 5) (nondep := true) fun hz =>
  withLocalDeclsDND #[(`h₁, exn), (`h₂, exn), (`p, mkConst ``Pt)] fun ps => do
    let qs ← questions x z hz ps[0]! ps[1]! ps[2]! n
    for (what, q) in qs do
      let mut alone := #[]
      let mut out := m!"{what}:"
      for (name, cfg) in configs do
        let ans ← IO.mkRef ""
        resetCache
        cfg do ans.set (← q)
        let a ← ans.get
        if alone.all (·.2 != a) then out := out ++ m!"\n  {name}: {a}"
        else if let some (b, _) := alone.find? (·.2 == a) then out := out ++ m!"\n  {name}: as {b}"
        alone := alone.push (name, a)
      for (first, cfg₁) in configs do
        unless ["base", "none", "all", "no zetaDelta", "full approx", "atMatcher", "custom unfold"].contains first do continue
        for (name, cfg₂) in configs, (_, a) in alone do
          let ans ← IO.mkRef ""
          resetCache
          cfg₁ do discard q
          cfg₂ do ans.set (← q)
          unless (← ans.get) == a do out := out ++ m!"\n  {name} after {first}: {← ans.get}"
      logInfo out
