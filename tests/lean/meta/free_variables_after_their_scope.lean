import Lean
/-!
spec 027 FR55: questions about variables in their scope, after it, and in the context of a
metavariable that outlives it. What an earlier question knew of a variable is no answer to a later
one, but the type of a compound term is: Meta's cache has it, as here.
-/
open Lean Meta
def two (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n
structure S where (a b : Nat)
abbrev Fam : List Type → Type → Type
  | [], α => α
  | σ :: σs, α => σ → Fam σs α

def blur (r : String) : String := Id.run do
  let mut out := ""
  let mut last := false
  for c in r.toList do
    if c.isDigit || (last && c == '.') then
      if !last then out := out.push '#'
      last := true
    else
      out := out.push c
      last := false
  return out

/- What `x` answers. (Not in `ask`: the compiler's code for its loop goes by the numbers of generated names then, which slean's
need not be, DIFFERENCES.md.) -/
@[noinline] def answer (when_ what : String) (x : MetaM MessageData) : MetaM Unit := do
  let r ← try (← addMessageContextFull (← x)).toString catch ex => do pure s!"throws {← ex.toMessageData.toString}"
  IO.println s!"{when_} {what}: {blur r}"

/- The same questions while the variables are in scope, and after. -/
def ask (when_ : String) (xs : Array Expr) : MetaM Unit := do
  let #[σs, n, p, s, h, v] := xs | return
  let add a b := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat) (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
  let eq a b := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  let show_ := answer when_
  for (what, e) in [("n", n), ("p", p), ("v", v), ("h", h), ("Fam", mkApp2 (mkConst ``Fam) σs (mkSort 0)), ("two n", mkApp (mkConst ``two) n), ("two v", mkApp (mkConst ``two) v),
      ("n + n", add n n), ("v + n", add v n), ("s.1", .proj ``S 0 s), ("n = v", eq n v), ("fun x => n", .lam `x (mkConst ``Nat) n .default), ("fun x : p => x", .lam `x p (.bvar 0) .default), ("∀ x : p, p", .forallE `x p p .default)] do
    show_ s!"inferType {what}" (do return m!"{← inferType e}")
    show_ s!"whnf {what}" (do return m!"{← whnf e}")
    show_ s!"whnfR {what}" (do return m!"{← whnfR e}")
    show_ s!"whnfCore {what}" (do return m!"{← whnfCore e}")
    show_ s!"isProp {what}" (do return m!"{← isProp e}")
    show_ s!"isProof {what}" (do return m!"{← isProof e}")
    show_ s!"isTypeFormer {what}" (do return m!"{← isTypeFormer e}")
    show_ s!"isDefEq self {what}" (do return m!"{← isDefEq (.mdata {} e) e}")
    show_ s!"isDefEq n {what}" (do return m!"{← isDefEq e n}")
    show_ s!"isDefEq v {what}" (do return m!"{← isDefEq v e}")
    show_ s!"isDefEq 3 {what}" (do return m!"{← isDefEq e (mkNatLit 3)}")
    show_ s!"isDefEq ? {what}" (do let m ← mkFreshExprMVar none; let b ← isDefEq m e; return m!"{b}")
    show_ s!"check {what}" (do check e; return "ok")
    show_ s!"reduce {what}" (do return m!"{← reduce e}")
    show_ s!"unfold {what}" (do return m!"{← unfoldDefinition? e}")
    show_ s!"getLevel {what}" (do return m!"{← getLevel e}")
    show_ s!"simp {what}" (do let (r, _) ← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])) (simprocs := #[← Simp.getSimprocs]); return m!"{r.expr}")
    show_ s!"dsimp {what}" (do let (r, _) ← dsimp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])) (simprocs := #[← Simp.getSimprocs]); return m!"{r}")
    show_ s!"synth {what}" (do return m!"{← synthInstance? (mkApp (mkConst ``Decidable) (eq e e))}")

run_meta do
  let (xs, ms) ← withLocalDeclD `σs (mkApp (mkConst ``List [1]) (mkSort 1)) fun σs =>
    withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `p (mkSort 0) fun p => withLocalDeclD `s (mkConst ``S) fun s =>
    withLocalDeclD `h p fun h => withLetDecl `v (mkConst ``Nat) (mkNatLit 3) fun v => do
      let xs := #[σs, n, p, s, h, v]
      ask "in" xs
      -- metavariables of the scope, which outlive it
      let m₁ ← mkFreshExprMVar (mkConst ``Nat)
      let m₂ ← mkFreshExprMVar p
      return (xs, #[m₁, m₂])
  ask "after" xs
  -- a metavariable's own context declares them
  for m in ms do
    for x in xs do
      let r ← try (do let b ← isDefEq m x; return s!"{b}") catch ex => do pure s!"throws {← ex.toMessageData.toString}"
      IO.println s!"after ?m := x: {blur r}"
    m.mvarId!.withContext do ask "in ?m's" xs
