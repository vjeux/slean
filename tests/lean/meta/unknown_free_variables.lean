import Lean
import Std.Tactic.BVDecide
/-!
spec 027 FR51: a free variable the local context does not declare. Lean looks its declaration up
when a term reduces to it, when it is compared or assigned, and throws `unknown free variable`; the
native engine must throw there too. By tactics, whose comparison of `bv_normalize` with stock Lean
on 2,034 library statements found it (the last command).
-/
open Lean Meta
abbrev Fam : List Type → Type → Type
  | [], α => α
  | σ :: σs, α => σ → Fam σs α
abbrev Pr (σs : List Type) := Fam σs Prop
def two (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n
structure S where (a b : Nat)
/-- `k` on variables that are not in the local context. -/
def try_ (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch ex => pure s!"throws {← ex.toMessageData.toString}"
  let mut out := ""
  let mut last := false
  for c in r.toList do
    if c.isDigit || (last && c == '.') then
      if !last then out := out.push '#'
      last := true
    else
      out := out.push c
      last := false
  IO.println s!"{what}: {out}"
def out (e : Expr) : MetaM String := return toString (← instantiateMVars e)
def unknown (k : Array Expr → MetaM Unit) : MetaM Unit := do
  -- made in a scope that has ended
  let xs ← withLocalDeclD `σs (mkApp (mkConst ``List [1]) (mkSort 1)) fun σs =>
    withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `p (mkSort 0) fun p => withLocalDeclD `s (mkConst ``S) fun s =>
    withLocalDeclD `h p fun h => withLetDecl `v (mkConst ``Nat) (mkNatLit 3) fun v => return #[σs, n, p, s, h, v]
  k xs
run_meta unknown fun xs => do
  let #[σs, n, p, s, h, v] := xs | return
  let add a b := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat) (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
  let eq a b := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  for (what, e) in [("σs", σs), ("n", n), ("p", p), ("v", v), ("Pr σs", mkApp (mkConst ``Pr) σs), ("Fam σs Prop", mkApp2 (mkConst ``Fam) σs (mkSort 0)),
      ("two n", mkApp (mkConst ``two) n), ("n + 1", add n (mkNatLit 1)), ("n + n", add n n), ("s.1", .proj ``S 0 s), ("s.a", mkApp (mkConst ``S.a) s), ("n = n", eq n n), ("n = v", eq n v),
      ("v = 3", eq v (mkNatLit 3)), ("fun x => n", .lam `x (mkConst ``Nat) n .default), ("∀ x : p, p", .forallE `x p p .default), ("(fun x => x) n", .app (.lam `x (mkConst ``Nat) (.bvar 0) .default) n)] do
    try_ s!"whnf {what}" (do out (← whnf e))
    try_ s!"whnfR {what}" (do out (← whnfR e))
    try_ s!"whnfCore {what}" (do out (← whnfCore e))
    try_ s!"inferType {what}" (do out (← inferType e))
    try_ s!"isProp {what}" (do return toString (← isProp e))
    try_ s!"isProof {what}" (do return toString (← isProof e))
    try_ s!"isType {what}" (do return toString (← isType e))
    try_ s!"unfoldDefinition? {what}" (do match ← unfoldDefinition? e with | some e => out e | none => return "none")
    try_ s!"reduce {what}" (do out (← reduce e))
    try_ s!"isDefEq itself {what}" (do return toString (← isDefEq e e))
    try_ s!"isDefEq mdata {what}" (do return toString (← isDefEq (.mdata {} e) e))
    try_ s!"isDefEq mvar {what}" (do let m ← mkFreshExprMVar none; return toString (← isDefEq m e))
    try_ s!"isDefEq typed mvar {what}" (do let m ← mkFreshExprMVar (some (mkConst ``Nat)); return toString (← isDefEq m e))
    try_ s!"isDefEq n {what}" (do return toString (← isDefEq n e))
    try_ s!"isDefEq 3 {what}" (do return toString (← isDefEq (mkNatLit 3) e))
    try_ s!"simp {what}" (do let (r, _) ← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])) (simprocs := #[← Simp.getSimprocs]); out r.expr)
    try_ s!"dsimp {what}" (do let (r, _) ← dsimp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])) (simprocs := #[← Simp.getSimprocs]); out r)
    try_ s!"synth Decidable {what}" (do match ← synthInstance? (mkApp (mkConst ``Decidable) e) with | some e => out e | none => return "none")
    try_ s!"synth Inhabited {what}" (do match ← synthInstance? (mkApp (mkConst ``Inhabited [1]) e) with | some e => out e | none => return "none")
    try_ s!"instantiateMVars {what}" (out e)
    try_ s!"mkLambdaFVars {what}" (do out (← mkLambdaFVars #[n] e))
    try_ s!"check {what}" (do check e; return "ok")
    try_ s!"ppExpr {what}" (do return toString (← ppExpr e))
  try_ "h : p" (do out (← inferType h))

open Elab Command in
/-- `c`'s messages, their numbers blurred. -/
elab "#blurred " c:command : command => do
  let before ← modifyGet fun s => (s.messages, { s with messages := {} })
  elabCommand c
  let after ← modifyGet fun s => (s.messages, { s with messages := before })
  for m in after.toList do
    let s := (← m.data.toString).toList.filter fun c => !c.isDigit
    logInfo (String.ofList s)

set_option Elab.async false in
#blurred example : ∀ (σs : List Type) (P Q : Pr σs), P = Q → Q = P := by intros; bv_normalize
