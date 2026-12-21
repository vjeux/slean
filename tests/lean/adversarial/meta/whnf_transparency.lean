import Lean
/-!
Adversarial meta test (spec 006 FR16, spec 027 FR1): `whnf` and its relatives. Each term is reduced by
`whnf` at every transparency, by `whnfCore`, `unfoldDefinition?`, `reduceMatcher`,
`Meta.reduceNat?`, `reduceBinNatOp`'s callers and `Meta.reduce`, and every result prints. The terms
exercise smart unfolding (a structural recursion unfolds only if it then reaches a constructor),
matchers on literals, stuck discriminants, projections of instances and of structure literals,
eta, `let`/`have`, `mdata`, natural-number literals past a word, strings, and definitions that are
reducible, irreducible, opaque, by well-founded recursion, or instances.
-/
open Lean Meta Elab Command Term

/-- `reduceMatcher?`'s answer, the alternatives' variables it leaves in a stuck term named `alt`: the
numbers in their names are no part of the answer. -/
def kind (r : ReduceMatcherResult) : MetaM MessageData := do
  let lctx ← getLCtx
  let name (e : Expr) : Expr := e.replace fun | .fvar id => if lctx.contains id then none else some (.const `alt []) | _ => none
  return match r with
    | .reduced e => m!"reduced {e}" | .stuck e => m!"stuck at {name e}" | .notMatcher => "not a matcher" | .partialApp => "partial application"

elab "#whnf_table " ts:term,+ : command => runTermElabM fun _ => do
  let mut out := #[]
  for t in ts.getElems do
    let e ← withoutErrToSorry (elabTerm t none)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let attempt (k : MetaM MessageData) : MetaM MessageData := withNewMCtxDepth do
      try withOptions (fun o => o.setBool `pp.proofs true) (do addMessageContextFull (← k)) catch _ => pure "exception"
    let mut line := m!"{e}"
    let mut last := ""
    for (name, mode) in [("none", TransparencyMode.none), ("reducible", .reducible), ("instances", .instances), ("default", .default), ("all", .all)] do
      let r ← attempt (withTransparency mode (do return m!"{← whnf e}"))
      let s ← r.toString
      line := line ++ if s == last then m!"\n  {name}: same" else m!"\n  {name}: {r}"
      last := s
    line := line ++ m!"\n  core: {← attempt (do return m!"{← whnfCore e}")}"
    line := line ++ m!"\n  unfold: {← attempt (do return match ← unfoldDefinition? e with | some e => m!"{e}" | none => "no")}"
    line := line ++ m!"\n  matcher: {← attempt (do kind (← reduceMatcher? e))}"
    line := line ++ m!"\n  nat: {← attempt (do return match ← Meta.reduceNat? e with | some e => m!"{e}" | none => "no")}"
    line := line ++ m!"\n  reduce: {← attempt (do return m!"{← Meta.reduce e (skipTypes := false)}")}"
    out := out.push line
  logInfo (.joinSep out.toList "\n")

section
variable (n m : Nat) (xs : List Nat) (o : Option Nat) (b : Bool) (p : Nat × Nat) (f : Nat → Nat) (h : n = m)

/-! Structural recursion: smart unfolding. -/
def len : List α → Nat | [] => 0 | _ :: xs => len xs + 1
def addR : Nat → Nat → Nat | n, 0 => n | n, m + 1 => (addR n m).succ
def two : Nat → Nat | 0 => 1 | 1 => 2 | n + 2 => two n + two (n + 1)
#whnf_table len [1, 2], len xs, len (1 :: xs), addR n 3, addR n m, addR n (m + 2), two 1, two n, two (n + 2), two (n + 1)

/-! Matchers. -/
def lits (n : Nat) (s : String) (c : Char) : Nat := match n, s, c with | 3, "x", 'a' => 1 | 18446744073709551616, _, _ => 2 | _, "", _ => 3 | _, _, _ => 4
@[reducible] def viaReducible (o : Option Nat) : Nat := match o with | some x => x | none => 7
@[irreducible] def viaIrreducible (o : Option Nat) : Nat := match o with | some x => x | none => 7
#whnf_table lits 3 "x" 'a', lits 3 "" 'a', lits 18446744073709551616 "q" 'b', lits n "" 'a', viaReducible (some 5), viaReducible o, viaIrreducible (some 5),
  (match (n + 1, o) with | (0, _) => 0 | (k + 1, none) => k | (k + 1, some x) => k + x), (match (5 : Nat) with | 0 => 1 | n + 1 => n)

/-! Projections, structure literals, instances, eta. -/
structure Pt where
  x : Nat
  y : Nat := x + 1
@[reducible] def pt : Pt := { x := 3 }
def ptD : Pt := { x := 3 }
instance : Add Pt := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
#whnf_table (pt).y, (ptD).y, (p.1, p.2).2, (pt + ptD).x, (pt + ptD), Prod.fst p, (fun x => f x), (fun x => (fun y => f y) x), Pt.mk (pt).x (pt).y, { ptD with x := n }

/-! `let`, `have`, metadata, applications of lambdas. -/
#whnf_table (let x := n + 1; x + x), (have x := 5; x), (let g := fun x => x + 1; g 3), ((fun x y => x + y) n), ((fun (x : Nat) => (x, x)) 5).2, (id (id n)), (show Nat from 5), (fun (x : Nat) => x) 3

/-! Numbers, strings, characters, machine integers. -/
#whnf_table (2 ^ 70 : Nat), (2 ^ 64 + 1) % 2 ^ 64, 10 / 0, 5 - 7, Nat.succ 5, Nat.succ n, n + 2, n + 0, (18446744073709551615).succ, Nat.gcd 12 18, (3 : Fin 5), (7 : Fin 5).val,
  ((300 : Nat).toUInt8), "ab".length, ("a" ++ "b"), 'a'.toNat, (-3 : Int), (3 - 5 : Int), (5#8 + 255#8), Nat.lt 3 5, decide (3 < 5), (2 : Nat) = 3, Nat.ble 3 5

/-! Not unfolded: well-founded, opaque, stuck, and propositions. -/
def wf (n : Nat) : Nat := if h : n = 0 then 0 else wf (n / 2) + 1
opaque opq : Nat := 5
def viaOpq := opq + 1
#whnf_table wf 8, opq, viaOpq, (h ▸ rfl : n = n), if n = m then 1 else 2, if (3 : Nat) = 3 then 1 else 2, (Classical.choice ⟨n⟩ : Nat), Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 1) n,
  Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 1) 3, cond b n n, cond true n m, ¬ (n = m), n ≠ m, n > m, Not True, (∀ _ : Nat, True), ∃ x, x = n
end
