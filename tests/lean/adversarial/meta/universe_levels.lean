import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): universe levels in the unifier. Every ordered pair of
a list of levels, of `max`, `imax`, `+ 1`, parameters and metavariables, by `isLevelDefEq` (its answer, what
the metavariables became, and what was postponed), `Level.normalize`, `isEquiv`, `geq`, `dec`, `getLevel`
and `mkLevelMax'`'s simplifications; then where elaboration meets them: declarations whose universes
are only found at the end, stuck constraints and their messages, `Sort` of a `max`, polymorphic instances,
and universe names in their order.
-/
open Lean Meta Elab Command Term

def u : Level := .param `u
def v : Level := .param `v
def s (l : Level) : Level := .succ l
def z : Level := .zero

/-- Levels over metavariables `a`, `b` (made afresh for each question). -/
def levels (a b : Level) : Array Level := #[z, s z, s (s (s z)), u, v, s u, .max u v, .max v u, .max u (s u), .max (s u) (s v), s (.max u v), .imax u v, .imax v u, .imax u z, .imax z u,
  .imax (s z) u, .imax u (s v), .max z u, .max (.max u v) u, .imax u (.imax v u), .max (s z) u, .max (s (s z)) (s u), a, s a, .max a u, .max a z, .max a b, .imax a u, .imax u a, .max (s a) u,
  .max a (s z), .imax a a, .max a a, s (.max a b), .max (.imax a u) v]

def shown (a b : Level) (l : Level) : MetaM String := do
  let l ← instantiateLevelMVars l
  let l := l.replace fun | .mvar m => some (if .mvar m == a then .param `a else if .mvar m == b then .param `b else .param `«?») | _ => none
  return toString l

run_meta do
  let n := (levels z z).size
  let mut lines := #[]
  for i in [0:n] do
    let mut row := #[]
    for j in [0:n] do
      let cell ← withoutModifyingState do
        let a ← mkFreshLevelMVar; let b ← mkFreshLevelMVar
        let ls := levels a b
        let (l, r) := (ls[i]!, ls[j]!)
        let ok ← try pure (if ← isLevelDefEq l r then "=" else ".") catch _ => pure "!"
        let post := (← getPostponed).size
        let what := if ← hasAssignableLevelMVar (.max a b) then "" else " all"
        let done ← try pure (if ← processPostponed then "" else " no") catch _ => pure " !"
        let asn := (← [("a", a), ("b", b)].filterMapM fun (n, m) => do
          let t ← shown a b m; return if t == n then none else some s!"{n}:={t}")
        return s!"{ok}{if post == 0 then "" else s!"({post} later{done})"}{if asn.isEmpty then "" else " " ++ toString asn}{if (l.hasMVar || r.hasMVar) then what else ""}"
      if cell != "." then row := row.push s!"{j} {cell}"
    let (a, b) := (Level.param `a, Level.param `b)
    lines := lines.push m!"{i} {toString (levels a b)[i]!}: {", ".intercalate row.toList}"
  logInfo (.joinSep lines.toList "\n")

run_meta do
  let ls := levels (.param `a) (.param `b)
  let mut lines := #[]
  for l in ls do
    let dec ← try pure (toString (← decLevel? l)) catch _ => pure "refused"
    lines := lines.push m!"{toString l}: normal {toString l.normalize}, never zero {l.isNeverZero}, always zero {l.isAlwaysZero}, offset {l.getOffset}, depth {l.depth}, one less {dec}, type {toString (← inferType (.sort l))}"
  let geq := ls.map fun a => String.join (ls.map fun b => if a.geq b then "1" else ".").toList
  let equiv := ls.map fun a => String.join (ls.map fun b => if a.isEquiv b then "1" else ".").toList
  logInfo (.joinSep lines.toList "\n")
  logInfo m!"geq\n{"\n".intercalate geq.toList}\nequivalent\n{"\n".intercalate equiv.toList}"
  let made := ls.map fun a => ls.map fun b => toString (mkLevelMax' a b) ++ " " ++ toString (mkLevelIMax' a b)
  logInfo m!"{made.map (·.toList.take 24)}"
  -- What `isDefEq` on sorts and constants does with them.
  for (l, r) in [(Level.max u v, Level.max v u), (.imax u (s v), .max u (s v)), (.max u z, u), (.imax z u, u), (s (.max u v), .max (s u) (s v)), (.imax u v, .max u v), (.imax v v, v)] do
    logInfo m!"{toString l} {toString r}: {← isDefEq (.sort l) (.sort r)} {← isDefEq (.const ``List [l]) (.const ``List [r])} {(← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} (.sort l) (.sort r)))}"

/-! Elaboration. -/

universe w w'
def pairs (α : Type w) (β : Type w') := α × β
#check pairs
def nested (α : Sort _) (f : α → Sort _) := (a : α) → f a
#check nested
def lifts (α : Type w) : Type (max w w') := ULift.{w'} α
#check @lifts
def liftsStuck (α : Type w) : Type (max w w') := ULift α
#check fun (α : Sort _) (β : α → Sort _) => (a : α) ×' β a
def stuck (α : Type _) (β : Type _) : Type (max _ _) := α ⊕ β
#check stuck
example (α : Type (max w w')) (β : Type (max w' w)) (h : α = β) : β = α := h.symm
example (α : Type (max w (w + 1))) (β : Type (w + 1)) (h : α = β) : β = α := h.symm
example (α : Type (max w w')) (β : Type w) (h : α = β) : β = α := h.symm
example : (∀ p : Prop, p → p) := fun _ h => h
#check (∀ α : Type w, α → α)
#check (∀ α : Type w, ∀ p : Prop, p)
#check (Type w → Prop)
#check (Prop → Type w)
#check (∀ α : Sort w, α)
example : Type := ∀ α : Type, α → α
example : Prop := ∀ α : Type 5, ∃ a : α, a = a
structure Mono (α : Type w) (β : α → Type w') where (a : α) (b : β a)
#check @Mono.mk
inductive Poly (α : Sort w) : Sort (max 1 w) | mk (a : α)
#check Poly
inductive PolyBad (α : Sort w) : Sort w | mk (a : α)
inductive Found (α : Type _) (β : Type _) | l (a : α) | r (b : β)
#check Found
inductive PropOnly (α : Sort _) : Prop | mk (a : α)
#check PropOnly
class Poly1 (α : Type w) where x : α
instance [Poly1.{w} α] [Poly1.{w'} β] : Poly1 (α × β) := ⟨(Poly1.x, Poly1.x)⟩
instance [Poly1.{w} α] : Poly1 (ULift.{w'} α) := ⟨⟨Poly1.x⟩⟩
instance : Poly1 Nat := ⟨3⟩
#check (Poly1.x : Nat × ULift.{w} Nat)
#check @instPoly1Prod
def useMax (α : Type w) (β : Type w') (x : ULift.{w'} α × ULift.{w} β) : α := x.1.down
#check useMax.{0, 1}
#check useMax.{1}
#check useMax.{_, 2}
theorem three.{a, b, c} (α : Sort a) (β : Sort b) (γ : Sort c) (f : α → β) (g : β → γ) : (g ∘ f) = fun x => g (f x) := rfl
#check @three
def inferred := fun (α : Type _) (a : α) => a
#check @inferred
example := @inferred.{0} Nat 3
example := @inferred.{1} Type Nat
#synth Inhabited (Type w)
#check (ULift.up 3 : ULift.{w} Nat)
def level_from_body := (ULift.up 3 : ULift.{w'} Nat)
#check level_from_body
def explicitOrder.{q, p} (α : Type p) (β : Type q) := (α, β).1
def missing.{q} (α : Type p) (β : Type q) := α
def unusedLevel.{q, r} (α : Type q) := α
#check @unusedLevel
