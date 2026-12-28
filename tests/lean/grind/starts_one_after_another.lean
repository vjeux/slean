import Lean
/-!
spec 027 FR75: `grind` goes on from where the last one with the same hypotheses stood. Each theorem here has several goals with
the same hypotheses, or with nearly the same: one more, one less, another type under the same name, another value, another order,
other parameters; or something that `grind` reads is another one from some goal on: an attribute, an instance, an option. What's
printed is what the tactics said, how many names they took, and each proof with every constant that it left. (The proof that it's
right is `proofs/KeptStart.lean`; slean-cli's `grind_starts` sees that slean takes some of these over.)
-/
open Lean Meta Elab Command Tactic
set_option Elab.async false
set_option linter.all false
set_option pp.proofs true

/-- What Lean says of the command, how many names it took, and what it leaves. -/
elab "asked " t:command : command => do
  let before ← get
  let had := before.messages
  set { before with messages := {} }
  elabCommand t
  let after ← get
  let said ← after.messages.toList.mapM (·.data.toString)
  modify ({ · with messages := had })
  let made : Array (Name × ConstantInfo) := after.env.constants.map₂.foldl (init := #[]) fun all name c =>
    if before.env.contains name then all else all.push (name, c)
  IO.println s!"{after.ngen.idx - before.ngen.idx} names, {after.nextMacroScope - before.nextMacroScope} scopes: {said}"
  for (name, c) in made.qsort (·.1.lt ·.1) do
    let value := c.value? (allowOpaque := true)
    let says ← liftTermElabM <| value.mapM fun v => (Meta.ppExpr v : MetaM Format)
    IO.println s!"  {name} : {← liftTermElabM <| ppExpr c.type} :=\n    {says} {(c.type.hash, value.map (·.hash))}"

/-- `t` on the first goal, with `Meta`'s and `Core`'s caches empty, as they are after a declaration was added: slean keeps a start only
then, and only while a loop over goals has more to come (`all_goals`). What `t` doesn't close is closed by an axiom. -/
elab "one " t:tactic : tactic => do
  let g ← getMainGoal
  modifyThe Meta.State ({ · with cache := {} })
  modifyThe Core.State ({ · with cache := {} })
  let s ← saveState
  tryCatchRuntimeEx (do evalTactic t; done) fun ex => do
    s.restore
    logInfo m!"{← g.getTag}: {((← ex.toMessageData.toString).splitOn "\n").head!}"
    admitGoal g
macro "each " t:tactic : tactic => `(tactic| all_goals one $t)
/-- `t` on the first goal, in the context that `change` makes, with nothing of what it does left but how it ended. -/
def apart (t : Syntax) (change : Core.Context → Core.Context) : TacticM String := do
  let work : MetaM Unit := (discard <| Tactic.run (← getMainGoal) (evalTactic t)).run'
  let work : CoreM Unit := work.run' (← readThe Meta.Context) { ← getThe Meta.State with cache := {} }
  let state := { ← getThe Core.State with cache := {} }
  match ← (work.run (change (← readThe Core.Context)) state).toBaseIO with
  | .ok _ => return "came to its end"
  | .error ex => return s!"broke off: {ex.isInterrupt}, {ex.isMaxHeartbeat}, {ex.isMaxRecDepth}"

def f (n : Nat) : Nat := if n < 5 then n + 1 else 2 * n
opaque g : Nat → Nat
opaque P : Nat → Prop
axiom P_g : ∀ n, P n → P (g n)
axiom g_g : ∀ n, g (g n) = g n

section
variable (p q r : Prop) (a b c d : Nat) (x y z : List Nat) (i j k : Int)

-- The very same hypotheses.
asked theorem same1 (h1 : a = b) (h2 : b = c) (h3 : p ∧ q) (h4 : q → r) : a = c ∧ r ∧ g a = g c ∧ q ∧ (c = a ∨ p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; each grind
asked theorem same2 (h1 : x ++ y = z) (h2 : z.length = a) (h3 : y = []) : x = z ∧ x.length = a ∧ (x ++ y).length = a ∧ z = x := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
asked theorem same3 (h1 : i < j) (h2 : j < k) (h3 : 0 < i) : i < k ∧ 0 < k ∧ i + 1 < k ∧ i * j < i * k ∧ k ≠ i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; each grind
asked theorem same4 (h1 : P a) (h2 : g a = b) : P b ∧ P (g b) ∧ g b = b ∧ P (g (g a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind [P_g, g_g]
asked theorem same5 (h1 : f a = b) (h2 : a < 5 ∨ p) (h3 : ¬ p) : b = a + 1 ∧ b ≤ 5 ∧ f a = f a + 0 ∧ a + 1 = f a := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind [f]
asked theorem same6 (s : Nat × Bool) (o : Option Nat) (h1 : s.1 = a) (h2 : o = some b) (h3 : s.2 = true) :
    s = (a, true) ∧ o.isSome = true ∧ o ≠ none ∧ s.2 ≠ false := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
asked theorem same7 (h : ∀ x y : Nat, x + y = a → g x = g y) (h1 : b + c = a) (h2 : ∃ n, g n = b ∧ n < c) :
    g b = g c ∧ g c = g b ∧ (∃ n, g n = b) ∧ c ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
asked theorem same8 (h1 : ∃ n, x = List.replicate n a) (h2 : (fun n => n + a) = g) (h3 : x ≠ []) :
    g b = b + a ∧ g 0 = a ∧ (∃ n, x = List.replicate n a) ∧ x ≠ [] ∧ g a = a + a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; each grind
-- Some fail: what they show is what the start left.
asked theorem fails1 (h1 : a = b) (h2 : p ∨ q) (h3 : p → a = c) : b = b + 0 ∧ b = a ∧ b = c ∧ p ∧ (q ∨ a = c) ∧ q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
-- Hypotheses that contradict one another: the start already closes the goal.
asked theorem closed1 (h1 : a = b) (h2 : a ≠ b) : a = 0 ∧ b = 0 ∧ p ∧ q := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
-- One more hypothesis, one less, and the first ones again.
asked theorem nearly1 (h1 : a = b) (h2 : b = c) : a = c ∧ c = a ∧ g a = g b ∧ g c = g a ∧ b = a ∧ c = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_3 => clear h2; each grind
  case refine_4 => have h3 : g a = g c := by grind
                   each grind
  all_goals each grind
-- Other hypotheses under the same names, and the same ones under other names or in another order.
asked theorem nearly2 : (a = b → b = c → a = c) ∧ (a = b → c = b → a = c) ∧ (a = b → b = c → c = a) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2
  each grind
asked theorem nearly3 : (let n := 3; n = a → a < 4) ∧ (let n := 4; n = a → a < 5) := by
  constructor <;> intro n h
  each grind
asked theorem nearly4 : (∀ n : Nat, n = a → P a → P n) ∧ (∀ n : Nat, a = n → P a → P n) ∧ (∀ n : Int, n = a → P a → n = a) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro n h h'
  each grind
asked theorem nearly5 : (p → q → a = b → p ∧ q) ∧ (p → q → a = b → b = a) ∧ (a = b → p → q → b = a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2 h3; each grind
  · intro h h' h''; each grind
  · intro h h' h''; each grind
-- Under other parameters.
asked theorem params1 (h1 : P a) (h2 : f a = b) : P (g a) ∧ P (g (g a)) ∧ (a < 5 → b = a + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> first | (grind; done; fail) | grind | grind only [P_g] | grind [f]
asked theorem params2 (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c ∧ a ≤ c + 1 ∧ a ≤ c + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> first | (grind -ring; fail) | (grind (splits := 0) (ematch := 0); fail) | (grind -cutsat; fail) | grind
-- Instances, and what they are of.
asked theorem insts1 {α : Type} [DecidableEq α] [Inhabited α] (u v : α) (h1 : u = v) (h2 : u ≠ default) :
    v ≠ default ∧ (if u = v then 1 else 2) = 1 ∧ v = u ∧ (if v = u then 1 else 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
asked theorem insts2 {α : Type} [Lean.Grind.CommRing α] (u v : α) (h1 : u * v = 1) (h2 : u + v = 0) :
    v * u = 1 ∧ u * u = - 1 ∧ (u + v) * u = 0 ∧ v * v = - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩; each grind
-- Two `grind`s after one another at each goal, with what the first one found among the hypotheses of the second.
asked theorem two1 (h1 : a = b) (h2 : g b = c) : g a = c ∧ g (g a) = g c ∧ c = g a := by
  refine ⟨?_, ?_, ?_⟩ <;> (have h3 : g a = g b := by each grind) <;> each grind
-- A start that breaks off, at the recursion's depth or for its heartbeats: the next goal has nothing of it.
/-- `g (g (… a))`, `n` times. -/
macro "deep " n:num a:term:max : term => do
  let mut t : Term := a
  for _ in [0:n.getNat] do t ← `(g $t)
  return t
/-- `t` with as many thousand heartbeats as `n`, and then without that limit. -/
elab "within " n:num t:tactic : tactic => do
  let now ← IO.getNumHeartbeats
  logInfo (← apart t ({ · with maxHeartbeats := n.getNat * 1000, initHeartbeats := now }))
  evalTactic t
/-- The first goal's number, which its name ends with. -/
def goalsNumber : TacticM Nat := do
  return (((← (← getMainGoal).getTag).toString.splitOn "_").getLast!.toNat?).getD 0
/-- `t` on each goal, but `u` on those with these numbers. -/
syntax "each " tactic " at " num,* " : " tactic : tactic
elab "if_at " is:num,* " : " u:tactic " else " t:tactic : tactic => do
  let n ← goalsNumber
  evalTactic (if is.getElems.any (·.getNat == n) then u else t)
macro_rules
  | `(tactic| each $t at $is,* : $u) => `(tactic| all_goals if_at $is,* : one $u else one $t)
asked theorem breaks1 (h1 : a = b) (h2 : b = c) (h3 : p ∧ q) (h4 : deep 60 a = d) :
    a = c ∧ p ∧ g a = g c ∧ q ∧ c = a ∧ g b = g a ∧ c = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  each grind at 1, 3, 4 : (set_option maxRecDepth 120 in grind)
asked theorem breaks2 (h1 : a = b) (h2 : b = c) (h3 : p ∧ q) (h4 : deep 60 a = d) : a = c ∧ p ∧ g a = g c ∧ q ∧ c = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; each within 5 grind
-- A state that a program puts back, with the names' numbers: a later start gets the numbers that an earlier one had. (The first goal's
-- two times are in one loop.)
elab "twice " t:tactic : tactic => do
  let s ← saveState
  let ngen ← getNGen
  evalTactic t
  s.restore
  setNGen ngen
  evalTactic t
asked theorem again1 (h1 : a = b) (h2 : b = c) (h3 : p) : (a = c ∧ c = a ∧ p ∧ b = a) ∧ a = c ∧ c = b ∧ p ∧ b = a := by
  constructor <;> twice (refine ⟨?_, ?_, ?_, ?_⟩; each grind)
asked theorem again2 (h1 : ∃ n, g n = a) (h2 : a = b) :
    ((∃ n, g n = b) ∧ b = a ∧ (∃ n, b = g n)) ∧ (∃ n, a = g n) ∧ a = b ∧ (∃ n, g n = b) := by
  constructor <;> twice (refine ⟨?_, ?_, ?_⟩; each grind)
end

-- What `grind` reads is another one from the fourth goal on.
/-- `k`, where the first goal is the fourth one of a `refine`. -/
elab "before4 " k:term : tactic => do
  if (← goalsNumber) == 4 then
    let k ← unsafe Term.evalTerm (TacticM Unit) (← elabTerm (← `(TacticM Unit)) none) k
    k
macro "each " t:tactic " but " k:term : tactic => `(tactic| all_goals (before4 $k; one $t))
asked theorem between1 (a b : Nat) (h : P a) (h' : a = b) : P b ∧ P (g b) ∧ P (b + 0) ∧ P (g a) ∧ P (0 + b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but do Attribute.add ``P_g `grind (← `(attr| grind →))
def f1 (n : Nat) : Nat := n + 1
asked theorem between2 (a : Nat) (h : f1 a = 3) : f1 a = 4 - 1 ∧ a = 2 ∧ f1 a = 6 - 3 ∧ a = 3 - 1 ∧ f1 a = 5 - 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but do Attribute.add ``f1 `grind (← `(attr| grind))
def u (n : Nat) : Nat := n
asked theorem between3 (a b : Nat) (h : u a = b) : b = u a ∧ a = b ∧ u a = b + 0 ∧ b = a ∧ u a = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but do setReducibilityStatus ``u .reducible
axiom g_norm : g 0 = 0 ↔ True
asked theorem between4 (a : Nat) (h : g 0 = 0 → P a) (h' : a = 1) : a = 2 - 1 ∧ P 1 ∧ a = 4 - 3 ∧ P (1 + 0) ∧ a = 3 - 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but do Attribute.add ``g_norm `simp (← `(attr| grind norm))
-- An instance that comes, and one that goes.
class Small (α : Type) where
  zero : α
  only : ∀ a : α, a = zero
axiom T : Type
axiom t : T → T
axiom t0 : T
axiom t_all : ∀ a : T, a = t0
theorem small_t [Small T] (a : T) : t a = Small.zero := Small.only _
grind_pattern small_t => t a
noncomputable def smallT : Small T := ⟨t0, t_all⟩
asked theorem between5 (a b : T) (h : t a = b) : b = t a ∧ t b = t a ∧ t a = b ∧ t a = t b ∧ t (t a) = t b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but addInstance ``smallT .global 1000
attribute [instance] smallT
asked theorem between6 (a b : T) (h : t a = b) : b = t a ∧ t b = t a ∧ t a = b ∧ t a = t b ∧ t (t a) = t b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but Attribute.erase ``smallT `instance
-- An order that `grind` finds lawful from some goal on.
axiom V : Type
axiom V.le : V → V → Prop
noncomputable instance : LE V := ⟨V.le⟩
axiom V.order : Std.IsPreorder V
asked theorem between7 (a b c d : V) (h : a ≤ b) (h' : b ≤ c) (e : c = d) : d = c ∧ a ≤ c ∧ c = d ∧ a ≤ c ∧ a ≤ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but addInstance ``V.order .global 1000
-- Other options, and another name for the same instance.
asked theorem between8 (a b : Nat) (h : a = b) : b = a ∧ a = b + 0 ∧ b = 0 + a ∧ 0 + a = b + 0 ∧ a + 0 = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  each grind but modifyThe Core.State ({ · with ngen := { namePrefix := `other, idx := 7 } })
