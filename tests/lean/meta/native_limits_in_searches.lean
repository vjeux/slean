import Lean
/-! A limit met in a type class search (spec 027 FR48, spec 023 FR39): Lean's `SynthInstance.main`
turns the runtime exception into an ordinary "failed to synthesize …" error, which `first`, `try` and
`catch` do catch, also where the search is one a unification, `simp` or `rw` asks inside another; each
search counts its heartbeats from its own start. -/

open Lean Meta Elab

-- `A 0` needs `A 1`, `A 2`, …: heartbeats. `K r300` is `K 0` after 300 unfoldings, one in the other.
class A (n : Nat) where x : Nat
instance [A (n + 1)] : A n := ⟨A.x (n + 1)⟩
run_meta
  for i in [0:301] do
    let value := if i = 0 then mkNatLit 0 else mkConst (.mkSimple s!"r{i - 1}")
    let name := .mkSimple s!"r{i}"
    addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }
    setReducibleAttribute name
class K (n : Nat) where x : Nat
instance : K 0 := ⟨0⟩
class B (α : Type) where y : Nat
instance [A 0] : B Unit := ⟨0⟩
class C (α : Type) where y : Nat
instance [K r300] : C Unit := ⟨0⟩
opaque f : Nat → Nat
axiom f_A [A 0] (x : Nat) : f x = x
axiom f_B [B Unit] (x : Nat) : f x = x
axiom f_K [K r300] (x : Nat) : f x = x
axiom f_C [C Unit] (x : Nat) : f x = x

/-- What stopped `x`: which limit, whether as a failed search, whether a runtime exception, and
whether an ordinary `catch` sees it. Where in the search the limit was met is the count's. -/
def ask (what : String) (x : MetaM Unit) : MetaM Unit := do
  let caught ← tryCatchRuntimeEx (try x; pure "answers" catch _ => pure "caught") fun _ => pure "not caught"
  let how ← tryCatchRuntimeEx (do x; return "answers") fun ex => do
    let s ← ex.toMessageData.toString
    let limit := ["maximum recursion depth", "synthInstance.maxHeartbeats", "set_option maxHeartbeats"].filter (s.contains ·)
    return s!"{limit}, failed to synthesize: {s.startsWith "failed to synthesize"}, runtime: {ex.isRuntime}"
  logInfo m!"{what}: {caught}; {how}"

/-- The search for the class `cls` of `Unit`, asked by what asks one. -/
def searches (cls y ax : Name) : MetaM Unit := do
  let nat := mkConst ``Nat
  let unit := mkConst ``Unit
  let t := mkApp (mkConst cls) unit
  let y m := mkApp2 (mkConst y) unit m
  let inst := mkFreshExprMVar (some t) .synthetic
  withLocalDeclD `x nat fun x => do
    ask "synthInstance" do discard <| synthInstance? t
    ask "trySynthInstance" do discard <| trySynthInstance t
    ask "isDefEq" do discard <| isDefEq (y (← inst)) (← mkAdd x x)
    ask "whnf" do discard <| whnf (y (← inst))
    ask "whnfR" do discard <| whnfR (y (← inst))
    ask "inferType" do discard <| inferType (y (← inst))
    ask "simp" do
      let thms ← ({} : SimpTheorems).addConst ax
      discard <| Meta.simp (mkApp (mkConst ``f) x) (← Simp.mkContext (simpTheorems := #[thms]))
    ask "rw" do
      let g ← mkFreshExprMVar (← mkEq (mkApp (mkConst ``f) x) x)
      discard <| g.mvarId!.rewrite (← g.mvarId!.getType) (mkConst ax)

set_option synthInstance.maxHeartbeats 200 in
run_meta searches ``B ``B.y ``f_B
set_option maxRecDepth 100 in
run_meta searches ``C ``C.y ``f_C
set_option maxRecDepth 4096 in
run_meta searches ``C ``C.y ``f_C

/-! The errors themselves. -/

set_option maxRecDepth 60
#synth K r300
#synth C Unit
example (x : Nat) : f x = x := by simp [f_K]
example (x : Nat) : f x = x := by first | simp [f_K] | sorry
example (x : Nat) : f x = x := by rw [f_C]
example (x : Nat) : f x = x := by first | rw [f_C] | sorry
example (x : Nat) : f x = x := by exact f_C x
example (x : Nat) : f x = x := by first | exact f_C x | sorry
example (x : Nat) : f x = x := by apply f_C
example (x : Nat) : f x = x := by try exact f_C x
example : C.y Unit = 3 := by rfl
#eval C.y Unit
