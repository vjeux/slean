import Lean
/-!
spec 027 FR27: `simp -index` with a theorem for more arguments than the term has (it's a reducible constant for the function applied to them),
a `[congr]` theorem of a name that no constant has, and theorems of an origin without a name.
-/
opaque f : Nat → Nat → Nat
opaque g : Nat → Nat → Nat
axiom fg (x : Nat) : f x = g x
abbrev p := f 1 2
abbrev q (n : Nat) := f n 2
example : p = g 1 2 := by simp -index only [fg]
example : p = g 1 2 := by simp -index only [fg, p]
example : q 1 = g 1 2 := by simp -index only [fg]
example (h : p = 3) : p = 3 := by simp -index [fg, h]
example (h : p = 3) : p = 3 := by simp -index [fg]; exact h
example : p + 0 = p := by simp -index [fg]
example (h : ∀ x, f x = g x) : p = g 1 2 := by simp -index only [h]
example (h : ∀ x, f x = g x) : f 1 2 = g 1 2 := by simp -index only [h]
section
set_option diagnostics true
set_option diagnostics.threshold 0
example (h : ∀ x, f x = g x) : f 1 2 = g 1 2 := by simp -index only [h]
example (h : ∀ x, f (x + 0) = g x) : f 1 2 = g 1 2 := by simp -index only [h]
example (h : ∀ x, f (id x) = g x) : f 1 2 = g 1 2 := by simp -index only [h]
example (h : ∀ x, f (id x) = g x) : f (id 1) 2 = g 1 2 := by simp -index only [h]
theorem t (x : Nat) : x * 0 + x = x := by simp
def two := 2
theorem ft : f two = g two := fg _
example : f 2 2 = g two 2 := by simp -index only [ft]
example (h : f two = g two) : f 2 2 = g two 2 := by simp -index only [h]
abbrev i (n : Nat) := n
example (h : ∀ x, f (i x) = g x) : f (i 1) 2 = g 1 2 := by simp -index only [h]
example (h : f (1 + 1) = g 2) : f 2 2 = g 2 2 := by simp -index only [h]
theorem fs : f (1 + 1) = g 2 := fg _
example : f 2 2 = g 2 2 := by simp -index only [fs]
example : f 2 2 = g 2 2 := by simp only [fs]
example : f 2 2 = g 2 2 := by simp -index only [fs, fg]
end

open Lean Meta
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
-- a `[congr]` theorem of a name that no constant has
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let e := mkApp2 (mkConst ``And) (mkApp3 (mkConst ``Eq [1]) nat x x) (mkConst ``True)
    for name in [`no.such, ``and_congr_right_iff, ``Nat.add, .anonymous] do
      let t : SimpCongrTheorem := { theoremName := name, funName := ``And, hypothesesPos := #[], priority := 1000 }
      let c ← Simp.mkContext (congrTheorems := { lemmas := ({} : SMap Name (List SimpCongrTheorem)).insert ``And [t] })
      say s!"congr {name}" (do let (r, _) ← simp e c; return s!"{r.expr}")
      say s!"congr, dsimp {name}" (do let (r, _) ← dsimp e c; return s!"{r}")
-- a hypothesis's theorem without a name
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) nat x (mkNatLit 2)) fun h => do
    for (what, o) in [("without a name", Origin.fvar ⟨.anonymous⟩), ("its own", .fvar h.fvarId!), ("other", .other .anonymous), ("decl", .decl .anonymous), ("stx", .stx .anonymous .missing)] do
      say s!"add {what}" (do let s ← ({} : SimpTheorems).add o #[] h; return s!"{(← ppExpr h)} {s.lemmaNames.toList.map (·.key)}")
