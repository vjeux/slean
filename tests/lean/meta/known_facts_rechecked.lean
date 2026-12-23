/-!
spec 027 FR43: what the engine knows of reductions, types and functions' arguments from an earlier
question holds for the next. A file elaborated in a child process with `SLEAN_DEBUG=recheck` works each
such fact out again, from nothing, when it's used; another answer ends that process. The file asks the same
terms under several transparencies, inside and outside of instance search, with and without what's exported
in view, with `zeta` and `proj` on and off, and before and after an attribute or an option changed.
-/

def dir : System.FilePath := "known_facts_rechecked_dir"

def src : String := "module
import Lean
open Lean Meta
public section
class Shape (α : Type) where
  size : Nat
  half : size % 2 = 0
instance : Shape Nat := ⟨8, rfl⟩
instance [Shape α] [Shape β] : Shape (α × β) := ⟨Shape.size α + Shape.size β, by
  have := Shape.half (α := α); have := Shape.half (α := β); omega⟩
abbrev Pair (α : Type) := α × α
@[expose] def Twice (α : Type) := α × α
def Hidden (α : Type) := α × α
instance [Shape α] : Shape (Twice α) := inferInstanceAs (Shape (α × α))
structure Point (α : Type) where
  x : α
  y : α
deriving DecidableEq, Repr
@[expose] def Point.flip (p : Point α) : Point α := ⟨p.y, p.x⟩
theorem twice_flipped (p : Point α) : p.flip.flip = p := rfl
@[irreducible] def secret : Nat := 5
def shown : Nat := secret + 1
example : Shape.size (Pair Nat × Twice Nat) = 32 := rfl
example : Shape.size (Pair Nat × Twice Nat) = 32 := by decide
example : (Point.mk 1 2).flip.x + shown = shown + 2 := by simp [Point.flip, Nat.add_comm]
example (p q : Point Nat) (h : p.flip = q.flip) : p = q := by
  have := congrArg Point.flip h
  simpa [twice_flipped] using this
example (f : Nat → Nat) (h : ∀ x, f x = x) : f (Shape.size Nat) = 8 := by rw [h]; rfl
end
run_meta do
  let terms ← #[``shown, ``secret, ``Twice, ``Hidden, ``Pair, ``twice_flipped, ``Shape.size, ``instShapeNat].mapM (mkConstWithLevelParams ·)
  let pair := mkApp (mkConst ``Pair) (mkConst ``Nat)
  let twice := mkApp (mkConst ``Twice) (mkConst ``Nat)
  let hidden := mkApp (mkConst ``Hidden) (mkConst ``Nat)
  let sizes ← #[pair, twice, mkConst ``Nat].mapM fun t => mkAppOptM ``Shape.size #[some t, none]
  let ask : MetaM Unit := do
    let mut out := #[]
    for e in terms ++ #[pair, twice, hidden] ++ sizes do
      out := out.push m!\"{← whnf e} : {← inferType e} ({(← getFunInfo e).paramInfo.size})\"
    logInfo m!\"{out}\"
  for t in [TransparencyMode.all, .default, .instances, .reducible] do
    withTransparency t do
      ask; withInTypeClassResolution ask; withoutExporting ask; withExporting ask; ask
  withConfig (fun c => { c with proj := .no, zeta := false, iota := false }) ask
  setReducibilityStatus ``Twice .reducible
  withReducible do ask; ask
  withOptions (·.set `smartUnfolding false) ask
  ask
"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Facts.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "recheck")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}{out.stderr}"
