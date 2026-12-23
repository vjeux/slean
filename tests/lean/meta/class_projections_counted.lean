import Lean
/-!
spec 027 FR56: `diagnostics` counts an unfolding where Lean does (`recordUnfold`): a class projection's at `instances` only
when its instance reduced to a constructor (`unfoldProjInst?`), not when it was tried and given up. Ten applications of
class projections, six transparencies, six questions; for each what it added to the two counters, and what it threw.
-/
open Lean Meta

class C (α : Type) where op : α → α → α
instance reduced : C Nat := ⟨Nat.add⟩
set_option warn.classDefReducibility false in
def semi : C Nat := ⟨Nat.add⟩
@[irreducible] def irr : C Nat := ⟨Nat.add⟩

/-- What `s` counted more than `t`. -/
def counted (s t : Meta.State) : String :=
  let more (a b : PHashMap Name Nat) := (a.toList.filterMap fun (n, k) =>
    let k := k - (b.find? n).getD 0
    if k > 0 then some (n, k) else none).toArray.qsort (fun x y => x.1.toString < y.1.toString)
  s!"{more s.diag.unfoldCounter t.diag.unfoldCounter} {more s.diag.unfoldAxiomCounter t.diag.unfoldAxiomCounter}"

def questions : List (String × (Expr → MetaM Unit)) := [
  ("whnf", fun t => discard <| whnf t), ("whnfCore", fun t => discard <| whnfCore t),
  ("unfoldDefinition?", fun t => discard <| unfoldDefinition? t),
  ("unfoldDefinition? at any", fun t => discard <| unfoldDefinition? t (ignoreTransparency := true)),
  ("isDefEq 1", fun t => discard <| isDefEq t (mkRawNatLit 1)), ("unfoldProjInst?", fun t => discard <| unfoldProjInst? t)]

set_option diagnostics true in
set_option diagnostics.threshold 1000000 in
run_meta do
  let nat := mkConst ``Nat
  let op := mkConst ``C.op
  withLocalDeclD `x nat fun x => withLocalDeclD `α (mkSort 1) fun α =>
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``C) α) fun inst => withLocalDeclD `a α fun a => do
      let add ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) nat nat nat)
      let le (us : List Level) := mkApp4 (mkConst ``LE.le us) nat (mkConst ``instLENat) x x
      for (what, t) in [
          ("a free instance", mkApp4 op α inst a a), ("an instance", mkApp4 op nat (mkConst ``reduced) x x),
          ("a definition", mkApp4 op nat (mkConst ``semi) x x), ("an irreducible one", mkApp4 op nat (mkConst ``irr) x x),
          ("no arguments", mkApp2 op nat (mkConst ``semi)), ("no instance", mkApp op nat), ("alone", op),
          ("HAdd.hAdd", mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat add x x),
          ("LE.le", le [0]), ("LE.le with a level too many", le [0, 0])] do
        for mode in [TransparencyMode.none, .reducible, .instances, .implicit, .default, .all] do
          for (q, k) in questions do
            modify fun s => { s with cache := {} }
            let before ← get
            let threw ← try withTransparency mode (k t); pure "" catch e => pure s!", throws {← e.toMessageData.toString}"
            IO.println s!"{what} | {repr mode} | {q} | {counted (← get) before}{threw}"
