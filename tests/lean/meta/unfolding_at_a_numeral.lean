import Lean
/-!
spec 027 FR42: `unfoldDefinition?` where the argument that a structural recursion recurses on is a numeral.

`f`'s `match` can reduce while that argument doesn't, so Lean asks for a constructor there (`isConstructorApp`, which takes a literal
for one: `litToCtor`). Mostly `whnfMatcher` has made a numeral `OfNat.ofNat …` a literal before. Not so where a tactic's own code says
what unfolds (`withCanUnfoldPred`): there it stays as it is, and whether it's a constructor depends on its type.
-/
open Lean Meta Elab Term

inductive N where
  | z
  | s (n : N)
@[reducible] def f : Bool → N → N
  | true, _ => .z
  | false, .z => .z
  | false, .s n => .s (f true n)
@[reducible] def k : Bool → Nat → Nat
  | true, _ => 0
  | false, 0 => 0
  | false, n+1 => k true n + 1
@[reducible] def ki : Bool → Nat → Int → Fin 5 → Nat
  | true, _, _, _ => 0
  | false, 0, _, _ => 0
  | false, n+1, i, j => ki true n i j + 1
@[reducible] def sl : Bool → List Char → Nat
  | true, _ => 0
  | false, [] => 0
  | false, _ :: n => sl true n + 1
inductive W | one (i : Int) (j : Fin 5) (c : Char) (b : BitVec 8) | more (w : W)
@[reducible] def wf : Bool → W → Nat
  | true, _ => 0
  | false, .one .. => 0
  | false, .more w => wf true w + 1
def toN : Nat → N
  | 0 => .z
  | n+1 => .s (toN n)
instance (n : Nat) : OfNat N n := ⟨toN n⟩
instance : Neg N := ⟨id⟩
opaque o : List Char → List Char

def say (x : MetaM MessageData) : MetaM MessageData := do
  try x catch ex => return m!"threw: {ex.toMessageData}"

/-- The term's `whnf`, `unfoldDefinition?` and whether it's `0`, at each transparency, where only the constants `ns` unfold. -/
elab "only " ns:ident* " in " t:term : command => Command.liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ns := ns.map (·.getId)
  lambdaTelescope e fun _ e => do
    let mut all := #[]
    for t in [TransparencyMode.reducible, .instances, .default, .all] do
      let said ← withTransparency t <| withCanUnfoldPred (fun _ info => return ns.contains info.name) do
        return #[← say do return m!"{← whnf e}", ← say do return m!"{(← unfoldDefinition? e).isSome}",
          ← say do return m!"{← isDefEq e (mkNatLit 0)}"]
      all := all ++ said
    logInfo m!"{e}: {all}"

only f in f true 5
only f in f true (-(.s .z))
only f in fun (x : N) => f true (-x)
only f in fun (x : N) => f true x
only f in fun (_ : OfNat N 5) => f true 5
only f toN in f true 5
only f in f false 5
only f in f false (-(.s .z))
only k in k true 5
only k in k true (nat_lit 5)
only k in k false 5
only k in k false 0
only k in fun (n : Nat) => k true n
only k in fun (n : Nat) => k true (n+3)
only k in fun (n : Nat) => k false (n+3)
only k in fun (_ : OfNat Nat 5) => k true 5
only ki in ki true 5 (-3) 2
only ki in fun (n : Nat) => ki true n 3 7
only sl in sl true "abc".toList
only sl in sl true ['a']
only sl in sl true (o [])
only wf in wf true (.one (-3) 7 'a' 200#8)
only wf in wf true (.more (.one 3 0 'b' 0xff#8))

-- under the usual rules
example : f true 5 = .z := rfl
example : k true 5 = 0 := by with_reducible rfl
example : ki true 5 (-3) 2 = 0 := by with_reducible rfl
example : sl true "abc".toList = 0 := rfl
example : (if k true 5 = 0 then 1 else 2) = 1 := by cbv
