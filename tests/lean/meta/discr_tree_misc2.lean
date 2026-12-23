import Lean
open Lean Meta Elab Term

/-! DiscrTree.insert, instInhabitedTrie, DiscrTree.format and withInstancesTypeCheckNote through
their compiled entries (fetched with `evalConst`): insertions found again by getMatch, the
default trie, a formatted tree with chains and nodes, and the type-check note appended to an
error for a term that only type-checks at default transparency (none for one that checks at
`.implicit`). -/

def getFn (α : Type) (name : Name) : TermElabM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def beqNat : NonScalar := unsafe unsafeCast (inferInstance : BEq Nat)
def fmtNat : NonScalar := unsafe unsafeCast (inferInstance : ToFormat Nat)
def ctl : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM TermElabM)
def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad TermElabM)

def MyNat := Nat

#eval show TermElabM Unit from do
  let insert' ← getFn (Unit → NonScalar → DiscrTree Nat → Expr → Nat → Bool → MetaM (DiscrTree Nat)) ``DiscrTree.insert
  let inh ← getFn (Unit → Inhabited (DiscrTree.Trie Nat)) ``DiscrTree.instInhabitedTrie
  let format' ← getFn (Unit → NonScalar → DiscrTree Nat → Format) ``DiscrTree.format
  let d : DiscrTree Nat := {}
  let d ← insert' () beqNat d (← mkAppM ``Nat.succ #[mkNatLit 1]) 1 false
  let d ← insert' () beqNat d (← mkAppM ``Nat.succ #[mkNatLit 2]) 2 false
  let d ← insert' () beqNat d (← mkAppM ``Nat.add #[mkNatLit 1, mkNatLit 2]) 3 false
  let d ← insert' () beqNat d (← mkAppM ``Nat.succ #[mkNatLit 1]) 4 false
  let d ← insert' () beqNat d (← mkAppM ``Nat.succ #[mkNatLit 1]) 1 false
  IO.println s!"{(← d.getMatch (← mkAppM ``Nat.succ #[mkNatLit 1])).toList}"
  IO.println s!"{format' () fmtNat d}"
  IO.println s!"{format' () fmtNat {}}"
  let t : DiscrTree.Trie Nat := (inh ()).default
  IO.println s!"{repr (match t with | .node vs cs => (vs.size, cs.size) | .chain .. => (0, 1) | _ => (0, 2))}"
  let withNote ← getFn (Unit → Unit → NonScalar → NonScalar → Expr → TermElabM String → TermElabM String) ``withInstancesTypeCheckNote
  let bad ← withLocalDeclD `x (mkConst ``MyNat) fun x => do
    mkLambdaFVars #[x] (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Nat) x)
  let good ← mkAppM ``Nat.succ #[mkNatLit 0]
  for e in [bad, good] do
    try discard <| withNote () () ctl mon e (throwError "tactic failed")
    catch ex => IO.println s!"{← ex.toMessageData.toString}"
  IO.println (← withNote () () ctl mon bad (return "no error"))
