import Lean
open Lean Meta

/-! forEachExpr', Trie.foldValuesM and Trie.mapArraysM through their compiled generic entries
(fetched with `evalConst`, applied at MetaM with the dictionaries):
- forEachExpr' visits subterms in order, descends into binders with free variables, caches
  repeated subterms, and stops below a subterm whose callback says `false`;
- foldValuesM visits a trie's values in order;
- mapArraysM maps each node's values (a chain's values are `f #[]`) and drops children that
  become empty nodes;
- both go through 4.37.0's `lazy` and `suffix` nodes, the first of which runs its thunk. -/

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def liftI : NonScalar := unsafe unsafeCast (inferInstance : MonadLiftT MetaM MetaM)
def ctlI : NonScalar := unsafe unsafeCast (inferInstance : MonadControlT MetaM MetaM)

partial def showTrie : DiscrTree.Trie Nat → String
  | .chain k c => s!"chain {format k} ({showTrie c})"
  | .node vs cs => s!"node {vs} [{", ".intercalate (cs.toList.map fun (k, c) => s!"{format k} => {showTrie c}")}]"
  | .lazy t => s!"lazy ({showTrie t.get})"
  | .suffix ks i v => s!"suffix {ks.toList.map format} from {i}: {v}"

#eval show MetaM Unit from do
  let fe ← getFn (Unit → NonScalar → NonScalar → NonScalar → Expr → (Expr → MetaM Bool) → MetaM Unit) ``forEachExpr'
  let nat := mkConst ``Nat
  let two := mkNatLit 2
  let body := mkApp2 (mkConst ``Nat.add) (mkBVar 0) two
  let e := mkForall `x .default nat (mkApp2 (mkConst ``Eq [1]) (mkApp2 (mkConst ``Nat.add) two two) (mkLambda `y .implicit nat body))
  let e := mkApp (mkMData {} e) (mkLet `z nat two (mkProj ``Prod 0 (mkBVar 0)))
  let seen ← IO.mkRef (#[] : Array String)
  fe () mon liftI ctlI e fun s => do
    seen.modify (·.push (toString (← ppExpr s)))
    return !s.isAppOf ``Eq
  IO.println s!"{(← seen.get).toList}"
  let seen2 ← IO.mkRef (#[] : Array String)
  fe () mon liftI ctlI e fun s => do
    seen2.modify (·.push (toString (← ppExpr s)))
    return true
  IO.println s!"{(← seen2.get).size} visits: {(← seen2.get).toList}"
  try fe () mon liftI ctlI e fun _ => throwError "stop"
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"
  -- tries
  let mut d : DiscrTree Nat := {}
  for (k, v) in [(mkApp2 (mkConst ``Nat.add) two two, 1), (mkApp2 (mkConst ``Nat.add) two (mkNatLit 3), 2), (mkApp2 (mkConst ``Nat.add) two two, 3), (two, 4), (mkApp2 (mkConst ``Nat.mul) two two, 5)] do
    d ← d.insert k v
  let fold ← getFn (Unit → Unit → Unit → NonScalar → (List Nat → Nat → MetaM (List Nat)) → List Nat → DiscrTree.Trie Nat → MetaM (List Nat)) ``DiscrTree.Trie.foldValuesM
  let mapA ← getFn (Unit → NonScalar → Unit → Unit → DiscrTree.Trie Nat → (Array Nat → MetaM (Array Nat)) → MetaM (DiscrTree.Trie Nat)) ``DiscrTree.Trie.mapArraysM
  for (k, t) in d.root.toList.toArray.qsort (fun a b => toString (format a.1) < toString (format b.1)) do
    let vs ← fold () () () mon (fun acc v => do pure (v :: acc)) [] t
    IO.println s!"{format k}: {showTrie t} / folded {vs}"
    let t2 ← mapA () mon () () t fun vs => do
      IO.println s!"  f {vs}"
      return vs.filter (· % 2 == 1) |>.map (· * 10)
    IO.println s!"  mapped: {showTrie t2}"
  -- a node that several modules share, and a path that ends in one value, below another node and at the root
  let one : DiscrTree.Trie Nat := .suffix #[.const ``Nat 0, .lit (.natVal 1), .star] 1 7
  let shared : DiscrTree.Trie Nat := .lazy (.mk fun _ => .node #[8, 9] #[(.star, one), (.other, .chain .star one)])
  for t in [one, shared, .node #[1] #[(.star, shared), (.other, one)], .chain .star shared, .suffix #[] 0 3, .suffix #[.star] 4 5] do
    IO.println s!"{showTrie t} / folded {← fold () () () mon (fun acc v => do pure (v :: acc)) [] t}"
    for keep in [0, 1] do
      let t2 ← mapA () mon () () t fun vs => do
        IO.println s!"  f {vs}"
        return vs.filter (· % 2 == keep) |>.map (· * 10)
      IO.println s!"  mapped: {showTrie t2}"
  try discard <| mapA () mon () () shared fun vs => do if vs.contains 7 then throwError "seven" else return vs
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"
  try discard <| fold () () () mon (fun acc v => do if v == 9 then throwError "nine: {acc}" else return v :: acc) [] shared
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"
