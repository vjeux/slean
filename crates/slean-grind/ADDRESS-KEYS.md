# Address-keyed containers in grind and sym

Audit of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind` (161 modules), `src/Lean/Elab/Tactic/Grind`
(29) and `src/Lean/Meta/Sym` (Dec 8). It asks which uses of pointer addresses can change what grind
and sym compute (proof terms, verdicts, messages), so the port knows what it must reproduce.
Paths below are relative to `src/Lean/`.

## Summary

- **No address-dependent iteration reaches a result.** Every container hashed by address is used
  for lookups only, except five debug invariant checks (`grind.debug`). Lookups on a map whose hash
  and equality are both pointer-based give the same answers whatever the addresses. Lean's authors
  keep an insertion-ordered array or list next to each map they traverse.
- **Results do depend on sharing.** `isSameExpr` lookups are only correct because every term grind
  internalizes is hash-consed first. The port must hash-cons at the same points and must never
  rebuild a term that Lean reuses.
- **Iterated maps with structural hashes must be bit-exact.** Their order shows up in proof terms
  (let-binding order) and in failure messages (counterexample models). Derived `Hashable` instances,
  `Std.HashMap` buckets and `PersistentHashMap` tries must all match Lean.
- **grind's e-graph is used outside grind**, by bv_decide's normalizer and by `mvcgen`. That limits
  when its tables can become Rust-native.

With faithful sharing and hashes, grind's proof terms need not differ from Lean's. Kernel-checked
proofs remain the bar, as a safety net.

## Where addresses enter

| Source | Use |
|---|---|
| `Meta/Sym/ExprPtr.lean`: `ExprPtr`, `hashPtrExpr` (`ptrAddrUnsafe e >>> 3`), `isSameExpr` | key of the 66 containers below |
| `Meta/Tactic/Grind/Types.lean:210-220` `CongrTheoremCacheKey` | `congrThms` cache (lookups) |
| `Meta/Tactic/Grind/Types.lean:602-606` `hashRoot` | congruence table hash (root pointers) |
| `Meta/Tactic/Grind/Types.lean:785-800` `PreInstance` | `preInstances` set (lookups) |
| `Meta/Tactic/Grind/EMatchTheoremPtr.lean` | `EMatchTheoremIds` (`EMatchAction.lean:124`: lookups and `size`) |
| `Meta/Sym/AlphaShareCommon.lean:16-30` `hashChild`/`alphaHash` | hash-consing table (lookups) |
| `Meta/Sym/LiftLet.lean:66-80` `EnvPtr` | `valueMap` (lookups) |
| `ptrAddrUnsafe c >>> 2` as a value | `caching` in `Grind/AC/Proof.lean:35`, `Arith/CommRing/Proof.lean:90`, `Arith/Cutsat/Proof.lean:105`, `Arith/Linear/Proof.lean:64`; `CollectDecVars.alreadyVisited` (`Arith/Util.lean:134`) |

## Iterations over address-keyed containers

The only iterations found:
- `Grind/AC/Inv.lean:16`, `Grind/Arith/CommRing/Inv.lean:16`, `Grind/Arith/Cutsat/Inv.lean:76` and
  `Grind/Arith/Linear/Inv.lean:84` (`for ({ expr }, var) in s.varMap`), and `Grind/Inv.lean:130` (the
  congruence table's `toList`). These are invariant checks that run under `grind.debug`. The order
  only decides which failed assertion is reported first, so it matters only if there is a bug.
- `Grind/Split.lean:86`: `split.resolved.foldM` computes an OR of a read-only congruence test,
  stopping at the first `true`. The order doesn't change the result.

Traversals that look address-dependent but aren't:
- Parent sets are a `List` in insertion order (`Types.lean:752`). The note at `Types.lean:725-750`
  says the earlier `TreeSet` made proofs unstable.
- E-nodes are visited through `exprs` (`forEachENode`, `Types.lean:1655`).
- AC and CommRing denotations are traversed through `denoteEntries`.
- linarith's structure ids are traversed through `exprToStructIdEntries`.

## Sharing is part of the semantics

The comment on `isSameExpr` (`Meta/Sym/ExprPtr.lean`) says pointer equality is safe "because we
hashcons all expressions inserted into the E-graph" (`Sym.shareCommon`, `Sym.shareCommonInc`,
`Meta/Sym/SymM.lean:429`/`452`). An `ENodeMap` hit means "this term is internalized", so an extra copy
of a term (a Rust rebuild where Lean reuses the object) turns a hit into a miss and changes the
e-graph.

Rules for the port:
- Call `shareCommon` and `shareCommonInc` exactly where Lean does.
- Return the same object where Lean returns its argument unchanged.
- Treat `isSameExpr` as pointer equality, never as structural equality.

The address-keyed caches (Sym's `inferType`, `getLevel`, `congrInfo`, `defEqI`, `maxFVar`, and the
simp and dsimp caches) store results of pure computations. A sharing difference changes their hit
rate, and so the heartbeats, but not the values.

## Addresses as cache keys

`caching c k` caches the proof of constraint `c` under `c`'s address for one `ProofM` run. All 11 call
sites pass justification-DAG nodes (`EqCnstr`, `LeCnstr`, `DvdCnstr`, `DiseqCnstr`, `IneqCnstr`,
`CooperSplit`, or the constraints stored inside them). These stay reachable from the proof's root
for the whole run, so no address is freed and reused while the cache lives.
`CollectDecVars.alreadyVisited` has the same property.

The port keys these caches by a node identity with the same lifetime (the `Rc`/object pointer of a
live node), never by an address that can be reused.

## Iterated maps with structural hashes

Here the order is deterministic, but it follows the exact hash values and container internals:

| Site | What the order reaches |
|---|---|
| `mkLetOfMap` (`Grind/ProofUtil.lean`), called from the `Proof.lean` files of AC, CommRing, Cutsat and Linear over `Std.HashMap` keyed by `Seq`, `Poly`, `Mon`, `Expr` | let-binding order in the proof term |
| `Grind/Arith/ModelUtil.lean:84/116/124`, `Grind/PP.lean:210`, `Grind/Arith/Linear/PP.lean:19` (`Std.HashMap Expr Rat`) | order of the counterexample model in failure messages |
| `Grind/EMatchDiagnostics.lean:54/82` (`Std.HashMap EMatchDiagNode`, derived hash of `Origin` and `Expr`) | order of equal-cost entries in the e-matching diagnostics messages (`mergeSort` is stable) |
| `Grind/Main.lean:230-304`, `Elab/Tactic/Grind/Lint.lean:99/104` (maps keyed by `Origin` or `Name`) | order in counters, statistics and lint output, where it isn't sorted afterwards |
| `Grind/Arith/Cutsat/ReorderVars.lean:117` (`PHashMap Poly FVarId`) | nothing: it rebuilds a map |

So the port needs:
- derived `Hashable` instances emitted bit for bit (mixHash chains over the fields), next to the
  cached `Expr.hash` and `Name.hash`;
- `Std.HashMap`'s bucket order, `insert` at the bucket head and expansion threshold;
- `PersistentHashMap`'s trie layout and iteration order.

`slean_leanobj::containers` already reproduces the last two.

## Users of grind's e-graph outside grind

- `Meta/Tactic/BVDecide/Normalize/Basic.lean` and `CollectHyps.lean` run `Grind.GoalM` and call
  `getENode`, `getEqc`, `getExprs`, `mkEqProof`, `mkEqTrueProof` and `mkEqFalseProof`.
- `Elab/Tactic/VCGen/*` (`mvcgen`) stores `Grind.Goal` values (`Context.lean:191`,
  `Driver.lean:122`) and calls `mkGoalCore`, `processHypotheses` and `inconsistent`.
- `Init/Sym/Simp/SimprocDSL.lean` documents a grind discharger (`Grind.Goal.mkSymSimpDischarger`).
- Mathlib (lean-bench's checkout) uses none of grind's or sym's internals.

So Rust-native e-graph tables need:
- `Goal` to stay a Lean object, because `mvcgen` stores goals and case splits copy them.
- Its e-graph fields to be read by field position only from grind's own modules. The design's IR
  field scan has to confirm this.
- bv_decide's normalizer and `mvcgen` to keep reaching the e-graph through grind's API functions,
  which are ported.
- Persistent tables. A case split forks goals that share one e-graph. Lean gets this from
  `PHashMap`; a Rust table needs copy-on-write or persistent maps.

## Inventory

The 66 containers keyed by `ExprPtr`. Only the five `grind.debug` checks above iterate any of them.

| File | Containers |
|---|---|
| `Meta/Tactic/Grind/Types.lean` | `lawfulEqCmpMap` 292, `reflCmpMap` 297, `anchors` 301, `ENodeMap` 591 (`enodeMap` 1024), `ParentMap` 765 (`parents` 1026), `delayedThmInsts` 886, `split.resolved` 955, `map` 992, `injective.fns` 1010, `extThms` 1057; congruence table 1027 (hash through `hashRoot`) |
| `Meta/Tactic/Grind/AC/Types.lean` | `varMap` 94, `denote` 96, `opIdOf` 122, `exprToOpIds` 126 |
| `Meta/Tactic/Grind/Arith/CommRing/Types.lean` | `denote` 158 and 178, `varMap` 165 and 176, `exprToRingId` 232, `exprToSemiringId` 239, `exprToNCRingId` 243, `exprToNCSemiringId` 247 |
| `Meta/Tactic/Grind/Arith/Cutsat/Types.lean` | `varMap` 254, `varsHistory` 261, `natToIntMap` 267, `natDef` 273 |
| `Meta/Tactic/Grind/Arith/Linear/Types.lean` | `varMap` 183, `termMap` 271, `typeIdOf` 283, `exprToStructId` 285, `forbiddenNatModules` 293, `natTypeIdOf` 301, `exprToNatStructId` 303 |
| `Meta/Tactic/Grind/Arith/Linear/OfNatModule.lean` | `varMap` 146 |
| `Meta/Tactic/Grind/Order/Types.lean` | `nodeMap` 79, `cnstrs` 81, `typeIdOf` 122, `exprToStructId` 124, `termMap` 130, `termMapInv` 132 |
| `Meta/Tactic/Grind/EMatchAction.lean` | `visited` 46 |
| `Meta/Tactic/Grind/Homomorphism.lean` | `internalized` 28 |
| `Meta/Tactic/Grind/MarkNestedSubsingletons.lean` | the state cache 15 |
| `Meta/Tactic/Grind/Main.lean` | the visited sets 276 |
| `Meta/Sym/SymM.lean` | `maxFVar` 194, `inferType` 204, `getLevel` 208, `congrInfo` 209, `defEqI` 211 (pairs) |
| `Meta/Sym/AlphaShareCommon.lean` | `Cache` 113, `map` 140 |
| `Meta/Sym/Arith/Norm.lean` | `varMap` 113, `invSideConds` 117 |
| `Meta/Sym/Arith/Types.lean` | `typeClassify` 161, `typeOrderClassify` 165 |
| `Meta/Sym/DSimp/DSimpM.lean` | `Cache` 61 |
| `Meta/Sym/Simp/SimpM.lean` | `Cache` 209, `funext` 226 |
| `Meta/Sym/LetToHave.lean` | `visited` 72, `types` 74, `subst` 76, `visitedClosed` 78, `hasDepLetCache` 80 |
| `Meta/Sym/LiftLet.lean` | `cacheClosed` 96, `hasLetCache` 98, `valueMap` 106 (pairs) |
