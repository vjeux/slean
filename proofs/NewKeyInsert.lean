/-!
# A key that a map doesn't have, put in without comparing it (spec 027 FR78, spec 006 FR19)

`inferType` looks for a term in `Meta`'s cache of types, works its type out when it isn't there, and puts it in. The cache is a
`PersistentHashMap`. Its `insert` compares the new key with each key that lies where it goes, to find out whether it takes the place of one,
though the search before it has just compared them all. For terms that differ in the names of their binders alone, which all have one hash,
that's a walk through both terms each time.

What has to hold: **where no key of the map is the new one, the map that comes out is the one that `insert` gives** (`same`), entry for
entry, so that everybody who reads it finds the same in the same order.

## The model

`Node` and `Entry` are Lean's. An array of 32 entries is a function of the slot here; the slot that's asked for is below 32. `insert` is
`insertAux`, with `eq k k'` for the comparison of the new key with one that's there, and with fuel for its recursion, of which nothing
depends on how much there is. A node of keys whose hashes agree becomes one of slots when it has `most` keys (4), unless it lies at `deepest`
(7): its keys are put into an empty one, one after the other.

`Node.Apart` says that no two keys in one place are the same: it holds for the empty map, and `insert` keeps it (`same`).

## What's taken for granted

- The key isn't there when it's put in: the search didn't find it, and what's asked for in between is about parts of the term and about their
  types. (Would it be there after all, the map had it twice, with one type.)

| here | in the code | as read |
|---|---|---|
| `insert` | `engines/slean-rt/src/containers/phash_map.rs` `insert_aux` | `8817cc13` |
| `put` | `engines/slean-rt/src/containers/phash_map.rs` `insert_at_collision` | `4c6dc97a` |
-/

namespace NewKeyInsert

mutual
/-- `PersistentHashMap.Node` -/
inductive Node (K V : Type) where
  | collision (ps : List (K × V))
  | entries (es : Nat → Entry K V)

/-- `PersistentHashMap.Entry` -/
inductive Entry (K V : Type) where
  | null
  | entry (k : K) (v : V)
  | ref (n : Node K V)
end

variable {K V : Type}

/-- `insertAtCollisionNode` -/
def put (eq : K → K → Bool) (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | p :: ps => if eq k p.1 then (k, v) :: ps else p :: put eq k v ps

/-- `insertAux`, the new key compared by `eq`. -/
def insert (eq : K → K → Bool) (hash : K → Nat) (most deepest : Nat) : Nat → Node K V → Nat → Nat → K → V → Node K V
  | 0, n, _, _, _, _ => n
  | fuel + 1, .collision ps, _, depth, k, v =>
    let ps := put eq k v ps
    if deepest ≤ depth ∨ ps.length < most then .collision ps
    else ps.foldl (fun n p => insert eq hash most deepest fuel n (hash p.1 >>> (5 * (depth - 1))) depth p.1 p.2) (.entries fun _ => .null)
  | fuel + 1, .entries es, h, depth, k, v =>
    .entries fun i => if i = h % 32 then
      match es i with
      | .null => .entry k v
      | .ref n => .ref (insert eq hash most deepest fuel n (h >>> 5) (depth + 1) k v)
      | .entry k' v' => if eq k k' then .entry k v else .ref (.collision [(k', v'), (k, v)])
    else es i

mutual
/-- `P` of each key. -/
def Node.All (P : K → Prop) : Node K V → Prop
  | .collision ps => ∀ p ∈ ps, P p.1
  | .entries es => ∀ i, (es i).All P
/-- `P` of each key. -/
def Entry.All (P : K → Prop) : Entry K V → Prop
  | .null => True
  | .entry k _ => P k
  | .ref n => n.All P
end

mutual
/-- No key is the same as one before it in its place. -/
def Node.Apart (eq : K → K → Bool) : Node K V → Prop
  | .collision ps => ps.Pairwise fun a b => eq b.1 a.1 = false
  | .entries es => ∀ i, (es i).Apart eq
/-- No key is the same as one before it in its place. -/
def Entry.Apart (eq : K → K → Bool) : Entry K V → Prop
  | .null | .entry .. => True
  | .ref n => n.Apart eq
end

variable (eq : K → K → Bool) (hash : K → Nat) (most deepest : Nat)

theorem put_new {k : K} {v : V} {ps : List (K × V)} (h : ∀ p ∈ ps, eq k p.1 = false) : put eq k v ps = ps ++ [(k, v)] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [put, h p (by simp), ih fun q hq => h q (by simp [hq])]

theorem put_all {P : K → Prop} {k : K} {v : V} {ps : List (K × V)} (h : ∀ p ∈ ps, P p.1) (hk : P k) : ∀ p ∈ put eq k v ps, P p.1 := by
  induction ps with
  | nil => simpa [put] using hk
  | cons p ps ih =>
    intro q hq
    simp only [put] at hq
    split at hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hk
      · exact h q (by simp [hq])
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h q (by simp)
      · exact ih (fun r hr => h r (by simp [hr])) q hq

/-- What holds of the keys that are there and of the new one holds of all keys after it. -/
theorem all {P : K → Prop} : ∀ (fuel : Nat) (n : Node K V) (h depth : Nat) (k : K) (v : V), n.All P → P k →
    (insert eq hash most deepest fuel n h depth k v).All P
  | 0, _, _, _, _, _, hn, _ => hn
  | fuel + 1, .collision ps, h, depth, k, v, hn, hk => by
    have hps := put_all eq (v := v) hn hk
    simp only [insert]
    split
    · exact hps
    · generalize put eq k v ps = qs at hps
      have start : (Node.entries fun _ => Entry.null : Node K V).All P := fun _ => trivial
      revert start
      generalize (Node.entries fun _ => Entry.null : Node K V) = n
      induction qs generalizing n with
      | nil => exact id
      | cons q qs ih => exact fun hn => ih (fun p hp => hps p (by simp [hp])) _ (all fuel _ _ _ _ _ hn (hps q (by simp)))
  | fuel + 1, .entries es, h, depth, k, v, hn, hk => by
    intro i
    simp only
    split
    · have hi := hn i
      revert hi
      cases es i with
      | null => exact fun _ => hk
      | ref n => exact fun hi => all fuel n _ _ k v hi hk
      | entry k' v' =>
        intro hi
        simp only
        split
        · exact hk
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hi
          · exact hk
    · exact hn i

/-- **A key that's none of the map's goes in as `insert` puts it in, compared with nobody**, and the keys stay apart. -/
theorem same : ∀ (fuel : Nat) (n : Node K V) (h depth : Nat) (k : K) (v : V), n.All (fun k' => eq k k' = false) → n.Apart eq →
    insert (fun _ _ => false) hash most deepest fuel n h depth k v = insert eq hash most deepest fuel n h depth k v ∧
    (insert eq hash most deepest fuel n h depth k v).Apart eq
  | 0, _, _, _, _, _, _, ha => ⟨rfl, ha⟩
  | fuel + 1, .collision ps, h, depth, k, v, hn, ha => by
    simp only [insert, put_new eq hn, put_new (fun _ _ : K => false) (fun p (_ : p ∈ ps) => rfl)]
    have apart : (ps ++ [(k, v)]).Pairwise fun a b => eq b.1 a.1 = false :=
      List.pairwise_append.2 ⟨ha, List.pairwise_singleton .., fun p hp q hq => by
        obtain rfl := List.mem_singleton.1 hq
        exact hn p hp⟩
    split
    · exact ⟨rfl, apart⟩
    · revert apart
      generalize ps ++ [(k, v)] = qs
      have start : (Node.entries fun _ => Entry.null : Node K V).All (fun k' => ∀ q ∈ qs, eq q.1 k' = false) := fun _ => trivial
      have start' : (Node.entries fun _ => Entry.null : Node K V).Apart eq := fun _ => trivial
      revert start start'
      generalize (Node.entries fun _ => Entry.null : Node K V) = n
      induction qs generalizing n with
      | nil => exact fun _ h _ => ⟨rfl, h⟩
      | cons q qs ih =>
        intro hn ha apart
        obtain ⟨hq, apart⟩ := List.pairwise_cons.1 apart
        have now := same fuel n (hash q.1 >>> (5 * (depth - 1))) depth q.1 q.2
          (weaken hn fun k' h => h q (by simp)) ha
        simp only [List.foldl_cons, now.1]
        exact ih _ (all eq hash most deepest fuel n _ _ _ _ (weaken hn fun k' h r hr => h r (by simp [hr])) fun r hr => hq r hr) now.2 apart
  | fuel + 1, .entries es, h, depth, k, v, hn, ha => by
    have each (i : Nat) := show (es i).All (fun k' => eq k k' = false) ∧ (es i).Apart eq from ⟨hn i, ha i⟩
    constructor
    · simp only [insert]
      congr 1
      funext i
      split
      · have hi := each i
        revert hi
        cases es i with
        | null => exact fun _ => rfl
        | ref n => exact fun hi => by simp only [(same fuel n (h >>> 5) (depth + 1) k v hi.1 hi.2).1]
        | entry k' v' => exact fun hi => by simp [show eq k k' = false from hi.1]
      · rfl
    · intro i
      simp only
      split
      · have hi := each i
        revert hi
        cases es i with
        | null => exact fun _ => trivial
        | ref n => exact fun hi => (same fuel n (h >>> 5) (depth + 1) k v hi.1 hi.2).2
        | entry k' v' =>
          intro hi
          simp only [show eq k k' = false from hi.1]
          exact List.pairwise_cons.2 ⟨fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact hi.1, List.pairwise_singleton ..⟩
      · exact ha i
where
  weaken {P Q : K → Prop} : {n : Node K V} → n.All P → (∀ k, P k → Q k) → n.All Q
    | .collision _, h, w => fun p hp => w _ (h p hp)
    | .entries es, h, w => fun i => weakenEntry (h i) w
  weakenEntry {P Q : K → Prop} : {e : Entry K V} → e.All P → (∀ k, P k → Q k) → e.All Q
    | .null, _, _ => trivial
    | .entry .., h, w => w _ h
    | .ref _, h, w => weaken h w

end NewKeyInsert

#print axioms NewKeyInsert.same
