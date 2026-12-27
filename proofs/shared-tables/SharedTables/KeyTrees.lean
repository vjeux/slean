import Lean.Meta.DiscrTree
import Lean.Elab.Command
/-! # A node of Lean's tree of keys goes by those entries alone whose keys begin with the path to it, and a tree can be made out of another one

The second half of `Nodes.lean`. `simp`'s lemmas and the instances are filed in a `DiscrTree`: a map by the first key, and under each one a tree by the keys that follow. A node has values and
children, the children in the order of their keys. A path that only one entry goes is kept shorter: `.chain` in Lean 4.36, `.suffix` from 4.37 on (`Style`).

* `goes_by_own_entries`: a tree goes by each list of keys' own entries, in their order. Among entries with other keys nobody can tell which one came first, not even by how a node is kept.
* `node_is`: a node's values are those of the entries that end there, in their order; one that's `==` to an earlier one takes its place (`insertVal`), so it stands where that one stood.
* `node_at`: what's at the end of a path is the tree that the entries make alone that begin with it.
* `taken`: so a file can take another one's node if both have the same entries with keys that begin with that path, and those with the same keys in the same order.
* **`exch_is`: the tree of a file with the entries `A`, in which some lists of keys get the values that they have in a file with the entries `B`, is that other file's,** if each list of
  keys that isn't among them has the same entries in both, in the same order. "Taking an entry out" is no step of its own: the nodes on its path are made of what's left.
* `bug_not_said`: a list of keys that isn't named keeps its old values. `bug_turned`: two entries with the same keys in another order make another tree. `bug_equal`: and so do three of which the
  last is `==` to the first, if that one is left out.
* `keys`: Lean's order of keys is one, for `Name.quickLt` and all (else a tree would go by who came first).

**Not for Lean 4.37** (`Style.suffixes`): there a path that one entry goes is a `.suffix`, and whether it is goes by more than a node's values and children: two entries that are `==` on one path
leave chains. `exchanged` makes chains.

**Taken for granted:** `binInsertM` puts a child where it belongs by that order (`put`), and `insertAux` is read off as `insert`. Keys are told apart by `==` here and in the code: whose object a
key is nobody says. (The code has copies of its own for all keys but the first ones, equal to the entries': so a table leads to no other file's modules.) That the leaves named are all those that
aren't the same in both files is `Import::changed`'s part, see `Nodes.lean`. Lean 4.37's import doesn't insert one by one, but merges the trees that each module has made (`ofModuleRoots`), some of
them only when somebody comes there (`.lazy`): that this makes the same tree is Lean's word. It's run here, too: the same down to how each node is kept.

| here | in the code | as read |
|---|---|---|
| `create` | `ports/slean-tables/src/tree.rs` `path` | `04f5759d` |
| `insert` | `ports/slean-tables/src/tree.rs` `insert_into` | `be0a8c02` |
| `insertVal` | `ports/slean-tables/src/tree.rs` `insert_val` | `28328c62` |
| `put` | `ports/slean-tables/src/tree.rs` `bin_insert_m` | `d2206c8d` |
| `keys` | `ports/slean-tables/src/tree.rs` `key_cmp` | `0ce563f2` |
| `valuesOf` | `ports/slean-tables/src/tree.rs` `values_of` | `bacc5861` |
| the same, in the file's order | `ports/slean-tables/src/lib.rs` `Import::leaf` | `14cfa3be` |
| `exch`, `heads`, `tails`, `setChild`, `close` | `ports/slean-tables/src/tree.rs` `node_exchanged` | `51857de3` |
| `exch` along a path that all the leaves go | `ports/slean-tables/src/tree.rs` `exchanged` | `92bd8c4d` |
| `firstKeys` | `ports/slean-tables/src/lib.rs` `Lasts::of` | `537d7281` |

The last lines here run Lean's own `insertKeyValue` beside this model, and beside what the code makes of the map by the first key: each first key put in once, in the
order of the first keys' last entries (`firstKeys`; `Nodes.lean`: `made_anew`, `order_of_alters`). -/
namespace KeyTrees
section

/-- What a path that only one entry goes looks like: `nodes` up to Lean 4.35, `chains` in 4.36, `suffixes` from 4.37 on. -/
inductive Style where
  | nodes
  | chains
  | suffixes
deriving DecidableEq

inductive Trie (K V : Type) where
  | chain (k : K) (c : Trie K V)
  | node (vs : List V) (cs : List (K × Trie K V))
  | suffix (ks : List K) (v : V)

variable {K V : Type} [BEq K] (lt : K → K → Bool) (eqv : V → V → Bool) (s : Style)

/-- Lean's `createNodes`. -/
def create : List K → V → Trie K V
  | [], v => match s with
    | .suffixes => .suffix [] v
    | _ => .node [v] []
  | k :: ks, v => match s with
    | .suffixes => .suffix (k :: ks) v
    | .chains => .chain k (create ks v)
    | .nodes => .node [] [(k, create ks v)]

/-- Lean's `Trie.force`: a suffix as the first of its nodes. -/
def Trie.force : Trie K V → Trie K V
  | .suffix [] v => .node [v] []
  | .suffix (k :: ks) v => .chain k (.suffix ks v)
  | t => t

/-- A value that's `==` to one that's there takes its place; else it comes at the end. -/
def insertVal (v : V) : List V → List V
  | [] => [v]
  | w :: vs => if eqv v w then v :: vs else w :: insertVal v vs

/-- `binInsertM`: into the children, which are in the order of their keys. -/
def put {T : Type} (k : K) (f : Option T → T) : List (K × T) → List (K × T)
  | [] => [(k, f none)]
  | e :: l => if lt e.1 k then e :: put k f l else if lt k e.1 then (k, f none) :: e :: l else (k, f (some e.2)) :: l

/-- Lean's `insertAux`: the entry with the keys that are left. -/
def insert (v : V) : List K → Trie K V → Trie K V
  | [], t => match t.force with
    | .node vs cs => .node (insertVal eqv v vs) cs
    | .chain k c => .node [v] [(k, c)]
    | .suffix .. => t
  | k :: ks, t => match t.force with
    | .chain k' c => if k == k' then .chain k' (insert v ks c) else .node [] (put lt k (fun _ => create s ks v) [(k', c)])
    | .node vs cs => .node vs (put lt k (fun | none => create s ks v | some c => insert v ks c) cs)
    | .suffix .. => t

/-- An entry: its keys, and its value. -/
abbrev Entry (K V : Type) := List K × V

def add (e : Entry K V) : Option (Trie K V) → Trie K V
  | none => create s e.1 e.2
  | some t => insert lt eqv s e.2 e.1 t

/-- The tree after these entries, one after the other: none before the first one. -/
def run (E : List (Entry K V)) : Option (Trie K V) := E.foldl (fun t e => some (add lt eqv s e t)) none

/-! ## Two entries with other keys: it's the same which one comes first -/

/-- The order of the keys. -/
structure Order (lt : K → K → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  total : ∀ {a b}, lt a b = false → lt b a = false → a = b

/-- What the entry does to a node's values and children. -/
def step (e : Entry K V) (p : List V × List (K × Trie K V)) : List V × List (K × Trie K V) := match e.1 with
  | [] => (insertVal eqv e.2 p.1, p.2)
  | k :: ks => (p.1, put lt k (add lt eqv s (ks, e.2)) p.2)

variable {lt} (o : Order lt)
include o

omit [BEq K] in
theorem Order.asymm {a b : K} (h : lt a b = true) : lt b a = false := by
  cases c : lt b a with
  | false => rfl
  | true => rw [← o.irrefl a]; exact (o.trans h c).symm

omit [BEq K] in
theorem put_twice {T : Type} (k : K) (f g : Option T → T) (l : List (K × T)) : put lt k f (put lt k g l) = put lt k (fun x => f (some (g x))) l := by
  induction l with
  | nil => simp [put, o.irrefl]
  | cons e l ih =>
    simp only [put]
    by_cases a : lt e.1 k = true
    · simp only [a, ite_true, put, ih]
    · by_cases b : lt k e.1 = true
      · simp [a, b, put, o.irrefl]
      · simp [a, b, put, o.irrefl]

omit [BEq K] in
theorem put_two {T : Type} {k k' : K} (ne : k ≠ k') (f g : Option T → T) (l : List (K × T)) : put lt k f (put lt k' g l) = put lt k' g (put lt k f l) := by
  -- one of the two keys comes first
  have go : ∀ {k k' : K} (f g : Option T → T), lt k k' = true → put lt k f (put lt k' g l) = put lt k' g (put lt k f l) := by
    intro k k' f g h
    have h' := o.asymm h
    induction l with
    | nil => simp [put, h, h']
    | cons e l ih =>
      simp only [put]
      by_cases a : lt e.1 k = true
      · simp only [a, ite_true, o.trans a h, put, ih]
      · by_cases b : lt k e.1 = true
        · by_cases c : lt e.1 k' = true
          · simp [a, b, c, put, h]
          · by_cases d : lt k' e.1 = true
            · simp [a, b, c, d, put, h, h']
            · simp [a, b, c, d, put, h, h']
        · -- it's `k` itself
          have : k = e.1 := o.total (by simpa using b) (by simpa using a)
          subst this
          simp [a, h, put]
  by_cases h : lt k k' = true
  · exact go f g h
  · have : lt k' k = true := by
      cases c : lt k' k with
      | true => rfl
      | false => exact absurd (o.total (by simpa using h) c) ne
    exact (go g f this).symm

/-- A node's values and children, however it's kept. -/
def view : Trie K V → List V × List (K × Trie K V)
  | .chain k c => ([], [(k, c)])
  | .node vs cs => (vs, cs)
  | .suffix [] v => ([v], [])
  | .suffix (k :: ks) v => ([], [(k, .suffix ks v)])

/-- It's a `chain` (or a suffix, which begins with one), and the entry goes on along it. -/
def along : List K → Trie K V → Bool
  | k :: _, .chain k' _ => k == k'
  | k :: _, .suffix (k' :: _) _ => k == k'
  | _, _ => false

/-- A node of these values and children. -/
def form (chained : Bool) : List V × List (K × Trie K V) → Trie K V
  | ([], [(k, c)]) => if chained then .chain k c else .node [] [(k, c)]
  | (vs, cs) => .node vs cs

variable [LawfulBEq K]

omit [BEq K] [LawfulBEq K] o in
theorem put_nil {T : Type} (k : K) (f : Option T → T) : put lt k f [] = [(k, f none)] := rfl

omit [LawfulBEq K] [BEq K] in
theorem put_same {T : Type} (k : K) (f : Option T → T) (c : T) : put lt k f [(k, c)] = [(k, f (some c))] := by simp [put, o.irrefl]

omit [LawfulBEq K] [BEq K] in
theorem put_other {T : Type} {k k' : K} (ne : k ≠ k') (f : Option T → T) (c : T) :
    put lt k f [(k', c)] = if lt k' k then [(k', c), (k, f none)] else [(k, f none), (k', c)] := by
  simp only [put]
  by_cases a : lt k' k = true
  · simp [a]
  · by_cases b : lt k k' = true
    · simp [a, b]
    · exact absurd (o.total (by simpa using b) (by simpa using a)) ne

omit [BEq K] [LawfulBEq K] o in
theorem form_node (b : Bool) (v : V) (vs : List V) (cs : List (K × Trie K V)) : form b (v :: vs, cs) = .node (v :: vs) cs := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

omit [BEq K] [LawfulBEq K] o in
theorem insertVal_cons (v : V) (vs : List V) : ∃ w ws, insertVal eqv v vs = w :: ws := by
  cases vs with
  | nil => exact ⟨_, _, rfl⟩
  | cons w vs => simp only [insertVal]; split <;> exact ⟨_, _, rfl⟩

/-- What `insert` makes of a node goes by its values and children, and whether the entry goes on along a chain. -/
theorem insert_eq (v : V) (ks : List K) (t : Trie K V) : insert lt eqv s v ks t = form (along ks t) (step lt eqv s (ks, v) (view t)) := by
  match ks, t with
  | [], .chain k c => simp [insert, Trie.force, step, view, insertVal, form_node]
  | [], .node vs cs => obtain ⟨w, ws, h⟩ := insertVal_cons eqv v vs; simp [insert, Trie.force, step, view, h, form_node]
  | [], .suffix [] w => obtain ⟨x, xs, h⟩ := insertVal_cons eqv v [w]; simp [insert, Trie.force, step, view, h, form_node]
  | [], .suffix (k :: l) w => simp [insert, Trie.force, step, view, insertVal, form_node]
  | k :: ks, .node vs cs =>
    have : along (k :: ks) (.node vs cs) = false := rfl
    simp only [insert, Trie.force, step, view, this]
    have e : (fun x : Option (Trie K V) => match x with | none => create s ks v | some c => insert lt eqv s v ks c) = add lt eqv s (ks, v) := by funext x; cases x <;> rfl
    rw [e]
    generalize put lt k (add lt eqv s (ks, v)) cs = l
    match vs, l with
    | [], [] => rfl
    | [], [_] => rfl
    | [], _ :: _ :: _ => rfl
    | _ :: _, l => rw [form_node]
  | k :: ks, .chain k' c =>
    simp only [insert, Trie.force, step, view, along]
    by_cases e : k = k'
    · subst e; simp [put_same o, form, add]
    · rw [put_other o e, put_other o e]; simp only [beq_iff_eq, e, ite_false]; split <;> rfl
  | k :: ks, .suffix [] w => simp only [insert, Trie.force, step, view, put_nil, form_node, add]
  | k :: ks, .suffix (k' :: l) w =>
    simp only [insert, Trie.force, step, view, along]
    by_cases e : k = k'
    · subst e; simp [put_same o, form, add]
    · rw [put_other o e, put_other o e]; simp only [beq_iff_eq, e, ite_false]; split <;> rfl

omit [BEq K] [LawfulBEq K] o in
theorem view_form (b : Bool) (p : List V × List (K × Trie K V)) : view (form b p) = p := by
  match b, p with
  | true, ([], [(_, _)]) => rfl
  | false, ([], [(_, _)]) => rfl
  | _, ([], []) => rfl
  | _, ([], _ :: _ :: _) => rfl
  | _, (_ :: _, _) => rw [form_node]; rfl

theorem view_insert (v : V) (ks : List K) (t : Trie K V) : view (insert lt eqv s v ks t) = step lt eqv s (ks, v) (view t) := by rw [insert_eq eqv s o, view_form]

omit [LawfulBEq K] o in
theorem view_create (v : V) (ks : List K) : view (create s ks v) = step lt eqv s (ks, v) ([], []) := by
  cases ks with
  | nil => cases s <;> rfl
  | cons k ks => cases s <;> simp only [create, view, step, put, add] <;> cases ks <;> rfl

theorem view_add (e : Entry K V) (x : Option (Trie K V)) : view (add lt eqv s e x) = step lt eqv s e ((x.map view).getD ([], [])) := by
  cases x with
  | none => exact view_create eqv s e.2 e.1
  | some t => exact view_insert eqv s o e.2 e.1 t

omit [LawfulBEq K] o in
theorem along_node (ks : List K) (vs : List V) (cs : List (K × Trie K V)) : along ks (.node vs cs) = false := by cases ks <;> rfl

omit [LawfulBEq K] o in
theorem along_nil (t : Trie K V) : along [] t = false := rfl

omit [BEq K] [LawfulBEq K] o in
theorem form_false (p : List V × List (K × Trie K V)) : form false p = .node p.1 p.2 := by
  match p with
  | ([], []) => rfl
  | ([], [_]) => rfl
  | ([], _ :: _ :: _) => rfl
  | (_ :: _, _) => exact form_node ..

/-- A chain ends where an entry leaves it, whoever comes first. -/
theorem along_insert (v : V) (ks ls : List K) (t : Trie K V) : along ks (insert lt eqv s v ls t) = (along ls t && along ks t) := by
  rw [insert_eq eqv s o]
  cases a : along ls t with
  | false => rw [form_false, along_node]; rfl
  | true =>
    rw [Bool.true_and]
    match ls, t with
    | k :: ls, .chain k' c =>
      have e : k = k' := by simpa [along] using a
      subst e
      simp only [step, view, put_same o]
      cases ks <;> rfl
    | k :: ls, .suffix (k' :: l) w =>
      have e : k = k' := by simpa [along] using a
      subst e
      simp only [step, view, put_same o]
      cases ks <;> rfl
    | [], _ => cases a
    | _ :: _, .node .. => cases a
    | _ :: _, .suffix [] _ => cases a

omit [LawfulBEq K] o in
theorem along_create (v : V) (ks ls : List K) : along ks (create s ls v) = (s != .nodes && match ks, ls with | k :: _, l :: _ => k == l | _, _ => false) := by
  cases ks <;> cases ls <;> cases s <;> simp [create, along]

/-- **Theorem.** Two entries with other keys: it's the same which one comes first. -/
theorem two_entries : ∀ (ks ls : List K) (v w : V) (x : Option (Trie K V)), ks ≠ ls →
    add lt eqv s (ks, v) (some (add lt eqv s (ls, w) x)) = add lt eqv s (ls, w) (some (add lt eqv s (ks, v) x)) := by
  intro ks
  induction ks with
  | nil =>
    intro ls v w x ne
    match ls with
    | [] => exact absurd rfl ne
    | l :: ls =>
      have steps (p : List V × List (K × Trie K V)) : step lt eqv s ([], v) (step lt eqv s (l :: ls, w) p) = step lt eqv s (l :: ls, w) (step lt eqv s ([], v) p) := rfl
      cases x with
      | none =>
        simp only [add]
        rw [insert_eq eqv s o, insert_eq eqv s o, view_create eqv, view_create eqv, along_create, along_create, steps]
      | some t =>
        simp only [add]
        rw [insert_eq eqv s o v [], insert_eq eqv s o w (l :: ls) (insert lt eqv s v [] t), view_insert eqv s o, view_insert eqv s o, along_insert eqv s o, along_insert eqv s o, steps, Bool.and_comm]
  | cons k ks ih =>
    intro ls v w x ne
    have steps (p : List V × List (K × Trie K V)) : step lt eqv s (k :: ks, v) (step lt eqv s (ls, w) p) = step lt eqv s (ls, w) (step lt eqv s (k :: ks, v) p) := by
      match ls with
      | [] => rfl
      | l :: ls =>
        simp only [step]
        by_cases e : k = l
        · subst e
          have : ks ≠ ls := fun h => ne (by rw [h])
          rw [put_twice o, put_twice o]
          exact congrArg (fun f => (p.1, put lt k f p.2)) (funext fun x => ih ls v w x this)
        · rw [put_two o e]
    cases x with
    | none =>
      simp only [add]
      rw [insert_eq eqv s o, insert_eq eqv s o, view_create eqv, view_create eqv, along_create, along_create, steps]
      congr 2
      cases ls with
      | nil => rfl
      | cons l ls => simp only [Bool.beq_comm]
    | some t =>
      simp only [add]
      rw [insert_eq eqv s o v (k :: ks), insert_eq eqv s o w ls (insert lt eqv s v (k :: ks) t), view_insert eqv s o, view_insert eqv s o, along_insert eqv s o, along_insert eqv s o, steps, Bool.and_comm]

/-! ## So a tree goes by each key's own entries, in their order -/

/-- The values that one list of keys has: what's `==` to one that's there takes its place, as in a node. -/
def valuesOf (E : List (Entry K V)) (ks : List K) : List V := (E.filter (·.1 == ks)).foldl (fun vs e => insertVal eqv e.2 vs) []

/-- Two entries next to each other that change places. -/
inductive Swaps : List (Entry K V) → List (Entry K V) → Prop where
  | refl (E) : Swaps E E
  | swap (A : List (Entry K V)) (a b : Entry K V) (B : List (Entry K V)) (ne : a.1 ≠ b.1) : Swaps (A ++ a :: b :: B) (A ++ b :: a :: B)
  | trans {A B C} (x : Swaps A B) (y : Swaps B C) : Swaps A C

omit o [LawfulBEq K] [BEq K] in
theorem Swaps.cons (e : Entry K V) {A B : List (Entry K V)} (h : Swaps A B) : Swaps (e :: A) (e :: B) := by
  induction h with
  | refl => exact .refl _
  | swap A a b B ne => exact .swap (e :: A) a b B ne
  | trans _ _ x y => exact x.trans y

theorem swaps_run {A B : List (Entry K V)} (h : Swaps A B) : run lt eqv s A = run lt eqv s B := by
  induction h with
  | refl => rfl
  | swap A a b B ne =>
    simp only [run, List.foldl_append, List.foldl_cons]
    rw [two_entries eqv s o a.1 b.1 a.2 b.2 _ ne |>.symm]
  | trans _ _ x y => exact x.trans y

omit o in
/-- An entry can come before those with other keys. -/
theorem comes_first (e : Entry K V) (A B : List (Entry K V)) (none : A.filter (·.1 == e.1) = []) : Swaps (A ++ e :: B) (e :: (A ++ B)) := by
  induction A with
  | nil => exact .refl _
  | cons a A ih =>
    rw [List.filter_cons] at none
    split at none
    · cases none
    · next h =>
      have : a.1 ≠ e.1 := fun x => h (by rw [x]; exact beq_self_eq_true _)
      exact (ih none).cons a |>.trans (.swap [] a e (A ++ B) this)

omit o in
/-- Lists of entries that have, for all keys, the same entries in the same order. -/
theorem swaps_of_same : ∀ (A B : List (Entry K V)), (∀ ks, A.filter (·.1 == ks) = B.filter (·.1 == ks)) → Swaps A B := by
  intro A
  induction A with
  | nil =>
    intro B h
    cases B with
    | nil => exact .refl _
    | cons b B => have := h b.1; simp at this
  | cons a A ih =>
    intro B h
    -- the first one in `B` with the keys of `a` is `a`
    have here := h a.1
    rw [List.filter_cons, ite_eq_left_iff.2 (fun h => absurd (beq_self_eq_true _) h)] at here
    have : ∃ X Y, B = X ++ a :: Y ∧ X.filter (·.1 == a.1) = [] := by
      clear h ih
      induction B with
      | nil => cases here
      | cons b B ihb =>
        rw [List.filter_cons] at here
        split at here
        · injection here with e _; subst e; exact ⟨[], B, rfl, rfl⟩
        · next n => obtain ⟨X, Y, e, f⟩ := ihb here; exact ⟨b :: X, Y, by rw [e]; rfl, by rw [List.filter_cons]; simp only [n, Bool.false_eq_true, ite_false]; exact f⟩
    obtain ⟨X, Y, rfl, none⟩ := this
    refine .trans ((ih (X ++ Y) fun ks => ?_).cons a) ?_
    · have := h ks
      rw [List.filter_cons, List.filter_append, List.filter_cons] at this
      rw [List.filter_append]
      by_cases e : (a.1 == ks) = true
      · have e' := eq_of_beq e
        subst e'
        simp only [e, ite_true, none] at this
        rw [none]; injection this
      · simp only [e, Bool.false_eq_true, ite_false] at this; exact this
    · -- `B` with `a` first
      have back : ∀ {A B : List (Entry K V)}, Swaps A B → Swaps B A := by
        intro A B h
        induction h with
        | refl => exact .refl _
        | swap A a b B ne => exact .swap A b a B (Ne.symm ne)
        | trans _ _ x y => exact y.trans x
      exact back (comes_first a X Y none)

/-- **Theorem.** A tree goes by each key's own entries in their order, and by nothing else: who put what in when, among entries with other keys, can't be seen. -/
theorem goes_by_own_entries {A B : List (Entry K V)} (h : ∀ ks, A.filter (·.1 == ks) = B.filter (·.1 == ks)) : run lt eqv s A = run lt eqv s B :=
  swaps_run eqv s o (swaps_of_same A B h)

/-- What the entries that begin with `k` have after it. -/
def under (k : K) (E : List (Entry K V)) : List (Entry K V) := E.filterMap fun e => match e.1 with
  | [] => none
  | k' :: ks => if k' == k then some (ks, e.2) else none

/-- The child for the key `k`. -/
def child (k : K) (cs : List (K × Trie K V)) : Option (Trie K V) := (cs.find? (·.1 == k)).map (·.2)

/-- The children are in the order of their keys. -/
def Sorted {T : Type} (lt : K → K → Bool) (cs : List (K × T)) : Prop := cs.Pairwise fun a b => lt a.1 b.1 = true

omit [BEq K] [LawfulBEq K] o in
theorem put_keys {T : Type} (k : K) (f : Option T → T) (l : List (K × T)) : ∀ x ∈ put lt k f l, x.1 = k ∨ ∃ y ∈ l, y.1 = x.1 := by
  induction l with
  | nil => intro x h; exact .inl (by rw [List.mem_singleton.1 h])
  | cons e l ih =>
    intro x h
    simp only [put] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self .., rfl⟩
      · rcases ih x h with h | ⟨y, hy, e⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl rfl
        · exact .inr ⟨x, h, rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl rfl
        · exact .inr ⟨x, List.mem_cons_of_mem _ h, rfl⟩

omit [BEq K] [LawfulBEq K] in
theorem put_sorted {T : Type} (k : K) (f : Option T → T) {l : List (K × T)} (h : Sorted lt l) : Sorted lt (put lt k f l) := by
  induction l with
  | nil => exact List.pairwise_singleton ..
  | cons e l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [put]
    by_cases a : lt e.1 k = true
    · rw [ite_eq_left_iff.2 (fun x => absurd a x)]
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih h2⟩
      rcases put_keys k f l x hx with e' | ⟨y, hy, e'⟩
      · rw [e']; exact a
      · rw [← e']; exact h1 y hy
    · by_cases b : lt k e.1 = true
      · simp only [a, b, Bool.false_eq_true, ite_false, ite_true]
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact b
        · exact o.trans b (h1 x hx)
      · have : k = e.1 := o.total (by simpa using b) (by simpa using a)
        subst this
        simp only [a, Bool.false_eq_true, ite_false]
        exact List.pairwise_cons.2 ⟨h1, h2⟩

theorem child_put (k k' : K) (f : Option (Trie K V) → Trie K V) {l : List (K × Trie K V)} (h : Sorted lt l) :
    child k (put lt k' f l) = if k' == k then some (f (child k l)) else child k l := by
  induction l with
  | nil => simp only [put, child, List.find?_cons, List.find?_nil]; cases k' == k <;> rfl
  | cons e l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [put]
    by_cases a : lt e.1 k' = true
    · simp only [a, ite_true]
      have := ih h2
      simp only [child, List.find?_cons] at this ⊢
      cases c : e.1 == k with
      | true =>
        have ne : (k' == k) = false := by
          rw [beq_eq_false_iff_ne]; intro x; rw [x, ← eq_of_beq c, o.irrefl] at a; cases a
        rw [ne]; rfl
      | false => exact this
    · by_cases b : lt k' e.1 = true
      · simp only [a, b, Bool.false_eq_true, ite_false, ite_true, child, List.find?_cons]
        cases c : k' == k with
        | false => rfl
        | true =>
          have ek := eq_of_beq c; subst ek
          -- the key isn't there: all others come after it
          have no : ∀ x ∈ e :: l, (x.1 == k') = false := by
            intro x hx
            rw [beq_eq_false_iff_ne]; intro ex
            rcases List.mem_cons.1 hx with rfl | hx
            · rw [ex, o.irrefl] at b; cases b
            · have := o.trans b (h1 x hx); rw [ex, o.irrefl] at this; cases this
          have none : (e :: l).find? (·.1 == k') = none := by
            rw [List.find?_eq_none]; intro x hx c; rw [no x hx] at c; cases c
          rw [List.find?_cons] at none
          rw [none]; rfl
      · have ek : k' = e.1 := o.total (by simpa using b) (by simpa using a)
        subst ek
        simp only [a, Bool.false_eq_true, ite_false, child, List.find?_cons]
        cases c : e.1 == k <;> rfl

/-- What a node is made of, for any entries. -/
theorem view_run (E : List (Entry K V)) : ∀ t, run lt eqv s E = some t →
    (view t).1 = valuesOf eqv E [] ∧ Sorted lt (view t).2 ∧ ∀ k, child k (view t).2 = run lt eqv s (under k E) := by
  suffices ∀ (E A : List (Entry K V)) (x : Option (Trie K V)), x = run lt eqv s A →
      (((x.map view).getD ([], [])).1 = valuesOf eqv A [] ∧ Sorted lt ((x.map view).getD ([], [])).2 ∧ ∀ k, child k ((x.map view).getD ([], [])).2 = run lt eqv s (under k A)) →
      ∀ y, y = E.foldl (fun t e => some (add lt eqv s e t)) x →
      ((y.map view).getD ([], [])).1 = valuesOf eqv (A ++ E) [] ∧ Sorted lt ((y.map view).getD ([], [])).2 ∧ ∀ k, child k ((y.map view).getD ([], [])).2 = run lt eqv s (under k (A ++ E)) by
    intro t h
    have := this E [] none rfl ⟨rfl, List.Pairwise.nil, fun _ => rfl⟩ (some t) h.symm
    simpa using this
  intro E
  induction E with
  | nil => intro A x _ h y hy; subst hy; simpa using h
  | cons e E ih =>
    intro A x hx h y hy
    have := ih (A ++ [e]) (some (add lt eqv s e x)) (by rw [hx]; simp [run]) ?_ y hy
    · simpa using this
    · obtain ⟨h1, h2, h3⟩ := h
      simp only [Option.map_some, Option.getD_some, view_add eqv s o e x]
      generalize (x.map view).getD ([], []) = p at h1 h2 h3
      match e with
      | ([], v) =>
        refine ⟨?_, h2, fun k => ?_⟩
        · simp only [step, h1, valuesOf, List.filter_append, List.foldl_append]; rfl
        · simp only [step, h3 k, under, List.filterMap_append]; simp
      | (k' :: ks, v) =>
        refine ⟨?_, put_sorted o _ _ h2, fun k => ?_⟩
        · simp only [step, h1, valuesOf, List.filter_append, List.foldl_append]; rfl
        · simp only [step]
          rw [child_put o k k' _ h2, h3 k]
          simp only [under, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          cases c : k' == k with
          | false => simp
          | true => simp [run]

/-- **Theorem.** A node's values are those of the entries that end there, in their order; what's `==` to an earlier one takes its place. And its child for a key is what the
entries that begin with it make, without it, and nothing else. (So the same holds for the child, and at every depth.) -/
theorem node_is (E : List (Entry K V)) (t : Trie K V) (h : run lt eqv s E = some t) :
    (view t).1 = valuesOf eqv E [] ∧ ∀ k, child k (view t).2 = run lt eqv s (under k E) :=
  have ⟨a, _, b⟩ := view_run eqv s o E t h
  ⟨a, b⟩

/-- What the entries that begin with the path `p` have after it. -/
def below (p : List K) (E : List (Entry K V)) : List (Entry K V) := p.foldl (fun E k => under k E) E

/-- The node at the end of the path `p`. -/
def nodeAt (p : List K) (t : Option (Trie K V)) : Option (Trie K V) := p.foldl (fun t k => t.bind fun t => child k (view t).2) t

theorem node_at (p : List K) (E : List (Entry K V)) : nodeAt p (run lt eqv s E) = run lt eqv s (below p E) := by
  induction p generalizing E with
  | nil => rfl
  | cons k p ih =>
    have : (run lt eqv s E).bind (fun t => child k (view t).2) = run lt eqv s (under k E) := by
      cases h : run lt eqv s E with
      | some t => exact (node_is eqv s o E t h).2 k
      | none =>
        cases E with
        | nil => rfl
        | cons e E =>
          exfalso
          have : ∀ (E : List (Entry K V)) (t : Trie K V), E.foldl (fun t e => some (add lt eqv s e t)) (some t) ≠ none := by
            intro E
            induction E with
            | nil => exact fun _ h => nomatch h
            | cons e E ih => exact fun t => ih _
          exact this _ _ h
    simp only [nodeAt, below, List.foldl_cons, this]
    exact ih (under k E)

/-- **Theorem.** Two files that have, for each list of keys that begins with the path `p`, the same entries in the same order, have the same node there: so the one can take the other's,
whatever else they have and in whichever order. -/
theorem taken (p : List K) (A B : List (Entry K V)) (h : ∀ ks, (below p A).filter (·.1 == ks) = (below p B).filter (·.1 == ks)) :
    nodeAt p (run lt eqv s A) = nodeAt p (run lt eqv s B) := by
  rw [node_at eqv s o, node_at eqv s o]; exact goes_by_own_entries eqv s o h


/-! ## A tree made out of another one (`exchanged`) -/

/-- The child for the key `k` is `c` now, or there's none. -/
def setChild (lt : K → K → Bool) (k : K) (c : Option (Trie K V)) (cs : List (K × Trie K V)) : List (K × Trie K V) := match c with
  | some c => put lt k (fun _ => c) cs
  | none => cs.filter fun e => !(e.1 == k)

/-- What some of the leaves have after the key `k`. -/
def tails (k : K) (L : List (List K × List V)) : List (List K × List V) := L.filterMap fun l => match l.1 with
  | [] => none
  | k' :: ks => if k' == k then some (ks, l.2) else none

/-- The keys that some of the leaves begin with, each once. -/
def heads : List (List K × List V) → List K
  | [] => []
  | ([], _) :: L => heads L
  | (k :: _, _) :: L => k :: (heads L).filter fun k' => !(k' == k)

/-- A node of these values and children, or none where there's nothing. -/
def close (s : Style) (vs : List V) (cs : List (K × Trie K V)) : Option (Trie K V) :=
  if vs.isEmpty && cs.isEmpty then none else some (form (s != .nodes) (vs, cs))

/-- The tree `old` with the leaves `L`, each a list of keys with the values that are there then. `n`: none of these lists is longer. -/
def exch (lt : K → K → Bool) (s : Style) : Nat → List (List K × List V) → Option (Trie K V) → Option (Trie K V)
  | n, L, old =>
    let p := (old.map view).getD ([], [])
    let vs := match L.find? (·.1.isEmpty) with | some l => l.2 | none => p.1
    match n with
    | 0 => close s vs p.2
    | n + 1 => close s vs ((heads L).foldl (fun cs k => setChild lt k (exch lt s n (tails k L) (child k cs)) cs) p.2)

/-- Two lists of children in order that have the same child for each key are one. -/
theorem same_children : ∀ {a b : List (K × Trie K V)}, Sorted lt a → Sorted lt b → (∀ k, child k a = child k b) → a = b := by
  intro a
  induction a with
  | nil =>
    intro b _ _ h
    cases b with
    | nil => rfl
    | cons e b => have := h e.1; simp [child] at this
  | cons x a ih =>
    intro b ha hb h
    have ⟨a1, a2⟩ := List.pairwise_cons.1 ha
    cases b with
    | nil => have := h x.1; simp [child] at this
    | cons y b =>
      have ⟨b1, b2⟩ := List.pairwise_cons.1 hb
      -- the first keys are one: each is somewhere in the other list, and nothing comes before it there
      have mem : ∀ {l : List (K × Trie K V)} {k c}, child k l = some c → ∃ e ∈ l, e.1 = k := by
        intro l k c hc
        obtain ⟨e, he, _⟩ := Option.map_eq_some_iff.1 hc
        exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
      have hx : child x.1 (x :: a) = some x.2 := by simp [child]
      have hy : child y.1 (y :: b) = some y.2 := by simp [child]
      have key : x.1 = y.1 := by
        obtain ⟨e, he, e1⟩ := mem ((h x.1).symm.trans hx)
        obtain ⟨f, hf, f1⟩ := mem ((h y.1).trans hy)
        rcases List.mem_cons.1 he with rfl | he
        · exact e1.symm
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact f1
          · have p := b1 e he; have q := a1 f hf
            rw [e1] at p; rw [f1] at q
            have := o.trans p q; rw [o.irrefl] at this; cases this
      have val : x.2 = y.2 := by
        have := h x.1; rw [hx, key, hy] at this; exact Option.some.inj this
      have e : x = y := Prod.ext key val
      subst e
      refine congrArg _ (ih a2 b2 fun k => ?_)
      have := h k
      by_cases c : x.1 = k
      · subst c
        have no : ∀ {l : List (K × Trie K V)}, (∀ e ∈ l, lt x.1 e.1 = true) → child x.1 l = none := by
          intro l hl
          cases hc : child x.1 l with
          | none => rfl
          | some c => obtain ⟨e, he, e1⟩ := mem hc; have := hl e he; rw [e1, o.irrefl] at this; cases this
        rw [no a1, no b1]
      · have ne : (x.1 == k) = false := beq_eq_false_iff_ne.2 c
        simpa only [child, List.find?_cons, ne] using this

omit [LawfulBEq K] in
theorem setChild_sorted (k : K) (c : Option (Trie K V)) {cs : List (K × Trie K V)} (h : Sorted lt cs) : Sorted lt (setChild lt k c cs) := by
  cases c with
  | some c => exact put_sorted o _ _ h
  | none => exact h.filter _

theorem child_setChild (k k' : K) (c : Option (Trie K V)) {cs : List (K × Trie K V)} (h : Sorted lt cs) :
    child k (setChild lt k' c cs) = if k' == k then c else child k cs := by
  cases c with
  | some c => exact child_put o k k' _ h
  | none =>
    simp only [setChild, child, List.find?_filter]
    cases e : k' == k with
    | true =>
      have ek := eq_of_beq e; subst ek
      simp only [ite_true, Option.map_eq_none_iff, List.find?_eq_none]
      intro x _ hx; simp at hx
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      congr 2
      funext x
      cases c : x.1 == k with
      | false => simp
      | true => rw [eq_of_beq c]; simp [beq_eq_false_iff_ne.2 (Ne.symm (beq_eq_false_iff_ne.1 e))]

omit o in
theorem mem_heads {k : K} : ∀ {L : List (List K × List V)}, k ∈ heads L ↔ ∃ ks v, (k :: ks, v) ∈ L
  | [] => by simp [heads]
  | ([], v) :: L => by simp [heads, mem_heads (L := L)]
  | (k' :: ks, v) :: L => by
    simp only [heads, List.mem_cons, List.mem_filter, mem_heads (L := L)]
    by_cases c : k = k'
    · subst c; simp only [true_or, true_iff]; exact ⟨ks, v, .inl rfl⟩
    · have : (k == k') = false := beq_eq_false_iff_ne.2 c
      simp [c, this]

omit o in
theorem heads_nodup : ∀ L : List (List K × List V), (heads L).Nodup
  | [] => List.nodup_nil
  | ([], _) :: L => heads_nodup L
  | (k :: _, _) :: L => List.nodup_cons.2 ⟨by simp, (heads_nodup L).filter _⟩

omit o in
theorem mem_tails {k : K} {ks : List K} {v : List V} {L : List (List K × List V)} : (ks, v) ∈ tails k L ↔ (k :: ks, v) ∈ L := by
  simp only [tails, List.mem_filterMap]
  constructor
  · rintro ⟨⟨l, w⟩, h, e⟩
    cases l with
    | nil => cases e
    | cons k' l =>
      simp only at e
      split at e
      · next c => cases e; rw [← eq_of_beq c]; exact h
      · cases e
  · intro h; exact ⟨_, h, by simp⟩

omit o in
theorem values_under (k : K) (ks : List K) (E : List (Entry K V)) : valuesOf eqv (under k E) ks = valuesOf eqv E (k :: ks) := by
  simp only [valuesOf]
  suffices ∀ vs, (List.filter (·.1 == ks) (under k E)).foldl (fun vs e => insertVal eqv e.2 vs) vs = (List.filter (·.1 == k :: ks) E).foldl (fun vs e => insertVal eqv e.2 vs) vs from this []
  induction E with
  | nil => exact fun _ => rfl
  | cons e E ih =>
    intro vs
    match e with
    | ([], v) => simp only [under, List.filterMap_cons, List.filter_cons]; exact ih vs
    | (k' :: l, v) =>
      simp only [under, List.filterMap_cons, List.filter_cons]
      cases c : k' == k with
      | false =>
        have : (k' :: l == k :: ks) = false := by simp [beq_eq_false_iff_ne.1 c]
        simp only [this, Bool.false_eq_true, ite_false]; exact ih vs
      | true =>
        have ek := eq_of_beq c; subst ek
        have : (k' :: l == k' :: ks) = (l == ks) := by simp
        simp only [this, ite_true, List.filter_cons]
        cases d : l == ks with
        | true => simp only [ite_true, List.foldl_cons]; exact ih _
        | false => simp only [Bool.false_eq_true, ite_false]; exact ih vs

omit o in
theorem filter_under (k : K) (ks : List K) {A B : List (Entry K V)} (h : A.filter (·.1 == k :: ks) = B.filter (·.1 == k :: ks)) :
    (under k A).filter (·.1 == ks) = (under k B).filter (·.1 == ks) := by
  have go : ∀ E : List (Entry K V), (under k E).filter (·.1 == ks) = (E.filter (·.1 == k :: ks)).map fun e => (ks, e.2) := by
    intro E
    induction E with
    | nil => rfl
    | cons e E ih =>
      match e with
      | ([], v) => simp only [under, List.filterMap_cons, List.filter_cons]; exact ih
      | (k' :: l, v) =>
        simp only [under, List.filterMap_cons, List.filter_cons]
        cases c : k' == k with
        | false =>
          have : (k' :: l == k :: ks) = false := by simp [beq_eq_false_iff_ne.1 c]
          simp only [this, Bool.false_eq_true, ite_false]; exact ih
        | true =>
          have ek := eq_of_beq c; subst ek
          have : (k' :: l == k' :: ks) = (l == ks) := by simp
          simp only [this, ite_true, List.filter_cons]
          cases d : l == ks with
          | true => simp only [ite_true, List.map_cons]; rw [eq_of_beq d]; exact congrArg _ ih
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih
  rw [go A, go B, h]

omit o [LawfulBEq K] in
theorem run_none {E : List (Entry K V)} : run lt eqv s E = none ↔ E = [] := by
  cases E with
  | nil => simp [run]
  | cons e E =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    have : ∀ (E : List (Entry K V)) (t : Trie K V), E.foldl (fun t e => some (add lt eqv s e t)) (some t) ≠ none := by
      intro E
      induction E with
      | nil => exact fun _ h => nomatch h
      | cons e E ih => exact fun t => ih _
    exact absurd h (this _ _)

omit o [LawfulBEq K] in
/-- The values that end at a node are none only where no entry ends there. -/
theorem values_nil {E : List (Entry K V)} {ks : List K} : valuesOf eqv E ks = [] ↔ E.filter (·.1 == ks) = [] := by
  simp only [valuesOf]
  cases h : E.filter (·.1 == ks) with
  | nil => simp
  | cons e l =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    exfalso
    have : ∀ (l : List (Entry K V)) (vs : List V), vs ≠ [] → l.foldl (fun vs e => insertVal eqv e.2 vs) vs ≠ [] := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons e l ih =>
        intro vs _
        obtain ⟨w, ws, h⟩ := insertVal_cons eqv e.2 vs
        rw [List.foldl_cons]
        exact ih _ (by show insertVal eqv e.2 vs ≠ []; rw [h]; exact List.cons_ne_nil w ws)
    exact this l (insertVal eqv e.2 []) (by simp [insertVal]) h

theorem child_run (k : K) (E : List (Entry K V)) : child k (((run lt eqv s E).map view).getD ([], [])).2 = run lt eqv s (under k E) := by
  cases h : run lt eqv s E with
  | some t => exact (node_is eqv s o E t h).2 k
  | none => rw [(run_none eqv s).1 h]; rfl

theorem values_run (E : List (Entry K V)) : (((run lt eqv s E).map view).getD ([], [])).1 = valuesOf eqv E [] := by
  cases h : run lt eqv s E with
  | some t => exact (node_is eqv s o E t h).1
  | none => rw [(run_none eqv s).1 h]; rfl

theorem sorted_run (E : List (Entry K V)) : Sorted lt (((run lt eqv s E).map view).getD ([], [])).2 := by
  cases h : run lt eqv s E with
  | some t => exact (view_run eqv s o E t h).2.1
  | none => exact List.Pairwise.nil

/-- How a node is kept goes by its values and children alone, but in `Style.suffixes`: there the path of one entry is a `.suffix`, and that of two of which the one took the other's
place is none. -/
theorem kept_so (hs : s ≠ .suffixes) (E : List (Entry K V)) : ∀ t, run lt eqv s E = some t → t = form (s != .nodes) (view t) ∧ view t ≠ ([], []) := by
  suffices ∀ (E : List (Entry K V)) (x : Option (Trie K V)), (∀ t, x = some t → t = form (s != .nodes) (view t) ∧ view t ≠ ([], [])) →
      ∀ t, E.foldl (fun t e => some (add lt eqv s e t)) x = some t → t = form (s != .nodes) (view t) ∧ view t ≠ ([], []) from this E none fun _ h => nomatch h
  intro E
  induction E with
  | nil => exact fun x h t ht => h t ht
  | cons e E ih =>
    intro x h t ht
    refine ih _ (fun u hu => ?_) t ht
    cases hu
    have v := view_add eqv s o e x
    have some_there : view (add lt eqv s e x) ≠ ([], []) := by
      rw [v]
      match e with
      | ([], w) => obtain ⟨a, b, h⟩ := insertVal_cons eqv w ((x.map view).getD ([], [])).1; simp [step, h]
      | (k :: ks, w) =>
        simp only [step, ne_eq, Prod.mk.injEq, not_and]
        intro _ h
        generalize ((x.map view).getD ([], [])).2 = cs at h
        cases cs with
        | nil => simp [put] at h
        | cons y cs => simp only [put] at h; split at h <;> (try split at h) <;> cases h
    refine ⟨?_, some_there⟩
    cases x with
    | none =>
      match e with
      | ([], w) => cases s <;> first | rfl | exact absurd rfl hs
      | (k :: ks, w) => cases s <;> first | rfl | exact absurd rfl hs
    | some u =>
      obtain ⟨h1, h2⟩ := h u rfl
      have ins : add lt eqv s e (some u) = form (along e.1 u) (step lt eqv s e (view u)) := insert_eq eqv s o e.2 e.1 u
      rw [ins, view_form]
      cases a : along e.1 u with
      | true =>
        have : (s != .nodes) = true := by
          cases s with
          | nodes =>
            rw [h1] at a
            match hv : view u with
            | (vs, cs) => rw [hv] at a; rw [show ((Style.nodes != Style.nodes) = false) from rfl, form_false, along_node] at a; cases a
          | chains => rfl
          | suffixes => rfl
        rw [this]
      | false =>
        -- it goes on along no chain: so there are values, or two children, or it's `nodes`
        cases hn : (s != .nodes) with
        | false => rfl
        | true =>
          rw [hn] at h1
          match e, u, h1, h2, a with
          | ([], w), u, _, _, _ =>
            obtain ⟨x, xs, h⟩ := insertVal_cons eqv w (view u).1
            simp only [step, h, form_node]
          | (k :: ks, w), u, h1, h2, a =>
            match hv : view u with
            | (y :: ys, cs) => simp only [step, form_node]
            | ([], []) => exact absurd hv h2
            | ([], y :: z :: cs) =>
              simp only [step, put]
              split
              · split <;> (try split) <;> rfl
              · split <;> rfl
            | ([], [(k', c)]) =>
              rw [hv] at h1
              have eu : u = .chain k' c := h1
              subst eu
              have ne : k ≠ k' := by simpa [along] using a
              simp only [step, put_other o ne]
              split <;> rfl

theorem run_is_close (hs : s ≠ .suffixes) (E : List (Entry K V)) :
    run lt eqv s E = close s (((run lt eqv s E).map view).getD ([], [])).1 (((run lt eqv s E).map view).getD ([], [])).2 := by
  cases h : run lt eqv s E with
  | none => rfl
  | some t =>
    obtain ⟨a, b⟩ := kept_so eqv s o hs E t h
    simp only [Option.map_some, Option.getD_some, close]
    have : ((view t).1.isEmpty && (view t).2.isEmpty) = false := by
      cases c : (view t).1.isEmpty && (view t).2.isEmpty with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at c
        exact absurd (Prod.ext c.1 c.2) b
    rw [this]
    exact congrArg some a

/-- What becomes of the children when some of them are made anew, each once. -/
theorem child_fold (f : K → Option (Trie K V) → Option (Trie K V)) (k : K) : ∀ (H : List K) (cs : List (K × Trie K V)), H.Nodup → Sorted lt cs →
    Sorted lt (H.foldl (fun cs k => setChild lt k (f k (child k cs)) cs) cs) ∧
    child k (H.foldl (fun cs k => setChild lt k (f k (child k cs)) cs) cs) = if k ∈ H then f k (child k cs) else child k cs := by
  intro H
  induction H with
  | nil => intro cs _ h; exact ⟨h, by simp⟩
  | cons h H ih =>
    intro cs nd so
    have ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.foldl_cons]
    obtain ⟨a, b⟩ := ih (setChild lt h (f h (child h cs)) cs) n2 (setChild_sorted o _ _ so)
    refine ⟨a, ?_⟩
    rw [b, child_setChild o _ _ _ so]
    by_cases e : h = k
    · subst e; simp [n1]
    · have : (h == k) = false := beq_eq_false_iff_ne.2 e
      simp [this, Ne.symm e]

omit [LawfulBEq K] o in
theorem fun_sorted {f : K → Option (Trie K V) → Option (Trie K V)} {H : List K} {cs : List (K × Trie K V)} {P : K → Prop}
    (h : ∀ k, Sorted lt (H.foldl (fun cs k => setChild lt k (f k (child k cs)) cs) cs) ∧ P k) (so : Sorted lt cs) :
    Sorted lt (H.foldl (fun cs k => setChild lt k (f k (child k cs)) cs) cs) := by
  cases H with
  | nil => exact so
  | cons k _ => exact (h k).1

/-- **Theorem.** The tree of a file with the entries `A`, in which the leaves `L` are made anew as the entries `B` have them, is that of a file with the entries `B`, if every
other list of keys has the same entries in both, in the same order. -/
theorem exch_is (hs : s ≠ .suffixes) : ∀ (n : Nat) (L : List (List K × List V)) (A B : List (Entry K V)), (∀ l ∈ L, l.1.length ≤ n) →
    (∀ l ∈ L, l.2 = valuesOf eqv B l.1) → (∀ ks, (∀ v, (ks, v) ∉ L) → A.filter (·.1 == ks) = B.filter (·.1 == ks)) →
    exch lt s n L (run lt eqv s A) = run lt eqv s B := by
  -- the values that end here
  have here : ∀ (L : List (List K × List V)) (A B : List (Entry K V)), (∀ l ∈ L, l.2 = valuesOf eqv B l.1) →
      (∀ ks, (∀ v, (ks, v) ∉ L) → A.filter (·.1 == ks) = B.filter (·.1 == ks)) →
      (match L.find? (·.1.isEmpty) with | some l => l.2 | none => (((run lt eqv s A).map view).getD ([], [])).1) = (((run lt eqv s B).map view).getD ([], [])).1 := by
    intro L A B vals others
    rw [values_run eqv s o, values_run eqv s o]
    cases h : L.find? (·.1.isEmpty) with
    | some l =>
      have e : l.1 = [] := List.isEmpty_iff.1 (by simpa using List.find?_some h)
      have := vals l (List.mem_of_find?_eq_some h)
      rw [e] at this; exact this
    | none =>
      rw [List.find?_eq_none] at h
      have := others [] fun v hv => absurd (h _ hv) (by simp)
      simp only [valuesOf, this]
  -- a child that no leaf goes to
  have child_same : ∀ (L : List (List K × List V)) (A B : List (Entry K V)) (k : K), (∀ ks, (∀ v, (ks, v) ∉ L) → A.filter (·.1 == ks) = B.filter (·.1 == ks)) →
      k ∉ heads L → run lt eqv s (under k A) = run lt eqv s (under k B) := fun L A B k others hk =>
    goes_by_own_entries eqv s o fun ks => filter_under k ks (others _ fun v hv => hk (mem_heads.2 ⟨ks, v, hv⟩))
  intro n
  induction n with
  | zero =>
    intro L A B len vals others
    have none_there : ∀ k, k ∉ heads L := fun k hk => by
      obtain ⟨ks, v, h⟩ := mem_heads.1 hk
      have := len _ h; simp at this
    rw [run_is_close eqv s o hs B]
    simp only [exch]
    rw [here L A B vals others]
    congr 1
    refine same_children o (sorted_run eqv s o A) (sorted_run eqv s o B) fun k => ?_
    rw [child_run eqv s o, child_run eqv s o]
    exact child_same L A B k others (none_there k)
  | succ n ih =>
    intro L A B len vals others
    rw [run_is_close eqv s o hs B]
    simp only [exch]
    rw [here L A B vals others]
    congr 1
    have made := fun k => child_fold o (fun k c => exch lt s n (tails k L) c) k _ _ (heads_nodup L) (sorted_run eqv s o A)
    refine same_children o (fun_sorted made (sorted_run eqv s o A)) (sorted_run eqv s o B) fun k => ?_
    rw [(made k).2, child_run eqv s o, child_run eqv s o]
    by_cases hk : k ∈ heads L
    · rw [ite_eq_left_iff.2 (fun h => absurd hk h)]
      refine ih (tails k L) (under k A) (under k B) (fun l hl => ?_) (fun l hl => ?_) fun ks hks => ?_
      · have := len _ (mem_tails.1 hl); simpa using this
      · rw [values_under]; exact vals _ (mem_tails.1 hl)
      · exact filter_under k ks (others _ fun v hv => hks v (mem_tails.2 hv))
    · rw [ite_eq_right_iff.2 (fun h => absurd h hk)]
      exact child_same L A B k others hk

end

/-- **Control: a list of keys that isn't said to be another.** The tree keeps the old values there. -/
theorem bug_not_said : exch (K := Nat) (V := Nat) (· < ·) .chains 1 [] (run (· < ·) (· == ·) .chains [([1], 7)]) ≠ run (· < ·) (· == ·) .chains [([1], 7), ([1], 8)] := by
  intro h
  have := congrArg (fun t => (nodeAt [1] t).map fun t => (view t).1) h
  revert this
  decide

/-- **Control: two entries with the same keys, in another order.** -/
theorem bug_turned : (run (K := Nat) (V := Nat) (· < ·) (· == ·) .chains [([1, 2], 7), ([1, 2], 8)]).map (fun t => (nodeAt [1, 2] (some t)).map fun t => (view t).1) = some (some [7, 8]) ∧
    (run (K := Nat) (V := Nat) (· < ·) (· == ·) .chains [([1, 2], 8), ([1, 2], 7)]).map (fun t => (nodeAt [1, 2] (some t)).map fun t => (view t).1) = some (some [8, 7]) := by decide

/-- **Control: an entry that was written over still has its place.** Without the first one the last one stands elsewhere, though all that's left is the same. -/
theorem bug_equal : let eqv := fun (a b : Nat × Nat) => a.1 == b.1
    (run (K := Nat) (· < ·) eqv .chains [([1], (5, 0)), ([1], (6, 0)), ([1], (5, 1))]).map (fun t => (nodeAt [1] (some t)).map fun t => (view t).1) = some (some [(5, 1), (6, 0)]) ∧
    (run (K := Nat) (· < ·) eqv .chains [([1], (6, 0)), ([1], (5, 1))]).map (fun t => (nodeAt [1] (some t)).map fun t => (view t).1) = some (some [(6, 0), (5, 1)]) := by decide

open Lean Meta DiscrTree

/-! ## Lean's own order of keys is an `Order` -/

theorem aux_eq : ∀ {a b : Name}, a.quickCmpAux b = .eq → a = b
  | .anonymous, .anonymous, _ => rfl
  | .anonymous, .str .., h => by simp [Name.quickCmpAux] at h
  | .anonymous, .num .., h => by simp [Name.quickCmpAux] at h
  | .str .., .anonymous, h => by simp [Name.quickCmpAux] at h
  | .num .., .anonymous, h => by simp [Name.quickCmpAux] at h
  | .num .., .str .., h => by simp [Name.quickCmpAux] at h
  | .str .., .num .., h => by simp [Name.quickCmpAux] at h
  | .str p s, .str q t, h => by
    simp only [Name.quickCmpAux] at h
    split at h
    · next c => rw [Std.LawfulEqOrd.eq_of_compare c, aux_eq h]
    · next c => exact absurd h c
  | .num p s, .num q t, h => by
    simp only [Name.quickCmpAux] at h
    split at h
    · next c => rw [Std.LawfulEqOrd.eq_of_compare c, aux_eq h]
    · next c => exact absurd h c

theorem aux_swap : ∀ (a b : Name), a.quickCmpAux b = (b.quickCmpAux a).swap
  | .anonymous, .anonymous => rfl
  | .anonymous, .str .. => rfl
  | .anonymous, .num .. => rfl
  | .str .., .anonymous => rfl
  | .num .., .anonymous => rfl
  | .num .., .str .. => rfl
  | .str .., .num .. => rfl
  | .str p s, .str q t => by
    simp only [Name.quickCmpAux]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := s) (b := t)]
    cases compare t s <;> simp [Ordering.swap, aux_swap p q]
  | .num p s, .num q t => by
    simp only [Name.quickCmpAux]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := s) (b := t)]
    cases compare t s <;> simp [Ordering.swap, aux_swap p q]

theorem aux_trans : ∀ {a b c : Name}, a.quickCmpAux b = .lt → b.quickCmpAux c = .lt → a.quickCmpAux c = .lt
  | .anonymous, b, .anonymous, h, k => by cases b <;> simp [Name.quickCmpAux] at h k
  | .anonymous, _, .str .., _, _ => rfl
  | .anonymous, _, .num .., _, _ => rfl
  | .str .., .anonymous, _, h, _ => by simp [Name.quickCmpAux] at h
  | .num .., .anonymous, _, h, _ => by simp [Name.quickCmpAux] at h
  | .str .., .num .., _, h, _ => by simp [Name.quickCmpAux] at h
  | .str .., .str .., .anonymous, _, k => by simp [Name.quickCmpAux] at k
  | .str .., .str .., .num .., _, k => by simp [Name.quickCmpAux] at k
  | .num .., .str .., .anonymous, _, k => by simp [Name.quickCmpAux] at k
  | .num .., .str .., .num .., _, k => by simp [Name.quickCmpAux] at k
  | .num .., .num .., .anonymous, _, k => by simp [Name.quickCmpAux] at k
  | .num .., _, .str .., _, _ => rfl
  | .str p s, .str q t, .str r u, h, k => by
    simp only [Name.quickCmpAux] at h k ⊢
    cases c : compare s t with
    | eq =>
      have e := Std.LawfulEqOrd.eq_of_compare c; subst e
      rw [c] at h
      cases d : compare s u with
      | eq => rw [d] at k; exact aux_trans h k
      | lt => rfl
      | gt => rw [d] at k; exact k
    | lt =>
      cases d : compare t u with
      | eq => have e := Std.LawfulEqOrd.eq_of_compare d; subst e; rw [c]
      | lt => rw [Std.TransCmp.lt_trans c d]
      | gt => rw [d] at k; cases k
    | gt => rw [c] at h; cases h
  | .num p s, .num q t, .num r u, h, k => by
    simp only [Name.quickCmpAux] at h k ⊢
    cases c : compare s t with
    | eq =>
      have e := Std.LawfulEqOrd.eq_of_compare c; subst e
      rw [c] at h
      cases d : compare s u with
      | eq => rw [d] at k; exact aux_trans h k
      | lt => rfl
      | gt => rw [d] at k; exact k
    | lt =>
      cases d : compare t u with
      | eq => have e := Std.LawfulEqOrd.eq_of_compare d; subst e; rw [c]
      | lt => rw [Std.TransCmp.lt_trans c d]
      | gt => rw [d] at k; cases k
    | gt => rw [c] at h; cases h

theorem names : Order Name.quickLt where
  irrefl a := by
    have : a.quickCmpAux a = .eq := by
      have := aux_swap a a
      cases c : a.quickCmpAux a <;> rw [c] at this <;> first | rfl | cases this
    simp [Name.quickLt, Name.quickCmp, Std.ReflCmp.compare_self, this]
  trans {a b c} h k := by
    simp only [Name.quickLt, Name.quickCmp, beq_iff_eq] at h k ⊢
    cases x : compare a.hash b.hash with
    | eq =>
      have e := Std.LawfulEqOrd.eq_of_compare x
      rw [x] at h
      rw [← e] at k
      cases y : compare a.hash c.hash with
      | eq => rw [y] at k; exact aux_trans h k
      | lt => rfl
      | gt => rw [y] at k; exact k
    | lt =>
      cases y : compare b.hash c.hash with
      | eq => have e := Std.LawfulEqOrd.eq_of_compare y; rw [← e, x]
      | lt => rw [Std.TransCmp.lt_trans x y]
      | gt => rw [y] at k; cases k
    | gt => rw [x] at h; cases h
  total {a b} h k := by
    simp only [Name.quickLt, Name.quickCmp, beq_eq_false_iff_ne, ne_eq] at h k
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b.hash) (b := a.hash), aux_swap b a] at k
    cases x : compare a.hash b.hash with
    | eq =>
      rw [x] at h k
      cases y : a.quickCmpAux b with
      | eq => exact aux_eq y
      | lt => exact absurd y h
      | gt => simp only [Ordering.swap, y] at k; exact absurd trivial k
    | lt => rw [x] at h; exact absurd rfl h
    | gt => rw [x] at k; exact absurd rfl k

theorem lits : Order Literal.lt where
  irrefl a := by
    cases a with
    | natVal v => simp [Literal.lt]
    | strVal v => exact decide_eq_false (Std.lt_irrefl (a := v))
  trans {a b c} h k := by
    match a, b, c with
    | .natVal a, .natVal b, .natVal c => simp only [Literal.lt, decide_eq_true_eq] at h k ⊢; omega
    | .natVal _, .natVal _, .strVal _ => rfl
    | .natVal _, .strVal _, .natVal _ => cases k
    | .natVal _, .strVal _, .strVal _ => rfl
    | .strVal _, .natVal _, _ => cases h
    | .strVal _, .strVal _, .natVal _ => cases k
    | .strVal _, .strVal _, .strVal _ => simp only [Literal.lt, decide_eq_true_eq] at h k ⊢; exact Std.lt_trans h k
  total {a b} h k := by
    match a, b with
    | .natVal a, .natVal b => simp only [Literal.lt, decide_eq_false_iff_not] at h k; congr 1; omega
    | .natVal _, .strVal _ => cases h
    | .strVal _, .natVal _ => cases k
    | .strVal a, .strVal b => simp only [Literal.lt, decide_eq_false_iff_not] at h k; congr 1; exact Std.le_antisymm (Std.not_lt.1 k) (Std.not_lt.1 h)

instance : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg _ (eq_of_beq (α := Name) h)
  rfl {a} := by cases a; exact beq_self_eq_true (α := Name) _

instance : LawfulBEq Literal where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | exact congrArg _ (eq_of_beq (α := Nat) h) | exact congrArg _ (eq_of_beq (α := String) h) | cases h
  rfl {a} := by cases a <;> first | exact beq_self_eq_true (α := Nat) _ | exact beq_self_eq_true (α := String) _

instance : LawfulBEq Key where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, instBEqKey.beq, Bool.and_eq_true, reduceCtorEq] at h <;> try rfl
    · exact congrArg _ (eq_of_beq (α := Literal) h)
    · obtain ⟨x, y⟩ := h; rw [eq_of_beq (α := FVarId) x, eq_of_beq (α := Nat) y]
    · obtain ⟨x, y⟩ := h; rw [eq_of_beq (α := Name) x, eq_of_beq (α := Nat) y]
    · obtain ⟨x, y, z⟩ := h; rw [eq_of_beq (α := Name) x, eq_of_beq (α := Nat) y, eq_of_beq (α := Nat) z]
  rfl {a} := by
    cases a with
    | lit v => exact beq_self_eq_true (α := Literal) v
    | fvar n x => exact Bool.and_eq_true_iff.2 ⟨beq_self_eq_true (α := FVarId) n, beq_self_eq_true (α := Nat) x⟩
    | const n x => exact Bool.and_eq_true_iff.2 ⟨beq_self_eq_true (α := Name) n, beq_self_eq_true (α := Nat) x⟩
    | proj n i x =>
      exact Bool.and_eq_true_iff.2 ⟨beq_self_eq_true (α := Name) n, Bool.and_eq_true_iff.2 ⟨beq_self_eq_true (α := Nat) i, beq_self_eq_true (α := Nat) x⟩⟩
    | _ => rfl

theorem lt_idx {a b : Key} (h : Key.lt a b = true) : a.ctorIdx ≤ b.ctorIdx := by
  cases a <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt (of_decide_eq_true h)
theorem lt_of_idx {a b : Key} (h : a.ctorIdx < b.ctorIdx) : Key.lt a b = true := by
  cases a <;> cases b <;> first | exact decide_eq_true h | exact absurd h (Nat.lt_irrefl _)

/-- Names first, then numbers. -/
theorem name_nat {n n' n'' : Name} {a a' a'' : Nat} (h : (n.quickLt n' || (n == n' && decide (a < a'))) = true) (k : (n'.quickLt n'' || (n' == n'' && decide (a' < a''))) = true) :
    (n.quickLt n'' || (n == n'' && decide (a < a''))) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h k ⊢
  rcases h with h | ⟨rfl, h⟩
  · rcases k with k | ⟨rfl, _⟩
    · exact .inl (names.trans h k)
    · exact .inl h
  · rcases k with k | ⟨rfl, k⟩
    · exact .inl k
    · exact .inr ⟨rfl, by omega⟩

theorem name_nat_total {n n' : Name} {a a' : Nat} (h : (n.quickLt n' || (n == n' && decide (a < a'))) = false) (k : (n'.quickLt n || (n' == n && decide (a' < a))) = false) :
    n = n' ∧ a = a' := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h k
  have e := names.total h.1 k.1
  subst e
  refine ⟨rfl, ?_⟩
  rcases h.2 with x | x
  · exact absurd rfl x
  · rcases k.2 with y | y
    · exact absurd rfl y
    · omega

theorem fvar_name (n n' : FVarId) : (n == n') = (n.name == n'.name) := rfl

theorem star_lt : Key.lt .star .star = false := by simp [Key.lt]
theorem other_lt : Key.lt .other .other = false := by simp [Key.lt]
theorem arrow_lt : Key.lt .arrow .arrow = false := by simp [Key.lt]

theorem proj_trans {s s' s'' : Name} {i i' i'' x x' x'' : Nat} (h : Key.lt (.proj s i x) (.proj s' i' x') = true) (k : Key.lt (.proj s' i' x') (.proj s'' i'' x'') = true) :
    Key.lt (.proj s i x) (.proj s'' i'' x'') = true := by
  simp only [Key.lt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h k ⊢
  rcases h with (h | ⟨rfl, h⟩) | ⟨⟨rfl, rfl⟩, h⟩ <;> rcases k with (k | ⟨rfl, k⟩) | ⟨⟨rfl, rfl⟩, k⟩
  · exact .inl (.inl (names.trans h k))
  · exact .inl (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inl k)
  · exact .inl (.inr ⟨rfl, by omega⟩)
  · exact .inl (.inr ⟨rfl, h⟩)
  · exact .inl (.inl k)
  · exact .inl (.inr ⟨rfl, k⟩)
  · exact .inr ⟨⟨rfl, rfl⟩, by omega⟩

theorem proj_total {s s' : Name} {i i' x x' : Nat} (h : Key.lt (.proj s i x) (.proj s' i' x') = false) (k : Key.lt (.proj s' i' x') (.proj s i x) = false) :
    Key.proj s i x = .proj s' i' x' := by
  simp only [Key.lt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h k
  have e := names.total h.1.1 k.1.1
  subst e
  obtain ⟨⟨_, a | a⟩, b⟩ := h
  · exact absurd rfl a
  obtain ⟨⟨_, c | c⟩, d⟩ := k
  · exact absurd rfl c
  have e : i = i' := by omega
  subst e
  rcases b with (b | b) | b
  · exact absurd rfl b
  · exact absurd rfl b
  rcases d with (d | d) | d
  · exact absurd rfl d
  · exact absurd rfl d
  have e : x = x' := by omega
  subst e; rfl

/-- **Theorem.** Lean's `Key.lt` is a strict total order. -/
theorem keys : Order Key.lt where
  irrefl a := by
    cases a with
    | lit v => exact decide_eq_false fun h => Bool.false_ne_true ((lits.irrefl v).symm.trans h)
    | fvar n x => simp [Key.lt, names.irrefl]
    | const n x => simp [Key.lt, names.irrefl]
    | proj n i x => simp [Key.lt, names.irrefl]
    | _ => simp [Key.lt]
  trans {a b c} h k := by
    by_cases i : a.ctorIdx < c.ctorIdx
    · exact lt_of_idx i
    · have x := lt_idx h; have y := lt_idx k
      have e : a.ctorIdx = b.ctorIdx := by omega
      have e' : b.ctorIdx = c.ctorIdx := by omega
      clear i x y
      cases a with
      | star => cases b <;> first | (rw [star_lt] at h; cases h) | cases e
      | other => cases b <;> first | (rw [other_lt] at h; cases h) | cases e
      | arrow => cases b <;> first | (rw [arrow_lt] at h; cases h) | cases e
      | lit u => cases b with
        | lit v => cases c with
          | lit w => exact decide_eq_true (lits.trans (of_decide_eq_true h) (of_decide_eq_true k))
          | _ => cases e'
        | _ => cases e
      | fvar n x => cases b with
        | fvar n' x' => cases c with
          | fvar n'' x'' => simp only [Key.lt, fvar_name] at h k ⊢; exact name_nat h k
          | _ => cases e'
        | _ => cases e
      | const n x => cases b with
        | const n' x' => cases c with
          | const n'' x'' => exact name_nat h k
          | _ => cases e'
        | _ => cases e
      | proj s i x => cases b with
        | proj s' i' x' => cases c with
          | proj s'' i'' x'' => exact proj_trans h k
          | _ => cases e'
        | _ => cases e
  total {a b} h k := by
    have x : ¬ a.ctorIdx < b.ctorIdx := fun i => by rw [lt_of_idx i] at h; cases h
    have y : ¬ b.ctorIdx < a.ctorIdx := fun i => by rw [lt_of_idx i] at k; cases k
    have e : a.ctorIdx = b.ctorIdx := by omega
    clear x y
    cases a with
    | star => cases b <;> first | rfl | cases e
    | other => cases b <;> first | rfl | cases e
    | arrow => cases b <;> first | rfl | cases e
    | lit u => cases b with
      | lit v => exact congrArg _ (lits.total (Bool.eq_false_iff.2 fun x => of_decide_eq_false h x) (Bool.eq_false_iff.2 fun x => of_decide_eq_false k x))
      | _ => cases e
    | fvar n x => cases b with
      | fvar n' x' =>
        simp only [Key.lt, fvar_name] at h k
        obtain ⟨same, rfl⟩ := name_nat_total h k
        cases n with | mk n => cases n' with | mk n' => exact congrArg (fun n => Key.fvar ⟨n⟩ x) same
      | _ => cases e
    | const n x => cases b with
      | const n' x' => obtain ⟨rfl, rfl⟩ := name_nat_total h k; rfl
      | _ => cases e
    | proj s i x => cases b with
      | proj s' i' x' => exact proj_total h k
      | _ => cases e

/-! ## Lean's own `insertKeyValue` beside this one

`put` stands for `binInsertM`, and `insert` for `insertAux`: read off, not proved. So here both make trees of the same entries, by chance, and every node is compared. -/

/-- What a path of one entry is in this version of Lean. -/
def style : Style := if Lean.version.minor < 36 then .nodes else if Lean.version.minor < 37 then .chains else .suffixes

/-- A value whose `==` doesn't tell all apart, as a lemma's: by its name, not by what else it has. -/
structure Val where
  name : Nat
  at_ : Nat
deriving Repr, DecidableEq, Inhabited
instance : BEq Val := ⟨fun a b => a.name == b.name⟩

instance : Inhabited (Trie Key Val) := ⟨.node [] []⟩

-- `ofLean`: Lean's node as this file's, with all that a program can tell by matching on it.
run_cmd do
  let its := if Lean.version.minor < 36 then "" else if Lean.version.minor < 37 then " | .chain k c => .chain k (ofLean c)" else
    " | .chain k c => .chain k (ofLean c) | .suffix ks i v => .suffix (ks.toList.drop i) v | .lazy t => ofLean t.get"
  let text := s!"partial def ofLean : DiscrTree.Trie Val → Trie Key Val | .node vs cs => .node vs.toList (cs.toList.map fun (k, c) => (k, ofLean c)){its}"
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => Elab.Command.elabCommand stx
  | .error e => throwError e

/-- Lean 4.37's import: each module makes its trees, and they're merged. In all others each entry is inserted. -/
def ofModules (mods : List (List (Entry Key Val))) : DiscrTree Val :=
  mods.flatten.foldl (fun (d : DiscrTree Val) e => d.insertKeyValue e.1.toArray e.2) {}
run_cmd do
  if Lean.version.minor ≥ 37 then
    let text := "@[implemented_by ofModules] def ofModules' (mods : List (List (Entry Key Val))) : DiscrTree Val := .ofModuleRoots (mods.map fun E => DiscrTree.moduleRootsOf (E.map fun e => (e.1.toArray, e.2)).toArray).toArray"
    let text := text.replace "@[implemented_by ofModules] " ""
    match Parser.runParserCategory (← getEnv) `command text with
    | .ok stx => Elab.Command.elabCommand stx
    | .error e => throwError e
  else
    match Parser.runParserCategory (← getEnv) `command "def ofModules' := ofModules" with
    | .ok stx => Elab.Command.elabCommand stx
    | .error e => throwError e

partial def same : Trie Key Val → Trie Key Val → Bool
  | .chain k c, .chain k' c' => k == k' && same c c'
  | .node vs cs, .node vs' cs' => decide (vs = vs') && cs.length == cs'.length && (cs.zip cs').all fun ((k, c), (k', c')) => k == k' && same c c'
  | .suffix ks v, .suffix ks' v' => ks == ks' && decide (v = v')
  | _, _ => false

def someKeys : Array Key := #[.star, .other, .arrow, .lit (.natVal 3), .lit (.natVal 4), .lit (.strVal "a"), .lit (.strVal "b"), .fvar ⟨`x⟩ 0, .fvar ⟨`x⟩ 1, .fvar ⟨`y⟩ 0,
  .const `f 0, .const `f 1, .const `g 0, .const (.num `f 2) 0, .const (.str (.num .anonymous 1) "f") 2, .const .anonymous 0, .proj `P 0 0, .proj `P 0 1, .proj `P 1 0, .proj `Q 0 0]

/-- A list of entries by chance: `n` of them, of at most `long` keys, out of the first `wide`. -/
def chance (g : StdGen) (n long wide : Nat) : List (Entry Key Val) × StdGen := Id.run do
  let mut g := g
  let mut all := []
  for i in [0:n] do
    let (l, g1) := randNat g 1 long
    let mut ks := []
    g := g1
    for _ in [0:l] do
      let (k, g2) := randNat g 0 (wide - 1)
      ks := someKeys[k]! :: ks
      g := g2
    let (v, g3) := randNat g 0 (n / 2)
    all := (ks, ⟨v, i⟩) :: all
    g := g3
  return (all, g)

/-- Lean's tree of the entries beside the model's, for each first key. -/
def compared (d : DiscrTree Val) (E : List (Entry Key Val)) : Bool × Nat := Id.run do
  let mut right := true
  let mut nodes := 0
  for k in someKeys do
    let mine := run Key.lt (· == ·) style (under k E)
    match d.root.find? k, mine with
    | none, none => pure ()
    | some t, some m => right := right && same (ofLean t) m; nodes := nodes + 1
    | _, _ => right := false
  return (right, nodes)

/-! ### The map by the first key

`d.root` is filed by `alter`, so its order goes by each first key's last entry (`Nodes.lean`: `made_anew`, `order_of_alters`). That's run here on trees that Lean's own
`insertKeyValue` has made, the map node by node: beside one into which each first key is inserted once, with its tree, in the order of the first keys' last entries. -/

/-- The first keys of `E`, in the order of their last entries. -/
def firstKeys (E : List (Entry Key Val)) : List Key :=
  E.reverse.foldl (fun (l : List Key) e => match e.1 with | k :: _ => if l.any (· == k) then l else k :: l | [] => l) []

partial def sameNode (same : β → β → Bool) : PersistentHashMap.Node Key β → PersistentHashMap.Node Key β → Bool
  | .entries es, .entries fs => es.size == fs.size && (es.zip fs).all fun
    | (.entry k v, .entry k' v') => k == k' && same v v'
    | (.ref n, .ref n') => sameNode same n n'
    | (.null, .null) => true
    | _ => false
  | .collision ks vs _, .collision ks' vs' _ => ks.size == ks'.size && (ks.zip ks').all (fun (k, k') => k == k') && (vs.zip vs').all fun (v, v') => same v v'
  | _, _ => false

/-- Whether `d`'s map is the one with each first key inserted once, in that order; and in the order of the first keys' first entries, the control. -/
def filed (d : DiscrTree Val) (E : List (Entry Key Val)) : Bool × Bool := Id.run do
  let is (order : List Key) : Bool := Id.run do
    let mut m : PersistentHashMap Key (DiscrTree.Trie Val) := {}
    for k in order do
      match d.root.find? k with
      | some t => m := m.insert k t
      | none => return false
    return sameNode (fun a b => same (ofLean a) (ofLean b)) d.root.root m.root
  let first := (E.foldl (fun (l : List Key) e => match e.1 with | k :: _ => if l.any (· == k) then l else k :: l | [] => l) []).reverse
  (is (firstKeys E), is first)

/-- First keys whose hashes share all the digits that the map goes by: they stand in one list, where their order can be seen. -/
def alike : Array Key := Id.run do
  let mut byHash : Std.HashMap UInt64 (List Key) := {}
  let mut found := #[]
  for i in [0:60000] do
    let k := Key.lit (.natVal i)
    let h := hash k % (1 <<< 15)
    let l := k :: byHash.getD h []
    byHash := byHash.insert h l
    if l.length == 4 then found := found ++ l.toArray
    if found.size ≥ 12 then break
  return found

/-- How many of `n` lists of entries have another map: by the last entries, and by the first ones, the control. -/
def files (n seed : Nat) : Nat × Nat × Nat := Id.run do
  let mut g := mkStdGen seed
  let keys := alike
  let mut bad := 0
  let mut merged := 0
  let mut control := 0
  for i in [0:n] do
    let (E, g') := chance g (1 + i % 30) (1 + i % 3) (2 + i % 19)
    g := g'
    -- (every other list has first keys of one place)
    let mut es := []
    for e in E do
      let (r, g1) := randNat g 0 (keys.size - 1)
      g := g1
      es := (if i % 2 == 0 then keys[r]! :: e.1 else e.1, e.2) :: es
    let (right, other) := filed (ofModules [es]) es
    unless right do bad := bad + 1
    unless other do control := control + 1
    let mods := if es.length < 3 then [es] else [es.take (es.length / 3), (es.drop (es.length / 3)).take (es.length / 3), es.drop (2 * (es.length / 3))]
    unless (filed (ofModules' mods) es).1 do merged := merged + 1
  return (bad, merged, control)

#eval files 4000 11
#guard let (bad, merged, control) := files 4000 11; alike.size ≥ 12 && bad + merged == 0 && control > 1000

/-- How many of `n` lists of entries give another tree: Lean's, the one that its import merges of three modules, and one by another order; the control; and how many trees there were. -/
def tries (n : Nat) (seed : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut g := mkStdGen seed
  let mut bad := 0
  let mut roots := 0
  let mut turned := 0
  let mut merged := 0
  let mut control := 0
  for i in [0:n] do
    let (E, g') := chance g (1 + i % 24) (1 + i % 5) (2 + i % 19)
    g := g'
    let (right, r) := compared (ofModules [E]) E
    unless right do bad := bad + 1
    -- the same entries in three modules
    let mods := [E.take (E.length / 3), (E.drop (E.length / 3)).take (E.length / 3), E.drop (2 * (E.length / 3))]
    let mods := if E.length < 3 then [E] else mods
    unless (compared (ofModules' mods) E).1 do merged := merged + 1
    -- (control: with the modules the other way round it has to differ now and then)
    unless (compared (ofModules' mods.reverse) E).1 do control := control + 1
    roots := roots + r
    -- and what the theorem says: another order that keeps each key's own entries in theirs
    let other := E.mergeSort fun a b => a.1.length ≤ b.1.length
    for k in someKeys do
      match run Key.lt (· == ·) style (under k E), run Key.lt (· == ·) style (under k other) with
      | none, none => pure ()
      | some a, some b => unless same a b do turned := turned + 1
      | _, _ => turned := turned + 1
  return (bad, merged, turned, control, roots)

#eval tries 4000 7
#guard let (bad, merged, turned, control, _) := tries 4000 7; bad + merged + turned == 0 && control > 1000

#print axioms keys
#print axioms goes_by_own_entries
#print axioms node_is
#print axioms taken
#print axioms exch_is
end KeyTrees
