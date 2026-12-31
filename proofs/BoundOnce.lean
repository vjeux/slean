/-!
# What all recursors of an inductive block bind is made once (`slean-kernel/src/nbe/block.rs`, spec 014 FR50)

The type of each recursor of a block, and each of its rules, binds the same variables first: the block's parameters, its motives and its minor premises. To bind a variable is to abstract the
ones before it out of its type. Lean's kernel does that anew for every recursor and every rule, so with `n` constructors it goes through `n` premises for each of `n` rules. slean does it once
for the block (`BlockTc::outer`), and `BlockTc::mk_binding` takes these types from there. This file says that nothing else comes of it:

* `bound_once`: a binding whose first types are the ones that were made beforehand is the binding that makes them itself, whatever variables of its own come behind them.
* `a_table_finds_the_last`: where each variable stands in the list only once, the place that a table by its id has for it is the one that going through the first `k` of the list finds; so it's
  one term, whether the two bindings find their variables by a table or by going through the list (`Places::by_id`).
* `in_one_go`: to bind two lists of variables at once is to bind the inner one, and then the outer one around that, as Lean's kernel nests its calls.
* `Controls`: types made with other variables before them, or without the table's `k`, are other terms.

## What it takes for granted, and who sees to that

* **A variable's declaration stays what it is** between `outer` and the bindings (`Decl`): `BlockTc::lctx` only grows (`mk_local_decl` is the only one that writes there).
* **A walk that replaces variables does so at every place of the term**, each with the number of binders it's under (`abs`): `slean_kernel::expr::replace`, which has a memo by term and depth and is
  older than this. `tests/kernel-fuzz/inductive.lean` asks it, on random blocks beside stock Lean's kernel.
* **The store gives one id for one term** (`proofs/interner`): so equal terms, which is what's proved here, are equal ids.

A `let` variable's value isn't made beforehand, but by each binding. No parameter, motive or premise is one.

| here | in the code | as read |
|---|---|---|
| `Places.of`, `Places.byId` | `engines/slean-kernel/src/nbe/block.rs` `BlockTc::places` | `851bcdf4` |
| `Places.find`, `abs` of the first `k` | `engines/slean-kernel/src/nbe/block.rs` `Places::abstract_first` | `5c05ab48` |
| `abs`, `last` | `engines/slean-kernel/src/expr.rs` `abstract_fvars_with` | `7c67d946` |
| the same, going through the list | `engines/slean-kernel/src/expr.rs` `abstract_fvars` | `af589df8` |
| `outer` | `engines/slean-kernel/src/nbe/block.rs` `BlockTc::outer` | `0515175e` |
| `bindWith` | `engines/slean-kernel/src/nbe/block.rs` `BlockTc::mk_binding` | `4f0ac0a1` |
| which variables are the block's, for a recursor's type | `engines/slean-kernel/src/nbe/inductive.rs` `AddInductive::declare_recursors` | `26963734` |
| the same for a rule | `engines/slean-kernel/src/nbe/inductive.rs` `AddInductive::mk_rec_rules` | `6bf47378` |
-/

namespace BoundOnce

variable {V Own : Type} [DecidableEq V]

/-- A term: its free variables, its bound ones by their distance, and any other node with something of its own and its parts, each under so many more binders. -/
inductive Term (V Own : Type) where
  | free (x : V)
  | bound (i : Nat)
  | leaf (own : Own)
  | one (own : Own) (a : Term V Own)
  | two (own : Own) (a b : Term V Own)
  /-- `fun` and `∀`: the type, and the body under the binder. -/
  | binds (own : Own) (ty body : Term V Own)
  /-- `let` -/
  | lets (own : Own) (ty value body : Term V Own)
deriving DecidableEq

/-! ## Where a variable stands -/

/-- The last place of `x` in the list. -/
def last (x : V) : List V → Option Nat
  | [] => none
  | y :: ys => match last x ys with
    | some i => some (i + 1)
    | none => if y = x then some 0 else none

theorem last_lt {x : V} {l : List V} {i : Nat} (h : last x l = some i) : i < l.length := by
  induction l generalizing i with
  | nil => simp [last] at h
  | cons y ys ih =>
    simp only [last] at h
    split at h
    next j e => cases h; simpa using ih e
    next =>
      split at h
      · cases h; simp
      · cases h

theorem last_append (x : V) (a b : List V) :
    last x (a ++ b) = match last x b with | some i => some (a.length + i) | none => last x a := by
  induction a with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]; cases last x b <;> rfl
  | cons y ys ih =>
    simp only [List.cons_append, last, ih]
    cases last x b with
    | some i => simp only [List.length_cons]; congr 1; omega
    | none => rfl

theorem last_none {x : V} {l : List V} : last x l = none ↔ x ∉ l := by
  induction l with
  | nil => simp [last]
  | cons y ys ih =>
    simp only [last, List.mem_cons, not_or]
    cases h : last x ys with
    | some i => simp [h] at ih; simp [ih]
    | none =>
      simp [h] at ih
      by_cases e : y = x
      · simp [e]
      · simp [e, ih, Ne.symm e]

/-- The table: for each variable of the list its place, written in the list's order where none is written yet; and whether that was so for all. -/
structure Places (V : Type) where
  at_ : V → Option Nat
  byId : Bool

def Places.note (p : Places V) (x : V) (j : Nat) : Places V :=
  match p.at_ x with
  | none => ⟨fun y => if y = x then some j else p.at_ y, p.byId⟩
  | some _ => ⟨p.at_, false⟩

def Places.from (p : Places V) : Nat → List V → Places V
  | _, [] => p
  | j, x :: xs => Places.from (p.note x j) (j + 1) xs

def Places.of (l : List V) : Places V := Places.from ⟨fun _ => none, true⟩ 0 l

/-- What `Places::abstract_first` asks for the first `k`: the table, and only a place below `k`; or else it goes through the first `k`. -/
def Places.find (l : List V) (k : Nat) (x : V) : Option Nat :=
  let p := Places.of l
  if p.byId then (p.at_ x).filter (· < k) else last x (l.take k)

omit [DecidableEq V] in
theorem nodup_append_single {a : List V} {x : V} : (a ++ [x]).Nodup ↔ a.Nodup ∧ x ∉ a := by
  simp only [List.nodup_append, List.mem_singleton]
  constructor
  · intro h; exact ⟨h.1, fun hx => h.2.2 x hx x rfl rfl⟩
  · intro h; exact ⟨h.1, by simp, fun a ha b hb e => h.2 (hb ▸ e ▸ ha)⟩

/-- What the table has after so many of the list. -/
theorem from_right (seen rest : List V) (p : Places V) (hat : ∀ x, p.at_ x = last x seen) (hid : p.byId = true → seen.Nodup) :
    let q := Places.from p seen.length rest
    q.byId = true → (seen ++ rest).Nodup ∧ ∀ x, q.at_ x = last x (seen ++ rest) := by
  induction rest generalizing seen p with
  | nil => intro q hq; simp only [List.append_nil]; exact ⟨hid hq, hat⟩
  | cons y ys ih =>
    intro q hq
    have e : seen ++ y :: ys = (seen ++ [y]) ++ ys := by simp
    have len : (seen ++ [y]).length = seen.length + 1 := by simp
    rw [e]
    simp only [Places.from, q] at hq ⊢
    cases hy : p.at_ y with
    | none =>
      have hn : y ∉ seen := last_none.1 ((hat y) ▸ hy)
      have := ih (seen ++ [y]) (p.note y seen.length)
        (by
          intro x
          simp only [Places.note, hy, last_append, last]
          by_cases exy : x = y
          · simp [exy]
          · have : ¬ y = x := fun h => exy h.symm
            simp [exy, this, hat x])
        (by
          intro h
          simp only [Places.note, hy] at h
          exact nodup_append_single.2 ⟨hid h, hn⟩)
      rw [len] at this
      exact this hq
    | some i =>
      exfalso
      have no : ∀ (l : List V) (p : Places V) (j : Nat), p.byId = false → (Places.from p j l).byId = false := by
        intro l
        induction l with
        | nil => intro p j h; exact h
        | cons z zs ih =>
          intro p j h
          simp only [Places.from]
          apply ih
          simp only [Places.note]
          split <;> simp [h]
      have := no ys (p.note y seen.length) (seen.length + 1) (by simp [Places.note, hy])
      rw [this] at hq
      exact absurd hq (by simp)

omit [DecidableEq V] in
theorem nodup_take_drop {l : List V} (h : l.Nodup) (k : Nat) {x : V} (hx : x ∈ l.drop k) : x ∉ l.take k := by
  rw [← List.take_append_drop k l, List.nodup_append] at h
  exact fun ht => h.2.2 x ht x hx rfl

/-- **By the table or by going through the list, it's the last place among the first `k`.** -/
theorem a_table_finds_the_last (l : List V) (k : Nat) (x : V) : Places.find l k x = last x (l.take k) := by
  simp only [Places.find]
  split
  next hid =>
    have h := from_right [] l ⟨fun _ => none, true⟩ (by simp [last]) (by simp)
    simp only [List.length_nil, List.nil_append] at h
    have ⟨nd, hat⟩ := h hid
    rw [show (Places.of l).at_ x = last x l from hat x]
    have e : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have split := last_append x (l.take k) (l.drop k)
    rw [← e] at split
    rw [split]
    cases hd : last x (l.drop k) with
    | none =>
      cases ht : last x (l.take k) with
      | none => simp
      | some i =>
        have := last_lt ht
        have : i < k := Nat.lt_of_lt_of_le this (by simp [List.length_take]; omega)
        simp [Option.filter, this]
    | some i =>
      have inDrop : x ∈ l.drop k := by
        apply Classical.byContradiction; intro h
        rw [last_none.2 h] at hd; cases hd
      have none_ := last_none.2 (nodup_take_drop nd k inDrop)
      have lt := last_lt hd
      have : (l.take k).length = k := by
        simp only [List.length_take, List.length_drop] at lt ⊢; omega
      rw [none_]
      simp [Option.filter, this]
  next => rfl

/-! ## Abstracting, and binding -/

/-- `e` with the variables `l` abstracted: each becomes the bound variable that the binders `l` around it make of it. -/
def abs (l : List V) : Nat → Term V Own → Term V Own
  | off, .free x => match last x l with
    | some i => .bound (l.length - i - 1 + off)
    | none => .free x
  | _, .bound i => .bound i
  | _, .leaf o => .leaf o
  | off, .one o a => .one o (abs l off a)
  | off, .two o a b => .two o (abs l off a) (abs l off b)
  | off, .binds o t b => .binds o (abs l off t) (abs l (off + 1) b)
  | off, .lets o t v b => .lets o (abs l off t) (abs l off v) (abs l (off + 1) b)

/-- To abstract the inner variables and then the outer ones around them is to abstract all. (One that's in both is the inner one, both ways.) -/
theorem abs_abs (a b : List V) (e : Term V Own) (off : Nat) : abs a (b.length + off) (abs b off e) = abs (a ++ b) off e := by
  induction e generalizing off with
  | free x =>
    simp only [abs, last_append]
    cases h : last x b with
    | some i =>
      have := last_lt h
      simp only [abs, List.length_append]
      congr 1; omega
    | none =>
      simp only [abs]
      cases h' : last x a with
      | some i =>
        have := last_lt h'
        simp only [List.length_append]
        congr 1; omega
      | none => rfl
  | bound i => rfl
  | leaf o => rfl
  | one o a ih => simp only [abs, ih]
  | two o a b ih ih' => simp only [abs, ih, ih']
  | binds o t b ih ih' => simp only [abs, ih, ← ih' (off + 1), Nat.add_assoc]
  | lets o t v b ih ih' ih'' => simp only [abs, ih, ih', ← ih'' (off + 1), Nat.add_assoc]

/-- What's declared of a variable: what its binder has of its own, and its type. -/
abbrev Decl (V Own : Type) := V → Own × Term V Own

/-- `r` under the binders of `rest`, which come behind `before`. `known` has the types of some that were made beforehand, by their places. -/
def around (d : Decl V Own) (known : List (Term V Own)) (r : Term V Own) : List V → List V → Term V Own
  | _, [] => r
  | before, x :: rest =>
    let ty := known[before.length]?.getD (abs before 0 (d x).2)
    .binds (d x).1 ty (around d known r (before ++ [x]) rest)

/-- `BlockTc::mk_binding`: the variables of the block, whose types are `known`, and then its own, abstracted out of `e` and bound around it. -/
def bindWith (d : Decl V Own) (known : List (Term V Own)) (l : List V) (e : Term V Own) : Term V Own := around d known (abs l 0 e) [] l

/-- Lean's `mk_binding`: it makes every type itself. -/
def bind (d : Decl V Own) (l : List V) (e : Term V Own) : Term V Own := bindWith d [] l e

/-- `BlockTc::outer`: each variable's type, with those before it abstracted. -/
def outer (d : Decl V Own) (l : List V) : List (Term V Own) := (List.range l.length).map fun i => abs (l.take i) 0 ((l[i]?.map fun x => (d x).2).getD (.bound 0))

theorem outer_at (d : Decl V Own) (l own : List V) (before : List V) (x : V) (rest : List V) (h : l ++ own = before ++ x :: rest) :
    (outer d l)[before.length]?.getD (abs before 0 (d x).2) = abs before 0 (d x).2 := by
  by_cases lt : before.length < l.length
  · have pre : l.take before.length = before := by
      have := congrArg (List.take before.length) h
      rwa [List.take_append_of_le_length (Nat.le_of_lt lt), List.take_left] at this
    have it : l[before.length]? = some x := by
      have := congrArg (fun m => m[before.length]?) h
      simpa [List.getElem?_append_left lt] using this
    have made : (outer d l)[before.length]? = some (abs before 0 (d x).2) := by
      simp only [outer, List.getElem?_map, List.getElem?_range lt, Option.map_some, pre, it, Option.getD_some]
    simp [made]
  · have : (outer d l)[before.length]? = none := by
      apply List.getElem?_eq_none; simp [outer]; omega
    simp [this]

/-- **A binding whose first types were made beforehand is the one that makes them itself**, whatever variables of its own come behind them. -/
theorem bound_once (d : Decl V Own) (l own : List V) (e : Term V Own) : bindWith d (outer d l) (l ++ own) e = bind d (l ++ own) e := by
  unfold bind bindWith
  generalize abs (l ++ own) 0 e = r
  suffices ∀ rest before, l ++ own = before ++ rest → around d (outer d l) r before rest = around d [] r before rest from this _ [] rfl
  intro rest
  induction rest with
  | nil => intro before _; rfl
  | cons x rest ih =>
    intro before h
    simp only [around, List.getElem?_nil, Option.getD_none]
    rw [outer_at d l own before x rest h, ih (before ++ [x]) (by simpa using h)]

/-- **To bind two lists at once is to bind the inner one, and the outer one around that.** -/
theorem in_one_go (d : Decl V Own) (a b : List V) (e : Term V Own) : bind d (a ++ b) e = bind d a (bind d b e) := by
  have inner : ∀ rest before (r : Term V Own), abs a before.length (around d [] r before rest) = around d [] (abs a (before.length + rest.length) r) (a ++ before) rest := by
    intro rest
    induction rest with
    | nil => intro before r; simp [around]
    | cons x rest ih =>
      intro before r
      have := ih (before ++ [x]) r
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
      simp only [around, List.getElem?_nil, Option.getD_none, abs, this]
      have ty := abs_abs a before (d x).2 0
      simp only [Nat.add_zero] at ty
      rw [ty, List.append_assoc]
      congr 2
      simp only [List.length_cons]
      congr 1; omega
  have all : ∀ (rest before tail : List V) (r : Term V Own), around d [] r before (rest ++ tail) = around d [] (around d [] r (before ++ rest) tail) before rest := by
    intro rest
    induction rest with
    | nil => intro before tail r; simp [around]
    | cons x rest ih => intro before tail r; simp only [List.cons_append, around]; rw [ih]; simp
  unfold bind bindWith
  rw [all, List.nil_append]
  congr 1
  have := inner b [] (abs b 0 e)
  simp only [List.length_nil, Nat.zero_add, List.append_nil] at this
  rw [this]
  congr 1
  have := abs_abs a b e 0
  simpa using this.symm

/-- So a recursor's rule is the term that Lean's kernel makes of it, which binds a group of variables at a time. -/
theorem as_leans_kernel_nests_it (d : Decl V Own) (params motives minors own : List V) (e : Term V Own) :
    bindWith d (outer d (params ++ motives ++ minors)) (params ++ motives ++ minors ++ own) e = bind d params (bind d motives (bind d minors (bind d own e))) := by
  rw [bound_once, in_one_go, in_one_go d (params ++ motives), in_one_go]

namespace Controls

def d : Decl String String := fun
  | "P" => ("P", .leaf "Type")
  | "h" => ("h", .free "P")
  | x => (x, .two "=" (.free "P") (.free "h"))

/-- `fun P h k => k`, once with the types made for `P h` … -/
example : bindWith d (outer d ["P", "h"]) ["P", "h", "k"] (.free "k") =
    .binds "P" (.leaf "Type") (.binds "h" (.bound 0) (.binds "k" (.two "=" (.bound 1) (.bound 0)) (.bound 0))) := by decide

/-- … and with those made for `h P`: another term. -/
example : bindWith d (outer d ["h", "P"]) ["P", "h", "k"] (.free "k") ≠ bind d ["P", "h", "k"] (.free "k") := by decide

/-- A table without the bound `k` finds a variable that's bound further in. -/
example : (Places.of ["P", "h"]).at_ "h" = some 1 ∧ last "h" (["P", "h"].take 1) = none := by decide

/-- And one that's there twice is the last one: the table, which has the first, isn't asked then. -/
example : (Places.of ["h", "P", "h"]).at_ "h" = some 0 ∧ (Places.of ["h", "P", "h"]).byId = false ∧ Places.find ["h", "P", "h"] 3 "h" = some 2 := by decide

end Controls

end BoundOnce

#print axioms BoundOnce.a_table_finds_the_last
#print axioms BoundOnce.bound_once
#print axioms BoundOnce.in_one_go
#print axioms BoundOnce.as_leans_kernel_nests_it
