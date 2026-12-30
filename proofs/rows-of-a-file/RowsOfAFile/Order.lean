import RowsOfAFile.Whole

/-!
# Which number each row gets

A library's file has the rows that were gathered (`Gathered.lean`) under other numbers: `Order::number` (`order.rs`) goes from a row to what it refers to, and numbers each behind its parts; `Renumbered` (`source.rs`) gives the writer each row with its parts' new numbers. Here's what the two do, for whatever
rows there are: the numbers and the rows fit each other, every number that's written is that of a row in the file, a row's own parts have smaller ones, and what hangs from a row in the file is what hangs from it in what was gathered.
-/

namespace RowsOfAFile

open Out

/-! ## The rows, as whoever makes a file has them -/

/-- A row: its table and its number there (`order::At`). -/
abbrev Spot := Nat × Nat

/-- `NatValue`: a number below 2^64, or the row of a larger one. -/
inductive NatOf where
  | small (n : Nat)
  | big (n : Nat)
deriving Repr, DecidableEq

/-- `DataValue`. (No file has a `Kept`: that's metadata of a term that somebody reads, not of one that's written.) -/
inductive Data where
  | str (s : Nat)
  | bool (b : Bool)
  | name (n : Nat)
  | nat (v : NatOf)
  | int (neg : Bool) (mag : NatOf)
  | syn (s : Nat)
deriving Repr, DecidableEq

/-- `Substring`: its string, and where it begins and ends there. -/
structure Sub where
  str : Nat
  start : Nat
  stop : Nat
deriving Repr, DecidableEq

/-- `SourceInfo`. -/
inductive Info where
  | original (leading : Sub) (pos : Nat) (trailing : Sub) (stop : Nat)
  | synthetic (pos stop : Nat) (canonical : Bool)
  | none
deriving Repr, DecidableEq

/-- `Preresolved`. -/
inductive Pre where
  | space (n : Nat)
  | decl (n : Nat) (fields : List Nat)
deriving Repr, DecidableEq

/-- `SyntaxNode`. -/
inductive Syn where
  | missing
  | node (info : Info) (kind : Nat) (args : List Nat)
  | atom (info : Info) (val : Nat)
  | ident (info : Info) (raw : Sub) (val : Nat) (pre : List Pre)
deriving Repr, DecidableEq

/-- A row of one of the ten tables whose rows others refer to, as `TermTables`, `Values` and `Lists` give it. -/
inductive RawRow where
  | name (n : Name)
  | str (b : Bytes)
  | level (l : Level)
  | levels (l : List Nat)
  | expr (e : Expr)
  | nat (b : Bytes)
  | mdata (l : List (Nat × Data))
  | syn (s : Syn)
  | value (kind tag : Nat) (scalars : Bytes) (refs : List Ref)
  | list (l : List Nat)
deriving Repr, DecidableEq

/-- Whose table a row is of. -/
def RawRow.table : RawRow → Nat
  | .name _ => 0
  | .str _ => 1
  | .level _ => 2
  | .levels _ => 3
  | .expr _ => 4
  | .nat _ => 5
  | .mdata _ => 6
  | .syn _ => 7
  | .value .. => 8
  | .list _ => 9

/-! ### What a row refers to (`Rows::refers`, `syntax_refers`) -/

def NatOf.refers : NatOf → List Spot
  | .small _ => []
  | .big n => [(5, n)]
def Data.refers : Data → List Spot
  | .str s => [(1, s)]
  | .bool _ => []
  | .name n => [(0, n)]
  | .nat v | .int _ v => v.refers
  | .syn s => [(7, s)]
def Info.refers : Info → List Spot
  | .original l _ t _ => [(1, l.str), (1, t.str)]
  | _ => []
def Pre.refers : Pre → List Spot
  | .space n => [(0, n)]
  | .decl n fields => (0, n) :: fields.map fun f => (1, f)
def Syn.refers : Syn → List Spot
  | .missing => []
  | .node i k args => i.refers ++ (0, k) :: args.map fun a => (7, a)
  | .atom i v => i.refers ++ [(1, v)]
  | .ident i r v pre => i.refers ++ (1, r.str) :: (0, v) :: (pre.map Pre.refers).flatten
def Name.refers : Name → List Spot
  | .anonymous => []
  | .str p s | .bigNum p s => [(0, p), (1, s)]
  | .num p _ => [(0, p)]
def Level.refers : Level → List Spot
  | .zero => []
  | .succ a => [(2, a)]
  | .max a b | .imax a b => [(2, a), (2, b)]
  | .param n | .mvar n => [(0, n)]
def Expr.refers : Expr → List Spot
  | .bvar _ | .nat _ => []
  | .fvar x | .mvar x => [(0, x)]
  | .sort l => [(2, l)]
  | .const c ls => [(0, c), (3, ls)]
  | .app f a => [(4, f), (4, a)]
  | .lam x t b _ | .pi x t b _ => [(0, x), (4, t), (4, b)]
  | .let_ x t v b _ => [(0, x), (4, t), (4, v), (4, b)]
  | .bigNat n => [(5, n)]
  | .str s => [(1, s)]
  | .mdata d x => [(6, d), (4, x)]
  | .proj s _ x => [(0, s), (4, x)]
def Ref.refers : Ref → List Spot
  | .scalar _ => []
  | .value v | .nat v => [(8, v)]
  | .name n => [(0, n)]
  | .level l => [(2, l)]
  | .expr e => [(4, e)]
  | .str s => [(1, s)]
def RawRow.refers : RawRow → List Spot
  | .name n => n.refers
  | .str _ | .nat _ => []
  | .level l => l.refers
  | .levels l => l.map fun x => (2, x)
  | .expr e => e.refers
  | .mdata l => (l.map fun x => (0, x.1) :: x.2.refers).flatten
  | .syn s => s.refers
  | .value _ _ _ refs => (refs.map Ref.refers).flatten
  | .list l => l.map fun x => (0, x)

/-! ### A row with other numbers in it (`Renumbered`) -/

def NatOf.renumber (f : Spot → Nat) : NatOf → NatOf
  | .small n => .small n
  | .big n => .big (f (5, n))
def Data.renumber (f : Spot → Nat) : Data → Data
  | .str s => .str (f (1, s))
  | .bool b => .bool b
  | .name n => .name (f (0, n))
  | .nat v => .nat (v.renumber f)
  | .int neg v => .int neg (v.renumber f)
  | .syn s => .syn (f (7, s))
def Sub.renumber (f : Spot → Nat) (s : Sub) : Sub := { s with str := f (1, s.str) }
def Info.renumber (f : Spot → Nat) : Info → Info
  | .original l p t e => .original (l.renumber f) p (t.renumber f) e
  | .synthetic p e c => .synthetic p e c
  | .none => .none
def Pre.renumber (f : Spot → Nat) : Pre → Pre
  | .space n => .space (f (0, n))
  | .decl n fields => .decl (f (0, n)) (fields.map fun x => f (1, x))
def Syn.renumber (f : Spot → Nat) : Syn → Syn
  | .missing => .missing
  | .node i k args => .node (i.renumber f) (f (0, k)) (args.map fun a => f (7, a))
  | .atom i v => .atom (i.renumber f) (f (1, v))
  | .ident i r v pre => .ident (i.renumber f) (r.renumber f) (f (0, v)) (pre.map (Pre.renumber f))
def Name.renumber (f : Spot → Nat) : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (f (0, p)) (f (1, s))
  | .num p n => .num (f (0, p)) n
  | .bigNum p s => .bigNum (f (0, p)) (f (1, s))
def Level.renumber (f : Spot → Nat) : Level → Level
  | .zero => .zero
  | .succ a => .succ (f (2, a))
  | .max a b => .max (f (2, a)) (f (2, b))
  | .imax a b => .imax (f (2, a)) (f (2, b))
  | .param n => .param (f (0, n))
  | .mvar n => .mvar (f (0, n))
def Expr.renumber (f : Spot → Nat) : Expr → Expr
  | .app g a => .app (f (4, g)) (f (4, a))
  | .lam x t b i => .lam (f (0, x)) (f (4, t)) (f (4, b)) i
  | .pi x t b i => .pi (f (0, x)) (f (4, t)) (f (4, b)) i
  | .let_ x t v b h => .let_ (f (0, x)) (f (4, t)) (f (4, v)) (f (4, b)) h
  | .const c ls => .const (f (0, c)) (f (3, ls))
  | .proj s k x => .proj (f (0, s)) k (f (4, x))
  | .mdata d x => .mdata (f (6, d)) (f (4, x))
  | .bvar k => .bvar k
  | .sort l => .sort (f (2, l))
  | .nat n => .nat n
  | .bigNat n => .bigNat (f (5, n))
  | .str s => .str (f (1, s))
  | .fvar x => .fvar (f (0, x))
  | .mvar x => .mvar (f (0, x))
def Ref.renumber (f : Spot → Nat) : Ref → Ref
  | .scalar v => .scalar v
  | .value v => .value (f (8, v))
  | .name n => .name (f (0, n))
  | .level l => .level (f (2, l))
  | .expr e => .expr (f (4, e))
  | .str s => .str (f (1, s))
  | .nat v => .nat (f (8, v))
def RawRow.renumber (f : Spot → Nat) : RawRow → RawRow
  | .name n => .name (n.renumber f)
  | .str b => .str b
  | .level l => .level (l.renumber f)
  | .levels l => .levels (l.map fun x => f (2, x))
  | .expr e => .expr (e.renumber f)
  | .nat b => .nat b
  | .mdata l => .mdata (l.map fun x => (f (0, x.1), x.2.renumber f))
  | .syn s => .syn (s.renumber f)
  | .value k t s refs => .value k t s (refs.map (Ref.renumber f))
  | .list l => .list (l.map fun x => f (0, x))

/-- What becomes of a part. -/
def to (f : Spot → Nat) (s : Spot) : Spot := (s.1, f s)

theorem NatOf.refers_renumber (f : Spot → Nat) (v : NatOf) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl
theorem Data.refers_renumber (f : Spot → Nat) (v : Data) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> simp [Data.renumber, Data.refers, NatOf.refers_renumber, to]
theorem Info.refers_renumber (f : Spot → Nat) (v : Info) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl
theorem Pre.refers_renumber (f : Spot → Nat) (v : Pre) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> simp [Pre.renumber, Pre.refers, to]
theorem map_flatten_of {α β : Type} (f : Spot → Nat) {l : List α} {h : α → β} {r : α → List Spot} {q : β → List Spot} (e : ∀ x, q (h x) = (r x).map (to f)) : ((l.map h).map q).flatten = (l.map r).flatten.map (to f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, e, ih]
theorem Syn.refers_renumber (f : Spot → Nat) (v : Syn) : (v.renumber f).refers = v.refers.map (to f) := by
  cases v with
  | ident i r v pre =>
    simp only [Syn.renumber, Syn.refers, Info.refers_renumber, map_flatten_of f (Pre.refers_renumber f), List.map_append, List.map_cons]
    rfl
  | _ => simp [Syn.renumber, Syn.refers, Info.refers_renumber, to]
theorem Name.refers_renumber (f : Spot → Nat) (v : Name) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl
theorem Level.refers_renumber (f : Spot → Nat) (v : Level) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl
theorem Expr.refers_renumber (f : Spot → Nat) (v : Expr) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl
theorem Ref.refers_renumber (f : Spot → Nat) (v : Ref) : (v.renumber f).refers = v.refers.map (to f) := by cases v <;> rfl

/-- **What a row refers to is all that gets another number in it,** in the same order. -/
theorem refers_renumber (f : Spot → Nat) (x : RawRow) : (x.renumber f).refers = x.refers.map (to f) := by
  cases x with
  | mdata l => exact map_flatten_of f fun x => by simp [Data.refers_renumber, to]
  | value k t s refs => exact map_flatten_of f (Ref.refers_renumber f)
  | _ => simp [RawRow.renumber, RawRow.refers, Name.refers_renumber, Level.refers_renumber, Expr.refers_renumber, Syn.refers_renumber, to]

theorem table_renumber (f : Spot → Nat) (x : RawRow) : (x.renumber f).table = x.table := by cases x <;> rfl

/-! ### A row is what it is without its parts, and these -/

theorem NatOf.again (f g : Spot → Nat) (v : NatOf) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem Data.again (f g : Spot → Nat) (v : Data) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> simp [Data.renumber, NatOf.again, to]
theorem Info.again (f g : Spot → Nat) (v : Info) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem Pre.again (f g : Spot → Nat) (v : Pre) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> simp [Pre.renumber, to]
theorem Syn.again (f g : Spot → Nat) (v : Syn) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by
  cases v <;> simp [Syn.renumber, Info.again, Pre.again, Sub.renumber, to]
theorem Name.again (f g : Spot → Nat) (v : Name) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem Level.again (f g : Spot → Nat) (v : Level) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem Expr.again (f g : Spot → Nat) (v : Expr) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem Ref.again (f g : Spot → Nat) (v : Ref) : (v.renumber f).renumber g = v.renumber fun s => g (to f s) := by cases v <;> rfl
theorem renumber_again (f g : Spot → Nat) (x : RawRow) : (x.renumber f).renumber g = x.renumber fun s => g (to f s) := by
  cases x <;> simp [RawRow.renumber, Name.again, Level.again, Expr.again, Syn.again, Data.again, Ref.again, to]

/-- What a row is without what it refers to. -/
def RawRow.bare (x : RawRow) : RawRow := x.renumber fun _ => 0

theorem bare_renumber (f : Spot → Nat) (x : RawRow) : (x.renumber f).bare = x.bare := renumber_again f _ x

theorem lists_whole {α : Type} {r : α → List Spot} {n : α → α} (h : ∀ a b, n a = n b → (r a).length = (r b).length ∧ (r a = r b → a = b)) {l l' : List α} (e : l.map n = l'.map n) (e' : (l.map r).flatten = (l'.map r).flatten) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => simp at e
  | cons a l ih => cases l' with
    | nil => simp at e
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at e e'
      obtain ⟨h1, h2⟩ := h a b e.1
      obtain ⟨e1, e2⟩ := List.append_inj e' h1
      rw [h2 e1, ih e.2 e2]

theorem map_whole {t : Nat} {l l' : List Nat} (h : l.map (fun x => ((t, x) : Spot)) = l'.map (fun x => ((t, x) : Spot))) : l = l' := (List.map_inj_right (fun a b e => by simpa using e)).mp h

theorem NatOf.whole {a b : NatOf} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) : a.refers.length = b.refers.length ∧ (a.refers = b.refers → a = b) := by
  cases a <;> cases b <;> simp_all [NatOf.renumber, NatOf.refers]
theorem Data.whole {a b : Data} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) : a.refers.length = b.refers.length ∧ (a.refers = b.refers → a = b) := by
  cases a <;> cases b <;> simp_all [Data.renumber, Data.refers]
  all_goals exact NatOf.whole (by simp_all)
theorem Info.whole {a b : Info} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) : a.refers.length = b.refers.length ∧ (a.refers = b.refers → a = b) := by
  cases a with
  | original l p t e' => cases b with
    | original l' p' t' e'' =>
      obtain ⟨l1, l2, l3⟩ := l; obtain ⟨t1, t2, t3⟩ := t; obtain ⟨l1', l2', l3'⟩ := l'; obtain ⟨t1', t2', t3'⟩ := t'
      simp_all [Info.renumber, Info.refers, Sub.renumber]
    | _ => simp [Info.renumber] at e
  | _ => cases b <;> simp_all [Info.renumber, Info.refers]
theorem Pre.whole {a b : Pre} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) : a.refers.length = b.refers.length ∧ (a.refers = b.refers → a = b) := by
  cases a with
  | space n => cases b <;> simp_all [Pre.renumber, Pre.refers]
  | decl n l => cases b with
    | space => simp [Pre.renumber] at e
    | decl n' l' =>
      simp only [Pre.renumber, Pre.decl.injEq, true_and] at e
      have := congrArg List.length e
      simp only [List.length_map] at this
      refine ⟨by simp [Pre.refers, this], fun r => ?_⟩
      simp only [Pre.refers, List.cons.injEq, Prod.mk.injEq, true_and] at r
      rw [r.1, map_whole r.2]
theorem Syn.whole {a b : Syn} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) (r : a.refers = b.refers) : a = b := by
  cases a with
  | missing => cases b <;> simp_all [Syn.renumber]
  | node i k args => cases b with
    | node i' k' args' =>
      simp only [Syn.renumber, Syn.node.injEq, true_and] at e
      obtain ⟨h1, h2⟩ := Info.whole e.1
      simp only [Syn.refers] at r
      obtain ⟨r1, r2⟩ := List.append_inj r h1
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at r2
      rw [h2 r1, r2.1, map_whole r2.2]
    | _ => simp [Syn.renumber] at e
  | atom i v => cases b with
    | atom i' v' =>
      simp only [Syn.renumber, Syn.atom.injEq, and_true] at e
      obtain ⟨h1, h2⟩ := Info.whole e
      simp only [Syn.refers] at r
      obtain ⟨r1, r2⟩ := List.append_inj r h1
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at r2
      rw [h2 r1, r2]
    | _ => simp [Syn.renumber] at e
  | ident i s v pre => cases b with
    | ident i' s' v' pre' =>
      simp only [Syn.renumber, Syn.ident.injEq, true_and] at e
      obtain ⟨h1, h2⟩ := Info.whole e.1
      simp only [Syn.refers] at r
      obtain ⟨r1, r2⟩ := List.append_inj r h1
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at r2
      obtain ⟨s1, s2, s3⟩ := s; obtain ⟨s1', s2', s3'⟩ := s'
      simp only [Sub.renumber, Sub.mk.injEq, true_and] at e
      rw [h2 r1, r2.2.1, lists_whole (fun a b => Pre.whole) e.2.2 r2.2.2]
      simp only at r2
      rw [r2.1, e.2.1.1, e.2.1.2]
    | _ => simp [Syn.renumber] at e
theorem Name.whole {a b : Name} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) (r : a.refers = b.refers) : a = b := by cases a <;> cases b <;> simp_all [Name.renumber, Name.refers]
theorem Level.whole {a b : Level} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) (r : a.refers = b.refers) : a = b := by cases a <;> cases b <;> simp_all [Level.renumber, Level.refers]
theorem Expr.whole {a b : Expr} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) (r : a.refers = b.refers) : a = b := by cases a <;> cases b <;> simp_all [Expr.renumber, Expr.refers]
theorem Ref.whole {a b : Ref} (e : a.renumber (fun _ => 0) = b.renumber fun _ => 0) : a.refers.length = b.refers.length ∧ (a.refers = b.refers → a = b) := by cases a <;> cases b <;> simp_all [Ref.renumber, Ref.refers]

/-- **Two rows that are alike without what they refer to, and refer to the same, are one.** So who says of a row what it is without its parts, and these in their order, has said all of it. -/
theorem RawRow.whole {x y : RawRow} (e : x.bare = y.bare) (r : x.refers = y.refers) : x = y := by
  unfold RawRow.bare at e
  cases x with
  | name n => cases y with
    | name n' => rw [Name.whole (by simpa [RawRow.renumber] using e) r]
    | _ => simp [RawRow.renumber] at e
  | level l => cases y with
    | level l' => rw [Level.whole (by simpa [RawRow.renumber] using e) r]
    | _ => simp [RawRow.renumber] at e
  | expr x => cases y with
    | expr x' => rw [Expr.whole (by simpa [RawRow.renumber] using e) r]
    | _ => simp [RawRow.renumber] at e
  | syn s => cases y with
    | syn s' => rw [Syn.whole (by simpa [RawRow.renumber] using e) r]
    | _ => simp [RawRow.renumber] at e
  | levels l => cases y with
    | levels l' => rw [map_whole r]
    | _ => simp [RawRow.renumber] at e
  | list l => cases y with
    | list l' => rw [map_whole r]
    | _ => simp [RawRow.renumber] at e
  | mdata l => cases y with
    | mdata l' =>
      simp only [RawRow.renumber, RawRow.mdata.injEq] at e
      rw [lists_whole (r := fun (x : Nat × Data) => (0, x.1) :: x.2.refers) (n := fun (x : Nat × Data) => (0, x.2.renumber fun _ => 0)) (fun a b h => by
        simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨h1, h2⟩ := Data.whole h
        refine ⟨by simp [h1], fun h => ?_⟩
        simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
        exact Prod.ext h.1 (h2 h.2)) e r]
    | _ => simp [RawRow.renumber] at e
  | value k t s refs => cases y with
    | value k' t' s' refs' =>
      simp only [RawRow.renumber, RawRow.value.injEq] at e
      rw [e.1, e.2.1, e.2.2.1, lists_whole (fun a b => Ref.whole) e.2.2.2 r]
    | _ => simp [RawRow.renumber] at e
  | _ => cases y <;> simp_all [RawRow.renumber]

/-! ## `Order::number` -/

/-- Rows by their numbers, whoever has them: how many each table has, and what comes for one (`source::Rows`). So it's the rows that were gathered (`Finished`), and those of an open file (`TermTables`, `Values`, `Lists`). -/
structure Raw where
  count : Nat → Nat
  row : (t r : Nat) → Out RawRow

/-- **What's asked of the rows that are numbered:** who asks for one gets an error or a row of that table, all that it refers to is there, and what's of its own table comes before it. -/
structure Raw.Checked (p : Raw) : Prop where
  calm : ∀ t r, Calm (p.row t r)
  its : ∀ t r x, p.row t r = ok x → r < p.count t ∧ x.table = t
  there : ∀ t r x, p.row t r = ok x → ∀ s ∈ x.refers, s.2 < p.count s.1
  before : ∀ t r x, p.row t r = ok x → ∀ s ∈ x.refers, s.1 = t → s.2 < r

/-- `Order`: the new number of each row that has one (`new`), and of each table the old numbers in the new order. -/
structure Order where
  new : Spot → Option Nat
  old : Nat → List Nat

def Order.none_ : Order := ⟨fun _ => none, fun _ => []⟩

/-- `self.new[table][row] = self.old[table].len() as u32; self.old[table].push(row)`. -/
def Order.put (o : Order) (s : Spot) : Order := ⟨fun q => if q = s then some (o.old s.1).length else o.new q, fun t => if t = s.1 then o.old t ++ [s.2] else o.old t⟩

/-- The loop in `Order::number`, `fuel` rounds of it: `none` where that's not enough. The stack's last entry comes first here; its mark is whether its parts have been put there. -/
def visitLoop (p : Raw) : (fuel : Nat) → Order → List (Bool × Spot) → Option (Out Order)
  | 0, _, _ => none
  | _ + 1, o, [] => some (ok o)
  | fuel + 1, o, (isOpen, s) :: rest =>
    if s.2 ≥ p.count s.1 then some panics
    else if (o.new s).isSome then visitLoop p fuel o rest
    else if isOpen then visitLoop p fuel (o.put s) rest
    else match p.row s.1 s.2 with
      | ok x => visitLoop p fuel o ((x.refers.filter fun q => (o.new q).isNone).map (fun q => (false, q)) ++ (true, s) :: rest)
      | no => some no
      | panics => some panics

/-- **The two arrays fit each other, and each row that has a number refers to rows that have one, those of its own table a smaller one.** -/
structure Order.Good (p : Raw) (o : Order) : Prop where
  fit : ∀ t r i, o.new (t, r) = some i ↔ (o.old t)[i]? = some r
  row : ∀ t r i, o.new (t, r) = some i → ∃ x, p.row t r = ok x ∧ ∀ q ∈ x.refers, ∃ k, o.new q = some k ∧ (q.1 = t → k < i)

theorem Order.none_good (p : Raw) : Order.none_.Good p := ⟨by simp [Order.none_], nofun⟩

/-- Rows are numbered behind those that have a number. -/
def Order.Before (o o' : Order) : Prop := ∀ t, o.old t <+: o'.old t

theorem Order.Before.refl (o : Order) : o.Before o := fun _ => List.prefix_rfl
theorem Order.Before.trans {a b c : Order} (h : a.Before b) (h' : b.Before c) : a.Before c := fun t => (h t).trans (h' t)

theorem Order.Before.keeps {p : Raw} {o o' : Order} (h : o.Before o') (g : o.Good p) (g' : o'.Good p) {s : Spot} {i : Nat} (e : o.new s = some i) : o'.new s = some i := by
  obtain ⟨t, r⟩ := s
  rw [g'.fit]
  have := (g.fit t r i).mp e
  obtain ⟨l, h⟩ := h t
  rw [← h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
  exact this

theorem Order.put_good {p : Raw} {o : Order} {s : Spot} {x : RawRow} (g : o.Good p) (new : o.new s = none) (e : p.row s.1 s.2 = ok x) (parts : ∀ q ∈ x.refers, (o.new q).isSome) : (o.put s).Good p ∧ o.Before (o.put s) ∧ ((o.put s).new s).isSome := by
  obtain ⟨t, r⟩ := s
  have absent : ∀ i, (o.old t)[i]? ≠ some r := fun i h => by rw [(g.fit t r i).mpr h] at new; cases new
  have low : ∀ q i, o.new q = some i → i < (o.old q.1).length := fun q i h => (List.getElem?_eq_some_iff.mp ((g.fit q.1 q.2 i).mp h)).1
  refine ⟨⟨fun t' r' i => ?_, fun t' r' i h => ?_⟩, fun t' => ?_, by simp [Order.put]⟩
  · unfold Order.put
    simp only [Prod.mk.injEq]
    by_cases c : t' = t
    · subst c
      simp only [true_and, ↓reduceIte]
      by_cases d : r' = r
      · subst d
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro e; subst e; simp
        · intro e
          rcases getElem?_snoc.mp e with h | ⟨h, -⟩
          · exact absurd h (absent i)
          · exact h.symm
      · simp only [d, ↓reduceIte]
        rw [g.fit]
        constructor
        · intro e; exact getElem?_snoc.mpr (.inl e)
        · intro e
          rcases getElem?_snoc.mp e with h | ⟨-, h⟩
          · exact h
          · exact absurd h.symm d
    · simp only [c, false_and, ↓reduceIte]
      exact g.fit t' r' i
  · unfold Order.put at h ⊢
    simp only at h ⊢
    split at h
    · next c =>
      cases c
      cases h
      refine ⟨x, e, fun q hq => ?_⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (parts q hq)
      refine ⟨k, ?_, fun c => by have := low q k hk; rwa [c] at this⟩
      split
      · next c => rw [c, new] at hk; cases hk
      · exact hk
    · obtain ⟨y, e', k'⟩ := g.row t' r' i h
      refine ⟨y, e', fun q hq => ?_⟩
      obtain ⟨k, hk, lt⟩ := k' q hq
      refine ⟨k, ?_, lt⟩
      split
      · next c => rw [c, new] at hk; cases hk
      · exact hk
  · unfold Order.put
    simp only
    split
    · next c => subst c; exact List.prefix_append _ _
    · exact List.prefix_rfl

/-- In which order the tables' rows refer to each other: to rows of tables further down, or of their own. -/
def rankOf (t : Nat) : Nat := if t = 1 ∨ t = 5 then 0 else if t = 0 then 1 else if t = 2 ∨ t = 7 ∨ t = 9 then 2 else if t = 3 ∨ t = 6 then 3 else if t = 4 then 4 else 5

theorem refers_down {x : RawRow} : ∀ s ∈ x.refers, s.1 = x.table ∨ rankOf s.1 < rankOf x.table := by
  have nat : ∀ (v : NatOf), ∀ s ∈ v.refers, s.1 = 5 := fun v s h => by cases v <;> simp_all [NatOf.refers]
  have info : ∀ (v : Info), ∀ s ∈ v.refers, s.1 = 1 := fun v s h => by
    cases v <;> simp only [Info.refers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h]
  intro s hs
  cases x with
  | name n => cases n <;> simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false] at hs <;> (try rcases hs with h | h) <;> simp_all [RawRow.table, rankOf]
  | str b => simp [RawRow.refers] at hs
  | nat b => simp [RawRow.refers] at hs
  | level l => cases l <;> simp only [RawRow.refers, Level.refers, List.mem_cons, List.not_mem_nil, or_false] at hs <;> (try rcases hs with h | h) <;> simp_all [RawRow.table, rankOf]
  | levels l =>
    simp only [RawRow.refers, List.mem_map] at hs
    obtain ⟨a, -, rfl⟩ := hs
    simp [RawRow.table, rankOf]
  | list l =>
    simp only [RawRow.refers, List.mem_map] at hs
    obtain ⟨a, -, rfl⟩ := hs
    simp [RawRow.table, rankOf]
  | expr e => cases e <;> simp only [RawRow.refers, Expr.refers, List.mem_cons, List.not_mem_nil, or_false] at hs <;> (try rcases hs with h | h | h | h) <;> (try rcases hs with h | h | h) <;> (try rcases hs with h | h) <;> simp_all [RawRow.table, rankOf]
  | mdata l =>
    simp only [RawRow.refers, List.mem_flatten, List.mem_map] at hs
    obtain ⟨_, ⟨a, -, rfl⟩, h⟩ := hs
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [RawRow.table, rankOf]
    · cases h' : a.2 <;> rw [h'] at h <;> simp only [Data.refers, List.mem_cons, List.not_mem_nil, or_false] at h
      · subst h; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
      · rw [nat _ s h]; simp [RawRow.table, rankOf]
      · rw [nat _ s h]; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
  | syn y =>
    cases y with
    | missing => simp [RawRow.refers, Syn.refers] at hs
    | node i k args =>
      simp only [RawRow.refers, Syn.refers, List.mem_append, List.mem_cons, List.mem_map] at hs
      rcases hs with h | h | ⟨a, -, h⟩
      · rw [info _ s h]; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table]
    | atom i v =>
      simp only [RawRow.refers, Syn.refers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h
      · rw [info _ s h]; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
    | ident i r v pre =>
      simp only [RawRow.refers, Syn.refers, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map] at hs
      rcases hs with h | h | h | ⟨_, ⟨a, -, rfl⟩, h⟩
      · rw [info _ s h]; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
      · subst h; simp [RawRow.table, rankOf]
      · cases a <;> simp only [Pre.refers, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
        · subst h; simp [RawRow.table, rankOf]
        · rcases h with h | ⟨a, -, h⟩ <;> subst h <;> simp [RawRow.table, rankOf]
  | value k t sc refs =>
    simp only [RawRow.refers, List.mem_flatten, List.mem_map] at hs
    obtain ⟨_, ⟨a, -, rfl⟩, h⟩ := hs
    cases a <;> simp only [Ref.refers, List.mem_cons, List.not_mem_nil, or_false] at h <;> subst h <;> simp [RawRow.table, rankOf]

theorem visitLoop_enough {p : Raw} {n : Nat} {o : Order} {l : List (Bool × Spot)} {x : Out Order} (h : visitLoop p n o l = some x) (m : Nat) : visitLoop p (n + m) o l = some x := by
  induction n generalizing o l with
  | zero => cases h
  | succ n ih =>
    rw [Nat.succ_add]
    cases l with
    | nil => exact h
    | cons a rest =>
      obtain ⟨isOpen, s⟩ := a
      simp only [visitLoop] at h ⊢
      split at h
      · next c => rw [ite_eq_left c]; exact h
      · next c =>
        rw [ite_eq_right c]
        split at h
        · next c => rw [ite_eq_left c]; exact ih h
        · next c =>
          rw [ite_eq_right c]
          split at h
          · next c => rw [ite_eq_left c]; exact ih h
          · next c =>
            rw [ite_eq_right c]
            split at h
            · exact ih h
            · exact h
            · exact h

/-- **Whoever comes to a row numbers what hangs from it and then the row, or finds one that can't be read,** and goes on with the rest of the stack. -/
theorem visit {p : Raw} (h : p.Checked) (s : Spot) (o : Order) (rest : List (Bool × Spot)) (there : s.2 < p.count s.1) (g : o.Good p) :
    (∃ n, visitLoop p n o ((false, s) :: rest) = some no) ∨ ∃ n o', o'.Good p ∧ o.Before o' ∧ (o'.new s).isSome ∧ ∀ m, visitLoop p (n + m) o ((false, s) :: rest) = visitLoop p m o' rest := by
  by_cases known : (o.new s).isSome
  · refine .inr ⟨1, o, g, .refl o, known, fun m => ?_⟩
    rw [Nat.add_comm, visitLoop, ite_eq_right (by omega), ite_eq_left known]
  · have new : o.new s = none := by simpa using known
    -- (one round)
    have first : ∀ m, visitLoop p (m + 1) o ((false, s) :: rest) = match p.row s.1 s.2 with
        | ok x => visitLoop p m o ((x.refers.filter fun q => (o.new q).isNone).map (fun q => (false, q)) ++ (true, s) :: rest)
        | no => some no
        | panics => some panics := fun m => by
      rw [visitLoop, ite_eq_right (by omega), ite_eq_right known, ite_eq_right (by simp)]
    cases e : p.row s.1 s.2 with
    | panics => exact absurd e (h.calm _ _)
    | no => exact .inl ⟨1, by rw [first 0, e]⟩
    | ok x =>
      simp only [e] at first
      obtain ⟨-, its⟩ := h.its _ _ x e
      -- what it refers to, one after the other
      have parts : ∀ (l : List Spot) (o : Order), (∀ q ∈ l, q ∈ x.refers) → o.Good p →
          (∃ n, visitLoop p n o (l.map (fun q => (false, q)) ++ (true, s) :: rest) = some no) ∨
            ∃ n o', o'.Good p ∧ o.Before o' ∧ (∀ q ∈ l, (o'.new q).isSome) ∧ ∀ m, visitLoop p (n + m) o (l.map (fun q => (false, q)) ++ (true, s) :: rest) = visitLoop p m o' ((true, s) :: rest) := by
        intro l
        induction l with
        | nil => intro o _ g; exact .inr ⟨0, o, g, .refl o, by simp, fun m => by simp⟩
        | cons q l ih =>
          intro o sub g
          have mem := sub q (List.mem_cons_self ..)
          have low : rankOf q.1 < rankOf s.1 ∨ rankOf q.1 = rankOf s.1 ∧ q.2 < s.2 := by
            rcases refers_down q mem with c | c
            · rw [its] at c; exact .inr ⟨by rw [c], h.before _ _ x e q mem c⟩
            · rw [its] at c; exact .inl c
          have one := visit h q o (l.map (fun q => (false, q)) ++ (true, s) :: rest) (h.there _ _ x e q mem) g
          rcases one with ⟨n, e1⟩ | ⟨n, o1, g1, b1, k1, e1⟩
          · exact .inl ⟨n, e1⟩
          · rcases ih o1 (fun q hq => sub q (List.mem_cons_of_mem _ hq)) g1 with ⟨n2, e2⟩ | ⟨n2, o2, g2, b2, k2, e2⟩
            · exact .inl ⟨n + n2, (e1 n2).trans e2⟩
            · refine .inr ⟨n + n2, o2, g2, b1.trans b2, fun r hr => ?_, fun m => ?_⟩
              · rcases List.mem_cons.mp hr with c | c
                · subst c
                  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp k1
                  rw [b2.keeps g1 g2 hi]; rfl
                · exact k2 r c
              · rw [Nat.add_assoc]; exact (e1 (n2 + m)).trans (e2 m)
      rcases parts (x.refers.filter fun q => (o.new q).isNone) o (fun q hq => (List.mem_filter.mp hq).1) g with ⟨n, e1⟩ | ⟨n, o1, g1, b1, k1, e1⟩
      · exact .inl ⟨n + 1, by rw [first, e1]⟩
      · have all : ∀ q ∈ x.refers, (o1.new q).isSome := fun q hq => by
          cases c : o.new q with
          | none => exact k1 q (List.mem_filter.mpr ⟨hq, by simp [c]⟩)
          | some i => rw [b1.keeps g g1 c]; rfl
        by_cases c : (o1.new s).isSome
        · refine .inr ⟨n + 1 + 1, o1, g1, b1, c, fun m => ?_⟩
          rw [show n + 1 + 1 + m = n + (m + 1) + 1 by omega, first, e1, visitLoop, ite_eq_right (by omega), ite_eq_left c]
        · obtain ⟨g2, b2, k2⟩ := o1.put_good g1 (by simpa using c) e all
          refine .inr ⟨n + 1 + 1, o1.put s, g2, b1.trans b2, k2, fun m => ?_⟩
          rw [show n + 1 + 1 + m = n + (m + 1) + 1 by omega, first, e1, visitLoop, ite_eq_right (by omega), ite_eq_right c, ite_eq_left rfl]
termination_by (rankOf s.1, s.2)
decreasing_by
  rcases low with c | ⟨c, d⟩
  · exact Prod.Lex.left _ _ c
  · rw [c]; exact Prod.Lex.right _ d

/-- **`Order::number`:** it comes to an end, with an error where some row can't be read, or with a number for the row and for all that hangs from it. -/
theorem number_ok {p : Raw} (h : p.Checked) {o : Order} {s : Spot} (there : s.2 < p.count s.1) (g : o.Good p) : ∃ n x, visitLoop p n o [(false, s)] = some x ∧ (x = no ∨ ∃ o', x = ok o' ∧ o'.Good p ∧ o.Before o' ∧ (o'.new s).isSome) := by
  rcases visit h s o [] there g with ⟨n, e⟩ | ⟨n, o', g', b, k, e⟩
  · exact ⟨n, no, e, .inl rfl⟩
  · exact ⟨n + 1, ok o', e 1, .inr ⟨o', rfl, g', b, k⟩⟩

end RowsOfAFile
