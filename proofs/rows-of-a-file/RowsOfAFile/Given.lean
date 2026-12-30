import RowsOfAFile.Library
import RowsOfAFile.Records

/-!
# What the writer is given is what was gathered

The rows that `Renumbered` gives are such as `of_rows` asks for (`Given.Right`, `Content.Closed`), and so whoever reads the file gets the rows that were there, with new numbers.
-/

namespace RowsOfAFile

open Out

/-- What the writer is given of a row: of metadata and of syntax the bytes (`encode_mdata`, `encode_syntax`). -/
def RawRow.row : RawRow → Row
  | .name n => .name n
  | .str b | .nat b => .text b
  | .level l => .level l
  | .levels l | .list l => .list l
  | .expr e => .expr e
  | .mdata l => .text (putMData l)
  | .syn s => .text (putSyn s)
  | .value k t sc refs => .value k t sc refs

/-- The rows of the file's first ten tables are those of `p`. -/
structure Content.Has (s : Content) (p : Raw) : Prop where
  count : ∀ t, t < 10 → s.count t = p.count t
  row : ∀ t i x, t < 10 → p.row t i = ok x → s.row t i = some x.row

/-- What the types of Rust say of the numbers in a row that are no rows' numbers, and `Ref::scalar` of a value's. -/
def RawRow.Typed : RawRow → Prop
  | .name (.num _ n) => n < 2 ^ 64
  | .expr (.bvar k) => k < 2 ^ 32
  | .expr (.nat n) => n < 2 ^ 64
  | .expr (.proj _ k _) => k < 2 ^ 32
  | .expr (.lam _ _ _ i) | .expr (.pi _ _ _ i) => i < 4
  | .mdata l => (∀ x ∈ l, x.2.Small) ∧ l.length < 2 ^ 64
  | .syn s => s.Small
  | .value _ _ _ refs => ∀ v, .scalar v ∈ refs → v < 2 ^ 63
  | _ => True

theorem small_nat {f : Spot → Nat} {v : NatOf} (h : v.Small) : (v.renumber f).Small := by cases v <;> exact h
theorem small_data {f : Spot → Nat} {v : Data} (h : v.Small) : (v.renumber f).Small := by cases v <;> first | exact h | exact small_nat h
theorem small_info {f : Spot → Nat} {i : Info} (h : i.Small) : (i.renumber f).Small := by cases i <;> exact h
theorem small_pre {f : Spot → Nat} {x : Pre} (h : x.Small) : (x.renumber f).Small := by
  cases x with
  | space => trivial
  | decl n l => simpa [Pre.renumber, Pre.Small] using h
theorem small_syn {f : Spot → Nat} {s : Syn} (h : s.Small) : (s.renumber f).Small := by
  cases s with
  | missing => trivial
  | node i k args => exact ⟨small_info h.1, by simpa using h.2⟩
  | atom i v => exact small_info h
  | ident i r v pre =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨small_info h1, h2, by simpa using h3, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact small_pre (h4 y hy)

theorem typed_renumber {f : Spot → Nat} {x : RawRow} (h : x.Typed) : (x.renumber f).Typed := by
  cases x with
  | mdata l =>
    refine ⟨fun x hx => ?_, by simpa using h.2⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact small_data (h.1 y hy)
  | syn s => exact small_syn h
  | name n => cases n <;> simp_all [RawRow.Typed, RawRow.renumber, Name.renumber]
  | expr e => cases e <;> simp_all [RawRow.Typed, RawRow.renumber, Expr.renumber]
  | value k t sc refs =>
    intro v hv
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hv
    cases r <;> simp only [Ref.renumber, reduceCtorEq, Ref.scalar.injEq] at e
    subst e; exact h _ hr
  | _ => trivial

/-- **What's of a table whose rows nobody refers to has no number.** -/
theorem others_have_none {p : Raw} (h : p.Checked) {o : Order} (g : o.Good p) {t : Nat} (ht : 10 ≤ t) : o.old t = [] := by
  cases e : o.old t with
  | nil => rfl
  | cons r l =>
    obtain ⟨x, h1, -⟩ := g.row t r 0 ((g.fit t r 0).mpr (by rw [e]; rfl))
    have := (h.its _ _ x h1).2
    have : x.table < 10 := by cases x <;> simp [RawRow.table]
    omega

/-- **The groups are such as `of_rows` asks for.** -/
theorem endings_are {p : Raw} (h : p.Checked) {n : Nat} {l : List Does} (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) {isLibrary : Bool} (groups : groupsOf l = if isLibrary = true then [0, 1, 2, 3, 4, 5, 6, 7] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255])
    (last : ∃ g, l.getLast? = some (.ends g)) {o : Order} {ends : List Ending} (e : follow p n .none_ [] l = some (ok (o, ends))) {count : Nat → Nat} (its : ∀ t, t < 10 → count t = (o.old t).length) :
    o.Good p ∧ (∀ s, .number s ∈ l → (o.new s).isSome) ∧ Endings count isLibrary ends := by
  obtain ⟨m, x, e', k⟩ := follow_ok h l there .none_ [] (Order.none_good p)
  have same : some x = some (ok (o, ends)) := by
    have h1 := follow_enough (Nat.le_max_left m n) e'
    have h2 := follow_enough (Nat.le_max_right m n) e
    rw [← h1, h2]
  cases same
  rcases k with k | ⟨o', more, k, g, -, all, gr, bt, k'⟩
  · cases k
  · simp only [List.nil_append, Out.ok.injEq, Prod.mk.injEq] at k
    obtain ⟨rfl, rfl⟩ := k
    refine ⟨g, all, ⟨by rw [gr, groups], bt.up, fun e he t ht => ?_, fun e he t ht => ?_⟩⟩
    · obtain ⟨g, hg⟩ := last
      obtain ⟨e', h1, h2⟩ := k' g hg
      rw [he] at h1; cases h1
      rw [h2, its t ht]
    · have := bt.high e he t
      rw [others_have_none h g ht] at this
      simpa using this

/-- **The first name is the anonymous one, and the file's, too:** the order begins with it (`Order::new`). -/
theorem first_name {p : Raw} (h : p.Checked) {n : Nat} {l : List Does} (some_ : p.count 0 > 0) (l0 : ∃ l', l = .number (0, 0) :: l') (there : ∀ s, .number s ∈ l → s.2 < p.count s.1) {o : Order} {ends : List Ending} (e : follow p n .none_ [] l = some (ok (o, ends))) : o.new (0, 0) = some 0 := by
  obtain ⟨l', rfl⟩ := l0
  rw [follow] at e
  -- what's behind the first one
  have one : ∀ m, visitLoop p (m + 3) .none_ [(false, (0, 0))] = match p.row 0 0 with
      | ok _ => some (ok (Order.none_.put (0, 0)))
      | no => some no
      | panics => some panics := fun m => by
    rw [visitLoop, ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp some_), ite_eq_right (by simp [Order.none_]), ite_eq_right (by simp)]
    cases c : p.row 0 0 with
    | ok x =>
      have none_ : x.refers = [] := by
        cases d : x.refers with
        | nil => rfl
        | cons q l =>
          -- (its prefix would be a name before it)
          have its := (h.its 0 0 x c).2
          have prefix_ : ∃ r, ((0, r) : Spot) ∈ x.refers := by
            cases x with
            | name y => cases y <;> simp [RawRow.refers, Name.refers] at d ⊢
            | _ => simp [RawRow.table] at its
          obtain ⟨r, hr⟩ := prefix_
          have := h.before 0 0 x c _ hr rfl
          simp at this
      simp only [none_, List.filter_nil, List.map_nil, List.nil_append]
      rw [visitLoop, ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp some_), ite_eq_right (by simp [Order.none_]), ite_eq_left rfl, visitLoop]
    | no => rfl
    | panics => rfl
  cases c : visitLoop p n .none_ [(false, (0, 0))] with
  | none => rw [c] at e; cases e
  | some y =>
    have c' := visitLoop_enough c 3
    rw [one] at c'
    rw [c] at e
    cases d : p.row 0 0 with
    | no => rw [d] at c'; cases c'; cases e
    | panics => exact absurd d (h.calm _ _)
    | ok x =>
      rw [d] at c'
      cases c'
      simp only at e
      have good := (Order.none_.put_good (Order.none_good p) (s := (0, 0)) rfl d (fun q hq => by
        have := (h.its 0 0 x d).2
        cases x with
        | name y =>
          cases y with
          | anonymous => simp [RawRow.refers, Name.refers] at hq
          | _ =>
            have := h.before 0 0 _ d (0, _) (by simp [RawRow.refers, Name.refers]; rfl) rfl
            simp at this
        | _ => simp [RawRow.table] at this)).1
      obtain ⟨m, x, e', k⟩ := follow_ok h l' (fun s hs => there s (List.mem_cons_of_mem _ hs)) _ [] good
      have same : some x = some (ok (o, ends)) := by rw [← follow_enough (Nat.le_max_left m n) e', ← follow_enough (Nat.le_max_right m n) e]
      cases same
      rcases k with k | ⟨o', more, k, g, b, -⟩
      · cases k
      · cases k
        exact b.keeps good g rfl

/-- What a table's row is by its kind. -/
theorem row_of_table {p : Raw} (h : p.Checked) {t i : Nat} {x : RawRow} (e : p.row t i = ok x) : x.table = t := (h.its t i x e).2

/-- **The rows are such as `of_rows` asks for:** each part comes before the row, and no number is larger than there's room for; and each number in an expression is that of a row that there is. -/
theorem rows_fit {p : Raw} (h : p.Checked) (typed : ∀ t r x, p.row t r = ok x → x.Typed) (nameless : ∀ r, p.row 0 r = ok (.name .anonymous) → r = 0) {o : Order} (g : o.Good p) (first : o.new (0, 0) = some 0) (few : ∀ t, t < 10 → (o.old t).length < 2 ^ 32) (names : (o.old 0).length ≤ 2 ^ 31)
    {s : Content} (has : s.Has (p.renumbered o)) :
    (∀ (i : Nat) (n : Name), s.names[i]? = some n → n.Fits i) ∧ (∀ (i : Nat) (l : Level), s.levels[i]? = some l → l.Fits i) ∧ (∀ t, t = 3 ∨ t = 9 → ∀ r ∈ s.lists t, ∀ v ∈ r, v < 2 ^ 32) ∧
      (∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → e.Fits i) ∧ (∀ (i : Nat) (v : Value), s.values[i]? = some v → ∀ x ∈ v.refs, x.Fits i) ∧ s.Closed := by
  obtain ⟨ch, all⟩ := renumbered_checked h g
  have count : ∀ t, (p.renumbered o).count t = (o.old t).length := fun _ => rfl
  have type_ : ∀ t i y, (p.renumbered o).row t i = ok y → y.Typed := fun t i y e => by
    obtain ⟨r, x, -, e2, rfl⟩ := renumbered_from g e
    exact typed_renumber (typed _ _ _ e2)
  -- each row is one of these
  have from_ : ∀ t i, t < 10 → i < s.count t → ∃ x, (p.renumbered o).row t i = ok x ∧ s.row t i = some x.row := fun t i ht lt => by
    obtain ⟨x, e⟩ := all t i (by rw [has.count t ht] at lt; exact lt)
    exact ⟨x, e, has.row t i x ht e⟩
  have low : ∀ t i y, (p.renumbered o).row t i = ok y → ∀ q ∈ y.refers, q.1 < 10 → q.2 < 2 ^ 32 ∧ (q.1 = t → q.2 < i) := fun t i y e q hq ht => by
    have h1 := ch.there t i y e q hq
    rw [count] at h1
    have := few q.1 ht
    exact ⟨by omega, ch.before t i y e q hq⟩
  have name : ∀ t i y, (p.renumbered o).row t i = ok y → ∀ x, ((0, x) : Spot) ∈ y.refers → x < 2 ^ 31 := fun t i y e x hx => by
    have h1 := ch.there t i y e (0, x) hx
    rw [count] at h1
    simp only at h1
    omega
  have count_ : ∀ t i, t < 10 → i < s.count t → i < (o.old t).length := fun t i ht lt => by rw [has.count t ht] at lt; exact lt
  have exprs : ∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → (p.renumbered o).row 4 i = ok (.expr e) := fun i e he => by
    obtain ⟨x, h1, h2⟩ := from_ 4 i (by decide) (List.getElem?_eq_some_iff.mp he).1
    have k := row_of_table ch h1
    unfold Content.row at h2
    simp only [kindOf, he, Option.map_some, Option.some.injEq] at h2
    cases x <;> simp [RawRow.table] at k
    simp only [RawRow.row, Row.expr.injEq] at h2
    rw [h1, h2]
  refine ⟨fun i n hn => ?_, fun i l hl => ?_, fun t ht r hr v hv => ?_, fun i e he => ?_, fun i v hv => ?_, fun i e he => ?_⟩
  · obtain ⟨x, h1, h2⟩ := from_ 0 i (by decide) (List.getElem?_eq_some_iff.mp hn).1
    have k := row_of_table ch h1
    unfold Content.row at h2
    simp only [kindOf, hn, Option.map_some, Option.some.injEq] at h2
    cases x <;> simp [RawRow.table] at k
    simp only [RawRow.row, Row.name.injEq] at h2
    subst h2
    have lt := low 0 i _ h1
    have ty := type_ 0 i _ h1
    cases n with
    | anonymous =>
      -- (the anonymous one is the first of all, which has the first number)
      obtain ⟨r, x, e1, e2, e3⟩ := renumbered_from g h1
      have : x = .name .anonymous := by
        cases x <;> simp only [RawRow.renumber, reduceCtorEq, RawRow.name.injEq] at e3
        rename_i n
        cases n <;> simp only [Name.renumber, reduceCtorEq] at e3
        rfl
      rw [this] at e2
      rw [nameless r e2, first] at e1
      exact (Option.some.inj e1).symm
    | str p x =>
      have a := (lt (0, p) (by simp [RawRow.refers, Name.refers]) (by simp)).2 rfl
      have b := ch.there 0 i _ h1 (1, x) (by simp [RawRow.refers, Name.refers])
      have c := few 1 (by decide)
      rw [count] at b
      simp only at a b
      exact ⟨a, by omega⟩
    | num p x => exact ⟨(lt (0, p) (by simp [RawRow.refers, Name.refers]) (by simp)).2 rfl, ty⟩
    | bigNum p x =>
      have a := (lt (0, p) (by simp [RawRow.refers, Name.refers]) (by simp)).2 rfl
      have b := ch.there 0 i _ h1 (1, x) (by simp [RawRow.refers, Name.refers])
      have c := few 1 (by decide)
      rw [count] at b
      simp only at a b
      exact ⟨a, by omega⟩
  · obtain ⟨x, h1, h2⟩ := from_ 2 i (by decide) (List.getElem?_eq_some_iff.mp hl).1
    have k := row_of_table ch h1
    unfold Content.row at h2
    simp only [kindOf, hl, Option.map_some, Option.some.injEq] at h2
    cases x <;> simp [RawRow.table] at k
    simp only [RawRow.row, Row.level.injEq] at h2
    subst h2
    have lt := low 2 i _ h1
    cases l with
    | zero => trivial
    | succ a => exact (lt (2, a) (by simp [RawRow.refers, Level.refers]) (by simp)).2 rfl
    | max a b | imax a b => exact ⟨(lt (2, a) (by simp [RawRow.refers, Level.refers]) (by simp)).2 rfl, (lt (2, b) (by simp [RawRow.refers, Level.refers]) (by simp)).2 rfl⟩
    | param n | mvar n => exact (lt (0, n) (by simp [RawRow.refers, Level.refers]) (by simp)).1
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have t10 : t < 10 := by rcases ht with e | e <;> subst e <;> decide
    obtain ⟨x, h1, h2⟩ := from_ t i t10 (by rcases ht with e | e <;> subst e <;> exact (List.getElem?_eq_some_iff.mp hi).1)
    have k := row_of_table ch h1
    unfold Content.row at h2
    rcases ht with e | e <;> subst e <;> simp only [kindOf, hi, Option.map_some, Option.some.injEq] at h2 <;> cases x <;> simp [RawRow.table] at k <;> simp only [RawRow.row, Row.list.injEq] at h2 <;> subst h2
    · exact (low 3 i _ h1 (2, v) (by simp [RawRow.refers, hv]) (by simp)).1
    · exact (low 9 i _ h1 (0, v) (by simp [RawRow.refers, hv]) (by simp)).1
  · have h1 := exprs i e he
    have lt := low 4 i _ h1
    have nm := name 4 i _ h1
    have ty := type_ 4 i _ h1
    cases e with
    | app f a => exact ⟨(lt (4, f) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl, (lt (4, a) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl⟩
    | lam x t b k | pi x t b k => exact ⟨nm x (by simp [RawRow.refers, Expr.refers]), (lt (4, t) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl, (lt (4, b) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl, ty⟩
    | let_ x t v b k => exact ⟨nm x (by simp [RawRow.refers, Expr.refers]), (lt (4, t) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl, (lt (4, v) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl, (lt (4, b) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl⟩
    | const c ls => exact ⟨nm c (by simp [RawRow.refers, Expr.refers]), (lt (3, ls) (by simp [RawRow.refers, Expr.refers]) (by simp)).1⟩
    | proj x k y => exact ⟨nm x (by simp [RawRow.refers, Expr.refers]), ty, (lt (4, y) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl⟩
    | mdata d y => exact ⟨(lt (6, d) (by simp [RawRow.refers, Expr.refers]) (by simp)).1, (lt (4, y) (by simp [RawRow.refers, Expr.refers]) (by simp)).2 rfl⟩
    | bvar k => exact ty
    | nat n => exact ty
    | sort l => exact (lt (2, l) (by simp [RawRow.refers, Expr.refers]) (by simp)).1
    | bigNat n => exact (lt (5, n) (by simp [RawRow.refers, Expr.refers]) (by simp)).1
    | str x => exact (lt (1, x) (by simp [RawRow.refers, Expr.refers]) (by simp)).1
    | fvar x | mvar x => exact (lt (0, x) (by simp [RawRow.refers, Expr.refers]) (by simp)).1
  · obtain ⟨x, h1, h2⟩ := from_ 8 i (by decide) (List.getElem?_eq_some_iff.mp hv).1
    have k := row_of_table ch h1
    unfold Content.row at h2
    simp only [kindOf, hv, Option.map_some, Option.some.injEq] at h2
    cases x <;> simp [RawRow.table] at k
    simp only [RawRow.row, Row.value.injEq] at h2
    obtain ⟨e1, e2, e3, e4⟩ := h2
    have t1 := type_ 8 i _ h1
    intro r hr
    rw [e4] at hr
    have lt := fun (q : Spot) (hq : q ∈ r.refers) => low 8 i _ h1 q (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hq⟩)
    cases r with
    | scalar v => exact t1 v hr
    | value v | nat v => exact (lt (8, v) (by simp [Ref.refers]) (by simp)).2 rfl
    | name v => exact (lt (0, v) (by simp [Ref.refers]) (by simp)).1
    | level v => exact (lt (2, v) (by simp [Ref.refers]) (by simp)).1
    | expr v => exact (lt (4, v) (by simp [Ref.refers]) (by simp)).1
    | str v => exact (lt (1, v) (by simp [Ref.refers]) (by simp)).1
  · have h1 := exprs i e he
    have there : ∀ (q : Spot), q ∈ e.refers → q.1 < 10 → q.2 < s.count q.1 := fun q hq ht => by rw [has.count _ ht]; exact ch.there 4 i _ h1 q hq
    have before : ∀ x, ((4, x) : Spot) ∈ e.refers → x < i := fun x hx => ch.before 4 i _ h1 (4, x) hx rfl
    cases e <;> simp_all [Expr.Known, Content.checks, Expr.refers]

/-- **`of_library` comes to an end, whatever the rows are,** with an error where some row can't be read, or else with numbers that fit the rows (`Order.Good`), one for each row that a constant, an official file or a module names and for all that hangs from it; the first name has the first one; and the groups are such as `of_rows`
asks for. `there`: what the constants, the official files and the modules name is there. -/
theorem library_is_numbered {p : Raw} (h : p.Checked) (some_ : p.count 0 > 0) {l : Lib} (there : ∀ s, .number s ∈ ofLibrary p.count l → s.2 < p.count s.1) :
    ∃ n x, follow p n .none_ [] (ofLibrary p.count l) = some x ∧ (x = no ∨ ∃ o ends, x = ok (o, ends) ∧ o.Good p ∧ o.new (0, 0) = some 0 ∧ Endings (fun t => (o.old t).length) true ends ∧
      (∀ c ∈ l.consts, ∀ s ∈ c.names, (o.new s).isSome) ∧ (∀ f ∈ l.heads, ∀ s ∈ f.names, (o.new s).isSome) ∧ ∀ m ∈ l.modules, ∀ s ∈ m.names, (o.new s).isSome) := by
  obtain ⟨n, x, e, k⟩ := follow_ok h (ofLibrary p.count l) there .none_ [] (Order.none_good p)
  refine ⟨n, x, e, ?_⟩
  rcases k with rfl | ⟨o, more, rfl, -⟩
  · exact .inl rfl
  · rw [List.nil_append] at e ⊢
    obtain ⟨g1, g2⟩ := ofLibrary_groups p.count l
    obtain ⟨good, all, ends⟩ := endings_are h (isLibrary := true) there g1 ⟨_, g2⟩ e (count := fun t => (o.old t).length) fun _ _ => rfl
    obtain ⟨b1, b2, b3⟩ := ofLibrary_begins (count := p.count) (l := l)
    have first := first_name h some_ (List.head?_eq_some_iff.mp (by
      unfold ofLibrary firstOfAll
      simp only [List.append_assoc]
      rw [List.head?_append]
      simp [List.filter_cons, some_])) there e
    exact .inr ⟨o, more, rfl, good, first, ends, fun c hc s hs => all s (b1 c hc s hs), fun f hf s hs => all s (b2 f hf s hs), fun m hm s hs => all s (b3 m hm s hs)⟩

/-- `Renumbered::constant`. -/
def Const.renumber (f : Spot → Nat) (c : Const) : Const :=
  { c with name := f (0, c.name), params := f (9, c.params), type := f (4, c.type), value := if c.value = NONE then NONE else f (4, c.value), extra := if c.extra = NONE then NONE else f (8, c.extra) }

/-- **What a constant's row in the file names are the numbers of what it named before.** (So by `what_hangs_is_read` its type is the same term, and so is its value.) -/
theorem const_is_the_same {o : Order} {c : Const} (all : ∀ s ∈ c.names, (o.new s).isSome) :
    o.new (0, c.name) = some (c.renumber o.at_).name ∧ o.new (9, c.params) = some (c.renumber o.at_).params ∧ o.new (4, c.type) = some (c.renumber o.at_).type ∧ (c.value ≠ NONE → o.new (4, c.value) = some (c.renumber o.at_).value) ∧ (c.value = NONE → (c.renumber o.at_).value = NONE) ∧
      (c.extra ≠ NONE → o.new (8, c.extra) = some (c.renumber o.at_).extra) ∧ (c.extra = NONE → (c.renumber o.at_).extra = NONE) := by
  have its : ∀ s ∈ c.names, o.new s = some (o.at_ s) := fun s hs => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (all s hs)
    rw [hi, Order.at_is hi]
  unfold Const.renumber
  refine ⟨its _ (by simp [Const.names]), its _ (by simp [Const.names]), its _ (by simp [Const.names]), fun k => ?_, fun k => by simp [k], fun k => ?_, fun k => by simp [k]⟩
  · simp only [k, ↓reduceIte]; exact its _ (by simp [Const.names, k])
  · simp only [k, ↓reduceIte]; exact its _ (by simp [Const.names, k])

/-! ## Whoever reads the file -/

/-- The row `i` of the table `t` as `TermTables`, `Values` and `Lists` give it of an open file, whose rows are so many: metadata and syntax are read of the bytes. -/
def Row.asRaw (count : Nat → Nat) (i : Nat) : (t : Nat) → Row → Out RawRow
  | 0, .name n => ok (.name n)
  | 1, .text b => ok (.str b)
  | 2, .level l => ok (.level l)
  | 3, .list l => ok (.levels l)
  | 4, .expr e => ok (.expr e)
  | 5, .text b => ok (.nat b)
  | 6, .text b => do ok (.mdata (← takeMData count b))
  | 7, .text b => do ok (.syn (← takeSyn count i b))
  | 8, .value k t sc refs => ok (.value k t sc refs)
  | 9, .list l => ok (.list l)
  | _, _ => no

/-- The open file, for whoever goes from a row to what it refers to. -/
def Opened.raw (f : Opened) (j : Junk) : Raw where
  count := fun t => (f.tables t).n
  row := fun t i => if t ≥ 10 then no else do Row.asRaw (fun t => (f.tables t).n) i t (← f.own j t i)

theorem Hangs.of_rows {p q : Raw} (same : ∀ t i, p.row t i = q.row t i) {s : Spot} {x : Tree} (h : Hangs p s x) : Hangs q s x := by
  induction h with
  | node row count _ ih => exact .node (by rw [← same]; exact row) count ih

/-- What a row refers to is of the first ten tables. -/
theorem refers_ten {x : RawRow} : ∀ s ∈ x.refers, s.1 < 10 := fun s hs => by
  have top : x.table < 10 ∧ rankOf x.table ≤ 5 := by cases x <;> simp [RawRow.table, rankOf]
  rcases refers_down s hs with c | c
  · omega
  · rcases Nat.lt_or_ge s.1 10 with k | k
    · exact k
    · have : rankOf s.1 = 5 := by
        unfold rankOf
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega

/-- Whoever opens the file knows how many rows each table has. -/
theorem each_count_is_read {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (t : Nat), t < TABLES → ((k.opened hash (file ++ behind) room).tables t).n = s.count t := by
  obtain ⟨k, e, -, cut, group, r⟩ := what_is_written_is_opened hashed right h behind
  refine ⟨k, e, fun room t ht => ?_⟩
  obtain ⟨behind', -, agree⟩ := r room
  obtain ⟨x, T, -, -, h3, h4, -⟩ := written_table right.fits cut group g.rest.makers.length behind' ht
  rw [agree.tables t ht, h3, h4]

/-- **Whoever opens the file that was written of these rows and asks for one gets it as it was put in,** whatever it is made of: `o` is the order in which they were numbered, `s` what `of_rows` was given of them and of the rest, `file` what it made. -/
theorem rows_are_read {p : Raw} (h : p.Checked) (typed : ∀ t r x, p.row t r = ok x → x.Typed) {o : Order} (g : o.Good p) {hash : Bytes → Bytes} {w : Given} {s : Content} (has : s.Has (p.renumbered o)) {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : w.Right s) (closed : s.Closed)
    (written : ofRows hash w s = ok file) (behind : Bytes) :
    ∃ k, openFile hash w.number (file ++ behind) = ok k ∧ (∀ (room : Nat → Bytes) (j : Junk) (t id : Nat), t < TABLES → (k.opened hash (file ++ behind) room).own j t id = match s.row t id with
      | some row => ok row
      | none => no) ∧ ∀ (room : Nat → Bytes) (j : Junk) (t i : Nat), ((k.opened hash (file ++ behind) room).raw j).row t i = (p.renumbered o).row t i := by
  obtain ⟨k, e, read⟩ := each_row_is_read hashed right closed written behind
  obtain ⟨k', e', counts⟩ := each_count_is_read hashed right written behind
  rw [e] at e'; cases e'
  refine ⟨k, e, read, fun room j t i => ?_⟩
  obtain ⟨ch, all⟩ := renumbered_checked h g
  have count : ∀ t, t < 10 → ((k.opened hash (file ++ behind) room).tables t).n = (p.renumbered o).count t := fun t ht => by rw [counts room t (by unfold TABLES; omega), has.count t ht]
  -- the readers of metadata and of syntax ask for rows of the first ten tables alone
  unfold Opened.raw
  simp only
  by_cases ht : t ≥ 10
  · rw [ite_eq_left ht]
    unfold Raw.renumbered
    simp only
    rw [others_have_none h g ht]
    simp
  · rw [ite_eq_right ht, read room j t i (by unfold TABLES; omega)]
    rcases Nat.lt_or_ge i ((p.renumbered o).count t) with lt | ge
    · obtain ⟨x, hx⟩ := all t i lt
      rw [has.row t i x (by omega) hx, hx]
      simp only [ok_then]
      have k := row_of_table ch hx
      have ty : x.Typed := by
        obtain ⟨r, y, -, e2, rfl⟩ := renumbered_from g hx
        exact typed_renumber (typed _ _ _ e2)
      subst k
      have few : ∀ t, t < 10 → (p.renumbered o).count t < 2 ^ 32 := fun t ht => by rw [← has.count t ht]; exact right.fits.count t
      have few' : Few fun t => ((k.opened hash (file ++ behind) room).tables t).n := fun t ht => by
        have := few t ht
        show ((k.opened hash (file ++ behind) room).tables t).n ≤ 2 ^ 64
        rw [count t ht]; omega
      have there : There (fun t => ((k.opened hash (file ++ behind) room).tables t).n) x.refers := fun q hq => by
        show q.2 < ((k.opened hash (file ++ behind) room).tables q.1).n
        rw [count _ (refers_ten q hq)]
        exact ch.there _ _ _ hx q hq
      cases x <;> simp only [RawRow.row, RawRow.table, Row.asRaw]
      · rename_i l
        rw [mdata_is few' there ty.1 ty.2]; rfl
      · rename_i y
        have lt' : i < 2 ^ 64 := by have := few 7 (by decide); simp only [RawRow.table] at lt; omega
        rw [syn_is few' (Nat.le_of_lt lt') there (fun z hz => ch.before _ _ _ hx (7, z) hz rfl) ty]; rfl
    · have none_ : s.row t i = none := by
        cases c : s.row t i with
        | none => rfl
        | some y =>
          have := has.count t (by omega)
          have lt : i < s.count t := by
            unfold Content.row at c
            unfold Content.count
            split at c <;> simp only [Option.map_eq_some_iff] at c <;> obtain ⟨_, c, -⟩ := c <;> exact (List.getElem?_eq_some_iff.mp c).1
          omega
      rw [none_]
      have : (o.old t).length ≤ i := ge
      unfold Raw.renumbered
      simp only
      rw [ite_eq_left this]; rfl

/-- **What hangs from a row hangs from it for whoever reads the file that was written of all:** the same term, the same name, the same value. `o` is the order in which the rows were numbered, `s` what `of_rows` was given of them and of the rest, `file` what it made. -/
theorem what_hangs_is_read {p : Raw} (h : p.Checked) (typed : ∀ t r x, p.row t r = ok x → x.Typed) {o : Order} (g : o.Good p) {hash : Bytes → Bytes} {w : Given} {s : Content} (has : s.Has (p.renumbered o)) {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : w.Right s) (closed : s.Closed)
    (written : ofRows hash w s = ok file) (behind : Bytes) :
    ∃ k, openFile hash w.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (j : Junk) (r : Spot) (i : Nat), o.new r = some i → ∀ x, Hangs ((k.opened hash (file ++ behind) room).raw j) (r.1, i) x ↔ Hangs p r x := by
  obtain ⟨k, e, -, same⟩ := rows_are_read h typed g has hashed right closed written behind
  refine ⟨k, e, fun room j r i hi x => ?_⟩
  have same := same room j
  rw [← same_tree g hi x]
  exact ⟨Hangs.of_rows same, Hangs.of_rows fun t i => (same t i).symm⟩

end RowsOfAFile
