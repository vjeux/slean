import RowsOfAFile.Walk

/-!
# What's so of the objects of rows

With more rows a row is the same object (`mono`), and what Lean keeps beside a name, a level or an expression follows from the row alone (`one`).
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {p q : Reader}

theorem NameIs.mono (le : p.Le q) {r h : Nat} {o : Obj} (i : NameIs K p r o h) : NameIs K q r o h := by
  induction i with
  | anonymous row => exact .anonymous (le _ _ _ row)
  | str row _ text ih => exact .str (le _ _ _ row) ih (le _ _ _ text)
  | num row _ ih => exact .num (le _ _ _ row) ih
  | big row _ digits large ih => exact .big (le _ _ _ row) ih (le _ _ _ digits) large
theorem LevelIs.mono (le : p.Le q) {r w : Nat} {o : Obj} (i : LevelIs K p r o w) : LevelIs K q r o w := by
  induction i with
  | zero row => exact .zero (le _ _ _ row)
  | succ row _ word ih => exact .succ (le _ _ _ row) ih word
  | max row _ _ word i1 i2 => exact .max (le _ _ _ row) i1 i2 word
  | imax row _ _ word i1 i2 => exact .imax (le _ _ _ row) i1 i2 word
  | param row name => exact .param (le _ _ _ row) (name.mono le)
  | mvar row name => exact .mvar (le _ _ _ row) (name.mono le)
theorem LevelsIs.mono (le : p.Le q) {r : Nat} {o : Obj} {v : K.Levels} (i : LevelsIs K p r o v) : LevelsIs K q r o v := by
  cases i with
  | mk row each => exact .mk (le _ _ _ row) (each.mono fun _ _ h => h.mono le)
theorem NatIs.mono (le : p.Le q) {v : NatOf} {n : Nat} (i : NatIs p v n) : NatIs q v n := by
  cases i with
  | small short => exact .small short
  | big row large => exact .big (le _ _ _ row) large
theorem SubIs.mono (le : p.Le q) {s : Sub} {o : Obj} (i : SubIs p s o) : SubIs q s o := by
  cases i with
  | mk text => exact .mk (le _ _ _ text)
theorem InfoIs.mono (le : p.Le q) {s : Info} {o : Obj} (i : InfoIs p s o) : InfoIs q s o := by
  cases i with
  | original a b => exact .original (a.mono le) (b.mono le)
  | synthetic => exact .synthetic
  | none => exact .none
theorem PreIs.mono (le : p.Le q) {s : Pre} {o : Obj} (i : PreIs K p s o) : PreIs K q s o := by
  cases i with
  | space name => exact .space (name.mono le)
  | decl name each => exact .decl (name.mono le) (each.mono fun _ _ h => le _ _ _ h)
theorem SynIs.mono (le : p.Le q) {r : Nat} {o : Obj} (i : SynIs K p r o) : SynIs K q r o := by
  induction i with
  | missing row => exact .missing (le _ _ _ row)
  | node row info kind count _ ih => exact .node (le _ _ _ row) (info.mono le) (kind.mono le) count ih
  | atom row info text => exact .atom (le _ _ _ row) (info.mono le) (le _ _ _ text)
  | ident row info raw name each => exact .ident (le _ _ _ row) (info.mono le) (raw.mono le) (name.mono le) (each.mono fun _ _ h => h.mono le)
theorem DataIs.mono (le : p.Le q) {v : Data} {o : Obj} (i : DataIs K p v o) : DataIs K q v o := by
  cases i with
  | str text => exact .str (le _ _ _ text)
  | bool => exact .bool
  | name name => exact .name (name.mono le)
  | nat its => exact .nat (its.mono le)
  | int its => exact .int (its.mono le)
  | syn its => exact .syn (its.mono le)
theorem EntryIs.mono (le : p.Le q) {v : Nat × Data} {o : Obj} (i : EntryIs K p v o) : EntryIs K q v o := by
  cases i with
  | mk key value => exact .mk (key.mono le) (value.mono le)
theorem MDataIs.mono (le : p.Le q) {r : Nat} {o : Obj} (i : MDataIs K p r o) : MDataIs K q r o := by
  cases i with
  | mk row each => exact .mk (le _ _ _ row) (each.mono fun _ _ h => h.mono le)
theorem ExprIs.mono (le : p.Le q) {r w : Nat} {o : Obj} (i : ExprIs K p r o w) : ExprIs K q r o w := by
  induction i with
  | bvar row word => exact .bvar (le _ _ _ row) word
  | fvar row name => exact .fvar (le _ _ _ row) (name.mono le)
  | mvar row name => exact .mvar (le _ _ _ row) (name.mono le)
  | sort row level => exact .sort (le _ _ _ row) (level.mono le)
  | const row name levels => exact .const (le _ _ _ row) (name.mono le) (levels.mono le)
  | app row _ _ i1 i2 => exact .app (le _ _ _ row) i1 i2
  | lam row name _ _ i1 i2 => exact .lam (le _ _ _ row) (name.mono le) i1 i2
  | pi row name _ _ i1 i2 => exact .pi (le _ _ _ row) (name.mono le) i1 i2
  | let_ row name _ _ _ i1 i2 i3 => exact .let_ (le _ _ _ row) (name.mono le) i1 i2 i3
  | nat row short => exact .nat (le _ _ _ row) short
  | bigNat row its => exact .bigNat (le _ _ _ row) (its.mono le)
  | str row text => exact .str (le _ _ _ row) (le _ _ _ text)
  | mdata row its _ i1 => exact .mdata (le _ _ _ row) (its.mono le) i1
  | proj row name _ i1 => exact .proj (le _ _ _ row) (name.mono le) i1
theorem RefIs.mono (le : p.Le q) {r : Ref} {o : Obj} (i : RefIs K p r o) : RefIs K q r o := by
  induction i with
  | scalar => exact .scalar
  | name its => exact .name (its.mono le)
  | level its => exact .level (its.mono le)
  | expr its => exact .expr (its.mono le)
  | str text => exact .str (le _ _ _ text)
  | ctor row count _ ih => exact .ctor (le _ _ _ row) count ih
  | array row count _ ih => exact .array (le _ _ _ row) count ih
  | sarray row small => exact .sarray (le _ _ _ row) small
  | thunk row _ ih => exact .thunk (le _ _ _ row) ih
  | task row _ ih => exact .task (le _ _ _ row) ih
  | num row small => exact .num (le _ _ _ row) small

/-! ## A row is one object -/

theorem NameIs.one {r h h' : Nat} {o o' : Obj} (i : NameIs K p r o h) (j : NameIs K p r o' h') : o = o' ∧ h = h' := by
  induction i generalizing o' h' with
  | anonymous row => cases j <;> simp_all
  | str row _ text ih => cases j with
    | str row' above' text' =>
      rw [row] at row'; cases row'
      rw [text] at text'; cases text'
      obtain ⟨rfl, rfl⟩ := ih above'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | num row _ ih => cases j with
    | num row' above' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := ih above'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | big row _ digits _ ih => cases j with
    | big row' above' digits' _ =>
      rw [row] at row'; cases row'
      rw [digits] at digits'; have := K.digits_inj _ _ (RawRow.str.inj (Option.some.inj digits')); subst this
      obtain ⟨rfl, rfl⟩ := ih above'; exact ⟨rfl, rfl⟩
    | _ => simp_all
theorem LevelIs.one {r v v' : Nat} {o o' : Obj} (i : LevelIs K p r o v) (j : LevelIs K p r o' v') : o = o' ∧ v = v' := by
  induction i generalizing o' v' with
  | zero row => cases j <;> simp_all
  | succ row _ word ih => cases j with
    | succ row' its' word' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := ih its'; rw [word] at word'; cases word'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | max row _ _ word i1 i2 => cases j with
    | max row' a b word' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; rw [word] at word'; cases word'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | imax row _ _ word i1 i2 => cases j with
    | imax row' a b word' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; rw [word] at word'; cases word'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | param row name => cases j with
    | param row' name' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | mvar row name => cases j with
    | mvar row' name' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; exact ⟨rfl, rfl⟩
    | _ => simp_all
theorem LevelsIs.one {r : Nat} {v v' : K.Levels} {o o' : Obj} (i : LevelsIs K p r o v) (j : LevelsIs K p r o' v') : o = o' ∧ v = v' := by
  cases i with
  | mk row each => cases j with
    | mk row' each' =>
      rw [row] at row'; cases row'
      have := each.one each' fun a x y h h' => Prod.ext (h.one h').1 (h.one h').2
      rw [this]; exact ⟨rfl, rfl⟩
theorem NatIs.one {v : NatOf} {n m : Nat} (i : NatIs p v n) (j : NatIs p v m) : n = m := by
  cases i with
  | small => cases j; rfl
  | big row => cases j with
    | big row' => rw [row] at row'; exact natBytes_inj (RawRow.nat.inj (Option.some.inj row'))

theorem SubIs.one {x : Sub} {o o' : Obj} (i : SubIs p x o) (j : SubIs p x o') : o = o' := by
  cases i with | mk t => cases j with | mk t' => rw [t] at t'; cases t'; rfl
theorem InfoIs.one {x : Info} {o o' : Obj} (i : InfoIs p x o) (j : InfoIs p x o') : o = o' := by
  cases i with
  | original a b => cases j with | original a' b' => rw [a.one a', b.one b']
  | synthetic => cases j; rfl
  | none => cases j; rfl
theorem texts_one {fields : List Nat} {a b : List Bytes} (h : Each (fun s b => p 1 s = some (.str b)) fields a) (h' : Each (fun s b => p 1 s = some (.str b)) fields b) : a = b :=
  h.one h' fun _ _ _ x y => by rw [x] at y; cases y; rfl
theorem PreIs.one {x : Pre} {o o' : Obj} (i : PreIs K p x o) (j : PreIs K p x o') : o = o' := by
  cases i with
  | space n => cases j with | space n' => rw [(n.one n').1]
  | decl n each => cases j with | decl n' each' => rw [(n.one n').1, texts_one each each']

/-- The same of lists whose elements are one by the way they come about. -/
theorem list_one {α : Type} {R : α → Obj → Prop} {args : List α} {l l' : List Obj} (count : l.length = args.length) (count' : l'.length = args.length) (each : ∀ (j : Nat) (x : α) (t : Obj), args[j]? = some x → l'[j]? = some t → R x t)
    (one : ∀ (j : Nat) (x : α) (t : Obj), args[j]? = some x → l[j]? = some t → ∀ t', R x t' → t = t') : l = l' := by
  apply List.ext_getElem?
  intro k
  rcases Nat.lt_or_ge k args.length with c | c
  · have a := List.getElem?_eq_getElem c
    have b := List.getElem?_eq_getElem (l := l) (i := k) (by omega)
    have b' := List.getElem?_eq_getElem (l := l') (i := k) (by omega)
    rw [b, b', one k _ _ a b _ (each k _ _ a b')]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem SynIs.one {r : Nat} {o o' : Obj} (i : SynIs K p r o) (j : SynIs K p r o') : o = o' := by
  induction i generalizing o' with
  | missing row => cases j <;> simp_all
  | node row info kind count _ ih => cases j with
    | node row' info' kind' count' each' =>
      rw [row] at row'; cases row'
      rw [info.one info', (kind.one kind').1, list_one (R := SynIs K p) count count' each' fun k x t h1 h2 t' h3 => ih k x t h1 h2 h3]
    | _ => simp_all
  | atom row info text => cases j with
    | atom row' info' text' => rw [row] at row'; cases row'; rw [text] at text'; cases text'; rw [info.one info']
    | _ => simp_all
  | ident row info raw name each => cases j with
    | ident row' info' raw' name' each' =>
      rw [row] at row'; cases row'
      rw [info.one info', raw.one raw', (name.one name').1, each.one each' fun _ _ _ x y => x.one y]
    | _ => simp_all
theorem DataIs.one {x : Data} {o o' : Obj} (i : DataIs K p x o) (j : DataIs K p x o') : o = o' := by
  cases i with
  | str t => cases j with | str t' => rw [t] at t'; cases t'; rfl
  | bool => cases j; rfl
  | name n => cases j with | name n' => rw [(n.one n').1]
  | nat n => cases j with | nat n' => rw [n.one n']
  | int n => cases j with | int n' => rw [n.one n']
  | syn n => cases j with | syn n' => rw [n.one n']
theorem MDataIs.one {r : Nat} {o o' : Obj} (i : MDataIs K p r o) (j : MDataIs K p r o') : o = o' := by
  cases i with
  | mk row each => cases j with
    | mk row' each' =>
      rw [row] at row'; cases row'
      rw [each.one each' fun _ _ _ x y => by cases x with | mk k v => cases y with | mk k' v' => rw [(k.one k').1, v.one v']]

theorem ExprIs.one {r v v' : Nat} {o o' : Obj} (i : ExprIs K p r o v) (j : ExprIs K p r o' v') : o = o' ∧ v = v' := by
  induction i generalizing o' v' with
  | bvar row word => cases j with
    | bvar row' word' => rw [row] at row'; cases row'; rw [word] at word'; cases word'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | fvar row name => cases j with
    | fvar row' name' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | mvar row name => cases j with
    | mvar row' name' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | sort row level => cases j with
    | sort row' level' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := level.one level'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | const row name levels => cases j with
    | const row' name' levels' => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; obtain ⟨rfl, rfl⟩ := levels.one levels'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | app row _ _ i1 i2 => cases j with
    | app row' a b => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | lam row name _ _ i1 i2 => cases j with
    | lam row' name' a b => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | pi row name _ _ i1 i2 => cases j with
    | pi row' name' a b => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | let_ row name _ _ _ i1 i2 i3 => cases j with
    | let_ row' name' a b c => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; obtain ⟨rfl, rfl⟩ := i3 c; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | nat row _ => cases j with
    | nat row' _ => rw [row] at row'; cases row'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | bigNat row its => cases j with
    | bigNat row' its' => rw [row] at row'; cases row'; rw [its.one its']; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | str row text => cases j with
    | str row' text' => rw [row] at row'; cases row'; rw [text] at text'; cases text'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | mdata row its _ i1 => cases j with
    | mdata row' its' a => rw [row] at row'; cases row'; rw [its.one its']; obtain ⟨rfl, rfl⟩ := i1 a; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | proj row name _ i1 => cases j with
    | proj row' name' a => rw [row] at row'; cases row'; obtain ⟨rfl, rfl⟩ := name.one name'; obtain ⟨rfl, rfl⟩ := i1 a; exact ⟨rfl, rfl⟩
    | _ => simp_all

end

end RowsOfAFile
