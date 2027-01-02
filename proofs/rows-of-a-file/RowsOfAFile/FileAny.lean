import RowsOfAFile.File

/-!
# Whoever asks for a row of any file gets one, or an error
-/

namespace RowsOfAFile

open Out

/-- What `Form::open` has checked of a file, whatever its bytes are, that has so many pieces and says of each how long it is; and what `read_piece` makes sure of: a piece is as long as that, with 16 bytes behind it, or there's none. -/
structure Opened.Checked (f : Opened) (sizes : List Nat) : Prop where
  tables : ∀ t, t < TABLES → RowsRight sizes.length sizes (f.tables t) ∧ (f.tables t).n < 2 ^ 32
  bytes : ∀ c size, sizes[c]? = some size → Calm (f.bytes c) ∧ ∀ b, f.bytes c = ok b → b.length = size + 16
  small : ∀ size ∈ sizes, size < 2 ^ 32
  begins : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → (f.begins t).length = (if (f.tables t).pieces = 0 then 0 else (f.tables t).pieces + 1) ∧ ∀ (i x y : Nat), (f.begins t)[i]? = some x → (f.begins t)[i + 1]? = some y → x ≤ y
  words : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → ∀ x ∈ f.begins t, x < 2 ^ 32
  firsts : ∀ t, t = 12 ∨ t = 13 → (f.firsts t).length = (f.tables t).pieces
  shapes : ∀ s ∈ f.shapes, s.kinds.length = 16
  modules : ∀ m ∈ f.modules, ModuleRight m

/-- What a row of the table is that somebody got: its parts in its own table come before it, only the first name is the anonymous one, and each number in an expression is one that the reader knows (`RowCheck`: of an expression that it comes before the row).
References to other tables are numbers of theirs, or whoever goes there gets an error. -/
def Row.Right (id : Nat) (c : Checks) : Row → Prop
  | .name n => (n = .anonymous → id = 0) ∧ ∀ p k, (n = .str p k ∨ n = .num p k ∨ n = .bigNum p k) → p < id
  | .level l => ∀ p, (l = .succ p ∨ (∃ q, l = .max p q ∨ l = .max q p ∨ l = .imax p q ∨ l = .imax q p)) → p < id
  | .expr e => e.Known c
  | .value _ _ _ refs => ∀ v, (.value v ∈ refs ∨ .nat v ∈ refs) → v < id
  | _ => True

theorem Row.right_index (h n : Nat) (f : Option Nat) (id : Nat) (c : Checks) : (Row.index h n f).Right id c := True.intro

theorem earlierAll_ok (id : Nat) (l : List Ref) : Calm (earlierAll id l) ∧ ∀ m, earlierAll id l = ok m → ∀ v, (.value v ∈ m ∨ .nat v ∈ m) → v < id := by
  induction l with
  | nil => exact ⟨nofun, fun m h v hv => by cases h; simp at hv⟩
  | cons r l ih =>
    rw [earlierAll]
    have calm : Calm (earlier id r) := by
      cases r <;> simp only [earlier] <;> first | exact calm_ok _ | (split; exact calm_no; exact calm_ok _)
    refine ⟨calm_then calm fun _ _ => calm_then ih.1 fun _ _ => calm_ok _, fun m h v hv => ?_⟩
    obtain ⟨x, h1, h⟩ := then_ok.mp h
    obtain ⟨m', h2, h⟩ := then_ok.mp h
    cases h
    obtain ⟨-, e⟩ := earlier_ok h1
    rcases hv with hv | hv
    · rcases List.mem_cons.mp hv with g | g
      · exact e v (.inl g.symm)
      · exact ih.2 m' h2 v (.inl g)
    · rcases List.mem_cons.mp hv with g | g
      · exact e v (.inr g.symm)
      · exact ih.2 m' h2 v (.inr g)

theorem farCounts_calm (b : Bytes) (k p : Nat) : Calm (farCounts b k p) := by
  induction k generalizing p with
  | zero => exact calm_ok _
  | succ k ih => exact calm_then (readCount_calm b p) fun _ _ => calm_then (ih _) fun _ _ => calm_ok _

/-- **Whoever asks a file for a row, whatever is in the file, gets a row whose parts come before it, or an error; and never anything else,** nor a panic. -/
theorem any_file_does_no_harm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (c : Checks) {t : Nat} (ht : t < TABLES) (id : Nat) : Calm (f.ask j c t id) ∧ ∀ row, f.ask j c t id = ok row → row.Right id c := by
  unfold Opened.ask
  split
  · exact ⟨nofun, nofun⟩
  · next lt =>
    obtain ⟨right, top⟩ := h.tables t ht
    obtain ⟨a, i, k, r, s, e1, ar⟩ := rowAt_is right (row := id) (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6, size, a7, a8, a9⟩ := ar.fits right
    rw [e1]
    simp only [ok_then]
    obtain ⟨cb, kb⟩ := h.bytes a.piece size a7
    cases hb : f.bytes a.piece with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd hb cb
    | ok b =>
      have lb := kb b hb
      have sm := h.small size (List.mem_of_getElem? a7)
      simp only [ok_then]
      have b16 : b.length < 2 ^ 32 + 16 := by omega
      have rowsTop : a.first + a.rows < 2 ^ 32 := by
        have := right.right.small s (List.mem_of_getElem? ar.next)
        omega
      -- which one of the table's pieces it is
      have ord : a.ordinal < (f.tables t).pieces := by
        obtain ⟨-, -, b3, -, -⟩ := right.right.step i r s ar.run ar.next
        have hk := (ceilDiv_lt (Nat.two_pow_pos r.shift)).mpr (show k * 2 ^ r.shift < s.row - r.row by have := ar.first; have := ar.inside; omega)
        have il := (List.getElem?_eq_some_iff.mp ar.next).1
        have hl : (f.tables t).runs[(f.tables t).runs.length - 1]? = some (f.tables t).runs[(f.tables t).runs.length - 1] := List.getElem?_eq_getElem (by omega)
        have := (right.right.up (i := i + 1) (j := (f.tables t).runs.length - 1) (by omega) ar.next hl).2.2.1
        have := ar.ordinal
        unfold Rows.pieces
        rw [List.getLast?_eq_getElem?, hl]
        simp only; omega
      have its : Calm (f.its t a.ordinal) ∧ ∀ n, f.its t a.ordinal = ok (some n) → n < 2 ^ 32 := by
        unfold Opened.its
        split
        · next g =>
          obtain ⟨len, up⟩ := h.begins t g
          rw [ite_eq_right (by omega)] at len
          have h1 : (f.begins t)[a.ordinal]? = some (f.begins t)[a.ordinal] := List.getElem?_eq_getElem (by omega)
          have h2 : (f.begins t)[a.ordinal + 1]? = some (f.begins t)[a.ordinal + 1] := List.getElem?_eq_getElem (by omega)
          rw [idx_is h2, idx_is h1]
          simp only [ok_then]
          rw [sub_is (up _ _ _ h1 h2)]
          refine ⟨calm_ok _, fun n hn => ?_⟩
          have := h.words t g _ (List.mem_of_getElem? h2)
          cases hn; omega
        · exact ⟨calm_ok _, nofun⟩
      -- a piece that's worked out, and a row of it
      have step : ∀ {α β : Type} {x : Out α} {g : α → Out β} {P : β → Prop}, Calm x → (∀ a, x = ok a → Calm (g a) ∧ ∀ b, g a = ok b → P b) → Calm (x >>= g) ∧ ∀ b, (x >>= g) = ok b → P b := by
        intro α β x g P c1 k1
        refine ⟨calm_then c1 fun a ha => (k1 a ha).1, fun b hb => ?_⟩
        obtain ⟨a, h1, h2⟩ := then_ok.mp hb
        exact (k1 a h1).2 b h2
      cases hk : kindOf t with
      | names =>
        simp only
        refine step (calm_then (readCount_calm b 0) fun _ _ => calm_ok _) fun size e => ?_
        obtain ⟨c1, k1⟩ := names_ok (b := b) (to := j.bytes size) (first := a.first) (rows := a.rows) (by rw [e]; simp) (by omega)
        refine step c1 fun w hw => ?_
        obtain ⟨n, hn⟩ := k1 w hw a.place a3
        rw [hn]
        simp only [ok_then]
        refine step ?_ fun m hm => ⟨calm_ok _, fun row hr => ?_⟩
        · cases n <;> simp only [nameRight] <;> split <;> nofun
        · cases hr
          obtain ⟨e', k2, k3⟩ := nameRight_ok hm
          subst e'
          exact ⟨k2, k3⟩
      | texts =>
        simp only
        refine step its.1 fun long _ => ?_
        obtain ⟨c1, k1⟩ := texts_ok (b := b) (rows := a.rows) (long := long) (to := j.words (a.rows + 2)) b16 rfl
        refine step c1 fun w hw => ?_
        obtain ⟨x, hx⟩ := k1 w hw a.place a3
        rw [hx]
        exact ⟨calm_ok _, fun row hr => by cases hr; trivial⟩
      | levels =>
        simp only
        obtain ⟨c1, k1⟩ := columnsWork_ok (b := b) (each := 4) (rows := a.rows) (columns := 3) (to := j.words (a.rows * 3)) rfl
        refine step c1 fun w hw => ?_
        obtain ⟨c2, k2⟩ := levelAt_ok (id := id) (k1 w hw) a3
        exact step c2 fun l hl => ⟨calm_ok _, fun row hr => by cases hr; exact k2 l hl⟩
      | lists =>
        simp only
        refine step its.1 fun many _ => ?_
        obtain ⟨c1, k1⟩ := lists_ok (b := b) (rows := a.rows) (many := many) (to := j.words (listSize b a.rows)) b16 rfl
        refine step c1 fun w hw => ?_
        obtain ⟨x, hx⟩ := k1 w hw a.place (a.place + 1) (by omega) (by omega)
        rw [hx]
        exact ⟨calm_ok _, fun row hr => by cases hr; trivial⟩
      | exprs =>
        simp only
        refine step (calm_then (readCount_calm b 0) fun _ _ => calm_ok _) fun size e => ?_
        obtain ⟨⟨n, p⟩, h1, h2⟩ := then_ok.mp e
        have h2 := Out.ok.inj h2
        rcases exprWork_is (b := b) (rows := a.rows) (to := j.bytes size) h1 (by simp [← h2]) b16 with ⟨no, -⟩ | ⟨w, far, q, cs, yes, -, -, worked⟩
        · rw [no]; exact ⟨nofun, nofun⟩
        · rw [yes]
          simp only [ok_then]
          obtain ⟨c2, k2⟩ := exprRow_ok worked a3 id c
          exact step c2 fun x hx => ⟨calm_ok _, fun row hr => by cases hr; exact k2 x hx⟩
      | values =>
        simp only
        have calm : Calm (valueFar b a.rows) := calm_then (farCounts_calm b 8 0) fun _ _ => by simp only; split; exact calm_ok _; exact calm_no
        refine step its.1 fun long hl => step (calm_of _) fun objects ho => ?_
        have top : objects < 2 ^ 32 := by
          cases long with
          | none => cases ho
          | some n => cases ho; exact its.2 _ hl
        refine step (calm_then calm fun _ _ => calm_ok _) fun size e => ?_
        obtain ⟨⟨n, end_, p⟩, h1, h2⟩ := then_ok.mp e
        have h2 := Out.ok.inj h2
        rcases valueWork_is (b := b) (rows := a.rows) (shapes := f.shapes) (objects := objects) (to := j.words size) h1 (by simp [Junk.words, ← h2]) b16 with ⟨no, -⟩ | ⟨w, fars, S, says, cs, q, controls, yes, eo, -, worked⟩
        · rw [no]; exact ⟨nofun, nofun⟩
        · rw [yes]
          simp only [ok_then]
          obtain ⟨found, r1, -, r2⟩ := valueRow_ok worked b16 (by omega) h.shapes a3
          rw [r1]
          simp only [ok_then]
          refine step (refsOn_zero _ _ _ _ ▸ ((r2 id).2 0).1) fun refs _ => ?_
          obtain ⟨c3, k3⟩ := earlierAll_ok id refs
          exact step c3 fun x hx => ⟨calm_ok _, fun row hr => by cases hr; exact k3 x hx⟩
      | consts =>
        simp only
        obtain ⟨c1, k1⟩ := columnsWork_ok (b := b) (each := 4) (rows := a.rows) (columns := 6) (to := j.words (a.rows * 6)) rfl
        refine step c1 fun w hw => ?_
        exact step (constAt_calm (k1 w hw) a3) fun l _ => ⟨calm_ok _, fun row hr => by cases hr; trivial⟩
      | parts =>
        simp only
        obtain ⟨c1, k1⟩ := columnsWork_ok (b := b) (each := 8) (rows := a.rows) (columns := 7) (to := j.words (a.rows * 7)) rfl
        refine step c1 fun w hw => ?_
        exact step (partAt_ok (k1 w hw) a3 h.modules).1 fun l _ => ⟨calm_ok _, fun row hr => by cases hr; trivial⟩
      | index named =>
        simp only
        have t12 : t = 12 ∨ t = 13 := by
          unfold kindOf at hk
          split at hk <;> simp_all
        have lt : a.ordinal < (f.firsts t).length := by rw [h.firsts t t12]; exact ord
        have hf : (f.firsts t)[a.ordinal]? = some (f.firsts t)[a.ordinal] := List.getElem?_eq_getElem lt
        rw [idx_is hf]
        simp only [ok_then]
        obtain ⟨c1, k1⟩ := index_ok (b := b) (first := (f.firsts t)[a.ordinal]) (rows := a.rows) (named := named) (to := j.words (indexSize a.rows named)) rfl
        refine step c1 fun w hw => ?_
        have lw := k1 w hw
        unfold indexSize at lw
        rw [Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
        simp only [ok_then]
        cases named with
        | false => exact ⟨calm_ok _, fun row hr => by cases Out.ok.inj hr; exact Row.right_index _ _ _ id c⟩
        | true =>
          simp only [↓reduceIte] at lw ⊢
          rw [Words.get, ite_eq_left (by omega)]
          exact ⟨calm_ok _, fun row hr => by cases Out.ok.inj hr; exact Row.right_index _ _ _ id c⟩

end RowsOfAFile
