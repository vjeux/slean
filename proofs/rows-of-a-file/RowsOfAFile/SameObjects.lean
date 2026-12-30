import RowsOfAFile.Module

/-!
# Whoever opens a module's own file has the module's objects

`the_same_objects`: of the rows that are read of the file that was written, each official file's object is made again (`parts_of_range` for an import, `files_of` for the official files), and it's the one that the module had.
-/

namespace RowsOfAFile

open Out

/-! ## A row is one object -/

section
variable {K : Beside} {p : Reader}

theorem limbs_one : ∀ {a b : List Nat}, (∀ x ∈ a, x < 2 ^ 64) → (∀ x ∈ b, x < 2 ^ 64) → (a.map (bytes 8)).flatten = (b.map (bytes 8)).flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := congrArg List.length h; simp at this; omega
  | x :: a, [], _, _, h => by have := congrArg List.length h; simp at this
  | x :: a, y :: b, ha, hb, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_bytes])
    have e := congrArg le h1
    rw [le_bytes_of_lt (by have := ha x (by simp); simpa using this), le_bytes_of_lt (by have := hb y (by simp); simpa using this)] at e
    rw [e, limbs_one (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h2]

/-- **What a value refers to is one object,** whoever makes it. -/
theorem RefIs.one {r : Ref} {o o' : Obj} (i : RefIs K p r o) (j : RefIs K p r o') : o = o' := by
  induction i generalizing o' with
  | scalar => cases j; rfl
  | name n => cases j with | name n' => exact (n.one n').1
  | level n => cases j with | level n' => exact (n.one n').1
  | expr n => cases j with | expr n' => exact (n.one n').1
  | str t => cases j with | str t' => rw [t] at t'; cases t'; rfl
  | ctor row count _ ih => cases j with
    | ctor row' count' each' =>
      rw [row] at row'; cases row'
      rw [list_one (R := RefIs K p) count count' each' fun k x t h1 h2 t' h3 => ih k x t h1 h2 h3]
    | array row' => rw [row] at row'; cases row'
    | sarray row' => rw [row] at row'; cases row'
    | thunk row' => rw [row] at row'; cases row'
    | task row' => rw [row] at row'; cases row'
  | array row count _ ih => cases j with
    | array row' count' each' =>
      rw [row] at row'; cases row'
      rw [list_one (R := RefIs K p) count count' each' fun k x t h1 h2 t' h3 => ih k x t h1 h2 h3]
    | ctor row' => rw [row] at row'; cases row'
    | sarray row' => rw [row] at row'; cases row'
    | thunk row' => rw [row] at row'; cases row'
    | task row' => rw [row] at row'; cases row'
  | sarray row => cases j with
    | sarray row' => rw [row] at row'; cases row'; rfl
    | ctor row' => rw [row] at row'; cases row'
    | array row' => rw [row] at row'; cases row'
    | thunk row' => rw [row] at row'; cases row'
    | task row' => rw [row] at row'; cases row'
  | thunk row _ ih => cases j with
    | thunk row' its' => rw [row] at row'; cases row'; rw [ih its']
    | ctor row' => rw [row] at row'; cases row'
    | array row' => rw [row] at row'; cases row'
    | sarray row' => rw [row] at row'; cases row'
    | task row' => rw [row] at row'; cases row'
  | task row _ ih => cases j with
    | task row' its' => rw [row] at row'; cases row'; rw [ih its']
    | ctor row' => rw [row] at row'; cases row'
    | array row' => rw [row] at row'; cases row'
    | sarray row' => rw [row] at row'; cases row'
    | thunk row' => rw [row] at row'; cases row'
  | @num _ neg limbs _ row small => cases j with
    | @num _ neg' limbs' _ row' small' =>
      rw [row] at row'
      simp only [Option.some.injEq, RawRow.value.injEq, true_and] at row'
      obtain ⟨h1, h2, -⟩ := row'
      rw [limbs_one small small' h2]
      cases neg <;> cases neg' <;> simp_all

theorem NameTo.one {r : Nat} {o o' : Obj} (i : NameTo K p r o) (j : NameTo K p r o') : o = o' := let ⟨_, a⟩ := i; let ⟨_, b⟩ := j; (a.one b).1
theorem ExprTo.one {r : Nat} {o o' : Obj} (i : ExprTo K p r o) (j : ExprTo K p r o') : o = o' := let ⟨_, a⟩ := i; let ⟨_, b⟩ := j; (a.one b).1

/-- **So is a constant's row.** -/
theorem ConstIs.one {c : Const} {o o' : Obj} (i : ConstIs K p c o) (j : ConstIs K p c o') : o = o' := by
  obtain ⟨says, each⟩ := i
  obtain ⟨says', each'⟩ := j
  rw [says] at says'; cases says'
  congr 1
  have names {l : List Nat} {a b : List Obj} (x : Each (NameTo K p) l a) (y : Each (NameTo K p) l b) : a = b := x.one y fun _ _ _ => NameTo.one
  have val {v : Val Nat Nat} {a b : Val Obj Obj} (x : Val.Each (NameTo K p) (ExprTo K p) v a) (y : Val.Each (NameTo K p) (ExprTo K p) v b) : a = b := by
    obtain ⟨an, ap, at_⟩ := a; obtain ⟨bn, bp, bt⟩ := b
    cases x.name.one y.name; cases names x.params y.params; cases x.type.one y.type; rfl
  cases each with
  | axiom_ h => cases each' with | axiom_ h' => rw [val h h']
  | defn h he hl => cases each' with | defn h' he' hl' => rw [val h h', he.one he', names hl hl']
  | thm h he hl => cases each' with | thm h' he' hl' => rw [val h h', he.one he', names hl hl']
  | opaque_ h he hl => cases each' with | opaque_ h' he' hl' => rw [val h h', he.one he', names hl hl']
  | quot h => cases each' with | quot h' => rw [val h h']
  | induct h ha hb hl hm hc => cases each' with | induct h' ha' hb' hl' hm' hc' => rw [val h h', ← ha, ← hb, ← hc, ha', hb', hc', names hl hl', names hm hm']
  | ctor h hi ha hb hc => cases each' with | ctor h' hi' ha' hb' hc' => rw [val h h', hi.one hi', ← ha, ← hb, ← hc, ha', hb', hc']
  | rec_ h hl ha hb hc hd hr => cases each' with
    | rec_ h' hl' ha' hb' hc' hd' hr' =>
      rw [val h h', names hl hl', ← ha, ← hb, ← hc, ← hd, ha', hb', hc', hd', hr.one hr' fun x y z a b => by
        obtain ⟨yn, yk, ye⟩ := y; obtain ⟨zn, zk, ze⟩ := z
        cases a.ctor.one b.ctor; cases a.rhs.one b.rhs; cases a.fields; cases b.fields; rfl]

/-! ## An official file's object, made of its rows -/

/-- What an import and whoever writes the official files make of the head `h` of one: its `ModuleData`. (`consts`: the constants, by their numbers.) -/
inductive PartIs (K : Beside) (p : Reader) (consts : Nat → Option Const) (h : Head_) : Obj → Prop where
  | mk {im en : Obj} {ns ks xs : List Obj} {xr : List Nat} (imports : RefIs K p (.value h.imports) im) (entries : RefIs K p (.value h.entries) en) (extra : p 9 h.extra = some (.list xr)) (extras : Each (NameTo K p) xr xs) (count : ks.length = h.last - h.first) (names : ns.length = ks.length)
      (each : ∀ (k : Nat) n c, ns[k]? = some n → ks[k]? = some c → ∃ r, consts (h.first + k) = some r ∧ NameTo K p r.name n ∧ ConstIs K p r c) : PartIs K p consts h (.ctor 0 [im, .array ns, .array ks, .array xs, en] (flagBytes h.isModule))

theorem PartIs.one {consts : Nat → Option Const} {h : Head_} {o o' : Obj} (i : PartIs K p consts h o) (j : PartIs K p consts h o') : o = o' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := i
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := j
  rename_i im en ns ks xs xr im' en' ns' ks' xs' xr'
  cases a1.one b1; cases a2.one b2
  rw [a3] at b3; cases b3
  cases a4.one b4 fun _ _ _ => NameTo.one
  -- its constants and their names
  have both : ∀ k, ns[k]? = ns'[k]? ∧ ks[k]? = ks'[k]? := fun k => by
    rcases Nat.lt_or_ge k ks.length with lt | ge
    · have h1 := List.getElem?_eq_getElem lt
      have h2 := List.getElem?_eq_getElem (l := ns) (i := k) (by omega)
      have h3 := List.getElem?_eq_getElem (l := ks') (i := k) (by omega)
      have h4 := List.getElem?_eq_getElem (l := ns') (i := k) (by omega)
      obtain ⟨r, r1, r2, r3⟩ := a7 k _ _ h2 h1
      obtain ⟨r', q1, q2, q3⟩ := b7 k _ _ h4 h3
      rw [r1] at q1; cases q1
      rw [h1, h2, h3, h4, r2.one q2, r3.one q3]; exact ⟨rfl, rfl⟩
    · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; exact ⟨rfl, rfl⟩
  rw [List.ext_getElem? fun k => (both k).1, List.ext_getElem? fun k => (both k).2]
end

/-! ## The theorem -/

section
variable {K : Beside} {I : Type} {g : Graph I}

/-- A head as the file says it (`Form::parts`): what's of it in its own row, and what the module's row says of its level. -/
def Part.head (p : Part) : Head_ := ⟨p.level, p.isModule, p.imports, p.entries, p.extra, p.first, p.last⟩

/-- What a head in the file says of the official file whose head was gathered: the same. (Of a file of the module's code, which has no constants, only that there are none.) -/
structure Head_.Given_ (h : Head_) (p : Part) : Prop where
  level : p.level = h.level
  isModule : p.isModule = h.isModule
  imports : p.imports = h.imports
  entries : p.entries = h.entries
  extra : p.extra = h.extra
  count : p.last - p.first = h.last - h.first
  first : h.first < h.last → p.first = h.first

/-- `PartInfo` as `add` pushes it: it's of the module 0, the only one in the file. (`Source::part` gives it to the writer; its entries and its constants are in the module's row.) -/
structure Head_.Put (h : Head_) (p : Part) : Prop where
  module : p.module = 0
  level : p.level = h.level
  isModule : p.isModule = h.isModule
  imports : p.imports = h.imports
  extra : p.extra = h.extra

omit g in
theorem PartIs.given {p : Reader} {consts : Nat → Option Const} {h : Head_} {q : Part} (k : h.Given_ q) {o : Obj} (i : PartIs K p consts h o) : PartIs K p consts q.head o := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := i
  have e : flagBytes h.isModule = flagBytes q.head.isModule := by rw [← k.isModule]; rfl
  rw [e]
  refine .mk (by rw [← k.imports] at a1; exact a1) (by rw [← k.entries] at a2; exact a2) (by rw [← k.extra] at a3; exact a3) a4 (by rw [a5, ← k.count]; rfl) a6 fun n x c hx hc => ?_
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have : q.head.first = h.first := k.first (by omega)
  rw [this]; exact a7 n x c hx hc

omit K in
theorem Obj_array {c : Child I} {l : List (Child I)} {os : List Obj} (e : arrayIn g c = ok l) (h : Each (Is g) l os) : Is g c (.array os) := by
  obtain ⟨i, rfl, node⟩ := arrayIn_is e
  exact .array node h.1 h.2

/-- An official file's object is made of what its head names. -/
theorem Head_.Ok.object {q : Reader} {cs : List Const} {f : Official I} {h : Head_} (o : h.Ok g K q cs f) (five : ∀ i tag fields scalars, f.root = .obj i → g.node i = ok (.ctor tag fields scalars) → fields.length = 5) : ∃ t, Is g f.root t ∧ PartIs K q (fun k => cs[k]?) h t := by
  obtain ⟨-, i, scalars, imports, names, constants, extra, entries, more, ns, kn, xs, xr, a1, a2, a3, a4, a5, a6, a7, a8, ⟨io, i1, i2⟩, ⟨eo, e1, e2⟩, a11, a12, a13, -, a15⟩ := o
  have none_ : more = [] := by
    have := five _ _ _ _ a1 a2
    simp only [List.length_cons] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst none_
  -- the extra names' objects
  obtain ⟨xo, x1, x2⟩ := Each.split (R := Is g) (Q := NameTo K q) (a12.mono fun _ _ ⟨o, v, a, b⟩ => ⟨o, a, v, b⟩)
  -- those of the constants and of their names, one after the other
  have pairs : ∀ {ns kn : List (Child I)} {first : Nat}, ns.length = kn.length → (∀ (k : Nat) n c, ns[k]? = some n → kn[k]? = some c → ∃ r, cs[first + k]? = some r ∧ NameOk g q K n r.name ∧ ConstOk g q K c r) →
      ∃ no ko, Each (Is g) ns no ∧ Each (Is g) kn ko ∧ ∀ (k : Nat) n c, no[k]? = some n → ko[k]? = some c → ∃ r, cs[first + k]? = some r ∧ NameTo K q r.name n ∧ ConstIs K q r c := by
    intro ns
    induction ns with
    | nil => intro kn first len _; have : kn = [] := List.length_eq_zero_iff.mp len.symm; subst this; exact ⟨[], [], .nil, .nil, nofun⟩
    | cons n ns ih =>
      intro kn first len all
      cases kn with
      | nil => cases len
      | cons c kn =>
        obtain ⟨r, r1, ⟨no, v, n1, n2⟩, ⟨co, c1, c2⟩⟩ := all 0 n c rfl rfl
        obtain ⟨ns', ks', h1, h2, h3⟩ := ih (kn := kn) (first := first + 1) (by simpa using len) fun k n c hn hc => by
          obtain ⟨r, r1, r2⟩ := all (k + 1) n c (by simpa using hn) (by simpa using hc)
          exact ⟨r, by rw [show first + 1 + k = first + (k + 1) by omega]; exact r1, r2⟩
        refine ⟨no :: ns', co :: ks', Each.cons.mpr ⟨n1, h1⟩, Each.cons.mpr ⟨c1, h2⟩, fun k n c hn hc => ?_⟩
        cases k with
        | zero => cases hn; cases hc; exact ⟨r, r1, ⟨v, n2⟩, c2⟩
        | succ k =>
          obtain ⟨r, r1, r2⟩ := h3 k n c (by simpa using hn) (by simpa using hc)
          exact ⟨r, by rw [show first + (k + 1) = first + 1 + k by omega]; exact r1, r2⟩
  obtain ⟨no, ko, n1, n2, n3⟩ := pairs a8 a15
  refine ⟨_, ?_, .mk i2 e2 a11 x2 (by rw [n2.1, a13]; omega) (by rw [n1.1, n2.1, a8]) n3⟩
  rw [a1, ← a4]
  refine .ctor a2 rfl ?_
  have := Each.cons.mpr ⟨i1, Each.cons.mpr ⟨Obj_array a5 n1, Each.cons.mpr ⟨Obj_array a6 n2, Each.cons.mpr ⟨Obj_array a7 x1, Each.cons.mpr ⟨e1, .nil⟩⟩⟩⟩⟩
  exact this.2

variable [DecidableEq I]

/-- **Whoever opens a module's own file and makes the objects of its official files again has those that the module had.** Of any objects (`typed`: what Rust's types say of them): where `Own` takes them, each file once and in the order of `module::SHOWN` (`name`, `gathered`, `levels`), and `of_rows` writes the file of what it gathered (`has`, `consts`, `module`, `heads`), then of
each official file there's a head in the file, and the object that this head and the rows give is the one that was handed in, with all that hangs from it: each name, term, constant and entry, and each number in it. (`PartIs.one`: they give one alone, whoever makes it. `five`: Lean 4.37's `ModuleData` has two fields more, trees of its names, which are made anew of these. `few`: a
store ends the process before it has more names.) -/
theorem the_same_objects (typed : g.Typed) {rounds : Nat} {parts : List Bytes} (texts : ∀ b ∈ parts, K.isText b = true) {fs : List (Official I)} (five : ∀ f ∈ fs, ∀ i tag fields scalars, f.root = .obj i → g.node i = ok (.ctor tag fields scalars) → fields.length = 5) {n : Nat} {s1 s' : Room K I} {cs : List Const} {hs : List Head_}
    (name : nameParts parts 0 (Room.new K I) = some (ok (n, s1))) (gathered : addAll g rounds fs [] [] s1 = some (ok ((cs, hs), s'))) (few : (s'.table 0).length ≤ 2 ^ 31)
    {hash : Bytes → Bytes} {w : Given} {s : Content} (has : s.Has (s'.table.raw.renumbered (asTheyAre s'.table))) (consts : s.consts = cs) (levels : (fs.map (·.level)).Sublist SHOWN) {others : Nat → Nat} (module : s.modules = [moduleNumbers others hs]) (heads : ∀ h ∈ hs, ∃ (i : Nat) (p : Part), s.parts[i]? = some p ∧ h.Put p) (hashed : ∀ x, (hash x).length = 32) (right : w.Right s) {file : Bytes} (written : ofRows hash w s = ok file) (behind : Bytes) :
    ∃ k, openFile hash w.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (j : Junk),
      let read : Reader := fun t r => match ((k.opened hash (file ++ behind) room).raw j).row t r with | ok x => some x | _ => none
      let const := fun i => match (k.opened hash (file ++ behind) room).own j 10 i with | ok (.const c) => some c | _ => none
      ∀ f ∈ fs, ∃ i p, (k.opened hash (file ++ behind) room).own j 11 i = ok (.part p) ∧ p.level = f.level ∧ ∃ t, Is g f.root t ∧ PartIs K read const p.head t := by
  obtain ⟨good, first, -, all, follow⟩ := module_goes typed texts name gathered
  have fits := own_rows_fit good.store first
  have counts : ∀ t, t < 10 → (s'.table t).length < 2 ^ 32 := fun t ht => by have := good.store.few t; unfold NONE at this; omega
  have closed : s.Closed := (fits.2.1 has few counts).2.2.2.2.2
  obtain ⟨k, k1, k2, k3⟩ := rows_are_read good.store.checked (fun t r x h => good.store.typed t x (List.mem_of_getElem? (Tables.raw_row.mp h))) (asTheyAre_good good.store) has hashed right closed written behind
  refine ⟨k, k1, fun room j => ?_⟩
  intro read const f hf
  have le : s'.reader.Le read := fun t r x h => by
    show (match ((k.opened hash (file ++ behind) room).raw j).row t r with | ok x => some x | _ => none) = _
    rw [k3 room j t r, fits.1 t r x (Tables.raw_row.mpr h)]
  have same : ∀ i, const i = cs[i]? := fun i => by
    show (match (k.opened hash (file ++ behind) room).own j 10 i with | ok (.const c) => some c | _ => none) = _
    rw [k2 room j 10 i (by decide)]
    have : s.row 10 i = cs[i]?.map .const := by show s.consts[i]?.map Row.const = _; rw [consts]
    rw [this]
    cases cs[i]? <;> rfl
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hf
  have lt := (List.getElem?_eq_some_iff.mp hm).1
  rw [← all.1] at lt
  have hh := List.getElem?_eq_getElem lt
  have o := all.2 m f _ hm hh
  obtain ⟨i, p, hp, put⟩ := heads _ (List.getElem_mem lt)
  -- what the module's row says of it
  have given : hs[m].Given_ p := by
    have levels' : (hs.map (·.level)).Sublist SHOWN := by
      have : hs.map (·.level) = fs.map (·.level) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_map, List.getElem?_map]
        rcases Nat.lt_or_ge k fs.length with c | c
        · have h1 := List.getElem?_eq_getElem c
          have h2 := List.getElem?_eq_getElem (l := hs) (i := k) (by rw [all.1]; exact c)
          rw [h1, h2]
          exact congrArg some (all.2 k _ _ h1 h2).level
        · rw [List.getElem?_eq_none c, List.getElem?_eq_none (by rw [all.1]; exact c)]; rfl
      rw [this]; exact levels
    have small : cs.length < 2 ^ 32 := by have := right.fits.count 10; rw [← consts]; exact this
    obtain ⟨a, b, says, count, one⟩ := numbers_say levels' follow small others _ (List.getElem_mem lt)
    obtain ⟨row, h1, h2⟩ := (right.fits.parts p (List.mem_of_getElem? hp)).says
    rw [module, put.module] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    rw [put.level, says] at h2
    simp only [Out.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    exact ⟨put.level, put.isModule, put.imports, h5.symm, put.extra, by rw [← h3, ← h4]; exact count, fun c => by rw [← h3]; exact one c⟩
  obtain ⟨t, h1, h2⟩ := (o.mono le (cs' := cs) fun k r hr => ⟨r, hr, fun c a b => ⟨a.mono le, b.mono le⟩⟩).object (five f hf)
  refine ⟨i, p, ?_, given.level.trans o.level, t, h1, PartIs.given given ?_⟩
  · rw [k2 room j 11 i (by decide)]
    have : s.row 11 i = some (.part p) := by show s.parts[i]?.map Row.part = _; rw [hp]; rfl
    rw [this]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2
    exact .mk a1 a2 a3 a4 a5 a6 fun k n c hn hc => by rw [same]; exact a7 k n c hn hc
end

end RowsOfAFile
