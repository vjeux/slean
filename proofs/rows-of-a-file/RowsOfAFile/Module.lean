import RowsOfAFile.ConstantsWritten

/-!
# A module's own file: from its objects to its objects

`Own::add_all` goes through a module's official files, each a `ModuleData`, and gathers the rows of all that's in them. `module_goes`: what the rows say is what was there. `the_same_objects`: whoever opens the file that's written of these rows and makes the objects again has the module's own ones.
-/

namespace RowsOfAFile

open Out

/-! ## What there is of a module -/

/-- `Official`: its level, and the object that's all it has. (What else its head says are bytes and texts that go into its row as they are.) -/
structure Official (I : Type) where
  level : Nat
  root : Child I

/-- What `add` notes of an official file (`PartInfo`): its constants are from the first one on up to the one before `last`. -/
structure Head_ where
  level : Nat
  isModule : Bool
  imports : Nat
  entries : Nat
  extra : Nat
  first : Nat
  last : Nat

/-- `Own`: the rows, the constants, and the official files' heads. -/
structure Own (K : Beside) (I : Type) where
  room : Room K I
  consts : List Const
  heads : List Head_

section
variable {K : Beside} {I : Type} [DecidableEq I] (g : Graph I)

/-- `Own::array`. -/
def arrayIn (c : Child I) : Out (List (Child I)) := match c with
  | .scalar _ => no
  | .obj i => do match ← g.node i with
    | .array l => ok l
    | _ => no
/-- `Own::array_row`. -/
def arrayRow (rounds : Nat) (c : Child I) : W K I Nat := do
  match ← value g rounds c with
  | .value r => pure r
  | _ => W.lift no

/-- The loop over a file's constants: of each its row, and its proof, where it's a theorem, with its place among them; `at_` is how many are before. A name that's listed otherwise than the constant is called is an error. -/
def constsIn (rounds : Nat) : (at_ : Nat) → List (Child I × Child I) → W K I (List Const × List (Nat × Child I))
  | _, [] => pure ([], [])
  | at_, (n, c) :: more => do
    let its ← constant g rounds c
    let listed ← nameNo g rounds n
    let _ ← W.lift (when (its.1.name = listed))
    let one ← (match its.2 with
      | none => pure (its.1, [])
      | some e => if its.1.kind = THM then pure (its.1, [(at_, e)]) else do
        let r ← exprNo g rounds e
        pure ({ its.1 with value := r }, []) : W K I (Const × List (Nat × Child I)))
    let rest ← constsIn rounds (at_ + 1) more
    pure (one.1 :: rest.1, one.2 ++ rest.2)

/-- What a `ModuleData` has of its fields: its imports, the names, the constants, the names of its code besides, its entries. (Lean 4.37 has two more, trees of the names, which are made anew.) -/
def dataIn (c : Child I) : Out (List (Child I) × Bool) := match c with
  | .scalar _ => no
  | .obj i => do match ← g.node i with
    | .ctor tag fields scalars => if tag = 0 ∧ (fields.length = 5 ∨ fields.length = 7) then (orNo (flag scalars) >>= fun is => ok (fields, is)) else no
    | _ => no

/-- **`Own::add`:** a file's rows, all but its theorems' proofs. (`isCode`: it's one of the module's code, which has no constants.) -/
def add (rounds : Nat) (before : Nat) (f : Official I) : W K I ((List Const × List (Nat × Child I)) × Head_) := do
  let data ← W.lift (dataIn g f.root)
  match data.1 with
  | imports :: names :: constants :: extra :: entries :: _ => do
    let imports ← arrayRow g rounds imports
    let extra ← W.lift (arrayIn g extra)
    let extra ← W.all (nameNo g rounds) extra
    let extra ← row 9 (.list extra)
    let names ← W.lift (arrayIn g names)
    let constants ← W.lift (arrayIn g constants)
    let _ ← W.lift (when (names.length = constants.length))
    let _ ← W.lift (when (f.level < 3 ∨ names = []))
    let its ← constsIn g rounds before (names.zip constants)
    let entries ← arrayRow g rounds entries
    pure (its, ⟨f.level, data.2, imports, entries, extra, before, before + its.1.length⟩)
  | _ => W.lift panics

/-- `self.walk.rows.consts[c].value = self.expr(proof)?.0` for each of them. -/
def proofsIn (rounds : Nat) : List (Nat × Child I) → List Const → W K I (List Const)
  | [], cs => pure cs
  | (at_, e) :: more, cs => do
    let r ← exprNo g rounds e
    match cs[at_]? with
    | some c => proofsIn rounds more (cs.set at_ { c with value := r })
    | none => W.lift panics

/-- **`Own::add_all`:** the files one after the other, each one's proofs behind the rest of it. -/
def addAll (rounds : Nat) : List (Official I) → List Const → List Head_ → W K I (List Const × List Head_)
  | [], cs, hs => pure (cs, hs)
  | f :: more, cs, hs => do
    let its ← add g rounds cs.length f
    let cs ← proofsIn g rounds its.1.2 (cs ++ its.1.1)
    addAll rounds more cs (hs ++ [its.2])


/-! ## The constants of a file -/

variable {g}

omit [DecidableEq I] in
theorem arrayIn_is {c : Child I} {l : List (Child I)} (e : arrayIn g c = ok l) : ∃ i, c = .obj i ∧ g.node i = ok (.array l) := by
  unfold arrayIn at e
  split at e
  · cases e
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · cases e; exact ⟨_, rfl, e1⟩
    · cases e
omit [DecidableEq I] in
theorem dataIn_is {c : Child I} {fields : List (Child I)} {is : Bool} (e : dataIn g c = ok (fields, is)) : ∃ i scalars, c = .obj i ∧ g.node i = ok (.ctor 0 fields scalars) ∧ wholeWords scalars = flagBytes is ∧ (fields.length = 5 ∨ fields.length = 7) := by
  unfold dataIn at e
  split at e
  · cases e
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · split at e
      · next h =>
        obtain ⟨y, e2, e⟩ := then_ok.mp e
        cases e
        obtain ⟨rfl, len⟩ := h
        exact ⟨_, _, rfl, e1, flag_is (orNo_ok.mp e2), len⟩
      · cases e
    · cases e

theorem arrayRow_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {r : Nat} (h : s.Good g) (e : arrayRow g rounds c s = some (ok (r, s'))) : s.Goes g s' ∧ RefOk g s'.reader K c (.value r) := by
  unfold arrayRow at e
  step x s1 e1 at e
  obtain ⟨g1, k1⟩ := walk_goes typed h e1
  split at e
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g1, k1⟩
  · cases (W.lift_ok.mp e).1

/-- What's still to come at the place `k`. -/
def waitsAt (ps : List (Nat × Child I)) (k : Nat) : Option (Child I) := (ps.find? fun p => p.1 = k).map Prod.snd

/-- What's so of a constant with its name as it's listed, and of its row: that's its name, and the object of the row is the constant, once what's still to come (`waits`) has its row there. -/
def Fits (g : Graph I) (K : Beside) (q : Reader) (c : Child I × Child I) (r : Const) (waits : Option (Child I)) : Prop :=
  NameOk g q K c.1 r.name ∧ match waits with
    | none => ConstOk g q K c.2 r
    | some e => ∀ x, ExprOk g q K e x → x ≠ NONE → ConstOk g q K c.2 { r with value := x }

omit [DecidableEq I] in
theorem waitsAt_later {ps : List (Nat × Child I)} {n k : Nat} (h : ∀ p ∈ ps, n ≤ p.1) (lt : k < n) : waitsAt ps k = none := by
  unfold waitsAt
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp
  have := h p hp
  simp only [decide_eq_true_eq]; omega

theorem constsIn_goes (typed : g.Typed) {rounds : Nat} {l : List (Child I × Child I)} : ∀ {at_ : Nat} {s s' : Room K I} {cs : List Const} {ps : List (Nat × Child I)}, s.Good g → constsIn g rounds at_ l s = some (ok ((cs, ps), s')) →
    s.Goes g s' ∧ cs.length = l.length ∧ (∀ p ∈ ps, at_ ≤ p.1 ∧ p.1 < at_ + l.length) ∧ ps.Pairwise (fun a b => a.1 ≠ b.1) ∧ ∀ (k : Nat) c r, l[k]? = some c → cs[k]? = some r → ∀ q : Reader, s'.reader.Le q → Fits g K q c r (waitsAt ps (at_ + k)) := by
  induction l with
  | nil =>
    intro at_ s s' cs ps h e
    obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
    cases h1
    exact ⟨.refl h, rfl, nofun, .nil, nofun⟩
  | cons x l ih =>
    obtain ⟨n, c⟩ := x
    intro at_ s s' cs ps h e
    unfold constsIn at e
    step its s1 e1 at e
    obtain ⟨r, value⟩ := its
    obtain ⟨g1, k1⟩ := constant_goes typed h e1
    step listed s2 e2 at e
    obtain ⟨g2, k2⟩ := nameNo_goes typed g1.good e2
    step u s3 l3 at e
    obtain ⟨e3, rfl⟩ := W.lift_ok.mp l3
    have same : r.name = listed := of_decide_eq_true (when_ok.mp e3)
    subst same
    step one s4 e4 at e
    step rest s5 e5 at e
    obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
    cases h1
    -- the first one
    have first : s3.Goes g s4 ∧ (one.2 = [] ∨ ∃ e, one.2 = [(at_, e)]) ∧ ∀ q : Reader, s4.reader.Le q → Fits g K q (n, c) one.1 (waitsAt one.2 at_) := by
      dsimp only at e4
      split at e4
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4
        exact ⟨.refl g2.good, .inl rfl, fun q le => ⟨k2.mono le, (k1 q (g2.reader.trans le)).1 rfl⟩⟩
      · next v =>
        split at e4
        · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4
          refine ⟨.refl g2.good, .inr ⟨v, rfl⟩, fun q le => ⟨k2.mono le, ?_⟩⟩
          have : waitsAt [(at_, v)] at_ = some v := by simp [waitsAt]
          rw [this]
          exact fun x hx no => (k1 q (g2.reader.trans le)).2 v x rfl hx no
        · step r' s6 e6 at e4
          obtain ⟨g3, k3⟩ := exprNo_goes typed g2.good e6
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4
          refine ⟨g3, .inl rfl, fun q le => ⟨(k2.mono g3.reader).mono le, ?_⟩⟩
          have : r' < (s4.table 4).length := let ⟨_, _, _, i⟩ := k3; i.has
          exact (k1 q ((g2.trans g3).reader.trans le)).2 v r' rfl (k3.mono le) (g3.good.not_none this)
    obtain ⟨g3, only, k3⟩ := first
    obtain ⟨g4, len, places, apart, k4⟩ := ih g3.good e5
    have later : ∀ p ∈ rest.2, at_ + 1 ≤ p.1 := fun p hp => (places p hp).1
    refine ⟨((g1.trans g2).trans g3).trans g4, by simp [len], fun p hp => ?_, ?_, fun k c' r' hc hr q le => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · rcases only with o | ⟨v, o⟩ <;> rw [o] at hp
        · cases hp
        · cases List.mem_singleton.mp hp; simp
      · have := places p hp; simp only [List.length_cons]; omega
    · refine List.pairwise_append.mpr ⟨?_, apart, fun a ha b hb => ?_⟩
      · rcases only with o | ⟨v, o⟩ <;> rw [o] <;> simp
      · rcases only with o | ⟨v, o⟩ <;> rw [o] at ha
        · cases ha
        · cases List.mem_singleton.mp ha
          have := later b hb
          simp only; omega
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hr
        subst hc; subst hr
        have : waitsAt (one.2 ++ rest.2) (at_ + 0) = waitsAt one.2 at_ := by
          have none_ := waitsAt_later later (k := at_) (by omega)
          unfold waitsAt at none_ ⊢
          rw [Nat.add_zero, List.find?_append]
          rw [Option.map_eq_none_iff] at none_
          rw [none_, Option.or_none]
        rw [this]
        exact k3 q (g4.reader.trans le)
      | succ k =>
        simp only [List.getElem?_cons_succ] at hc hr
        have : waitsAt (one.2 ++ rest.2) (at_ + (k + 1)) = waitsAt rest.2 (at_ + 1 + k) := by
          rw [show at_ + (k + 1) = at_ + 1 + k by omega]
          rcases only with o | ⟨v, o⟩
          · rw [o, List.nil_append]
          · rw [o]
            unfold waitsAt
            rw [List.singleton_append, List.find?_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
        rw [this]
        exact k4 k c' r' hc hr q le


/-! ## Its theorems' proofs -/

omit [DecidableEq I] in
theorem Fits.mono {p q : Reader} (le : p.Le q) {c : Child I × Child I} {r : Const} {w : Option (Child I)} (h : ∀ q, p.Le q → Fits g K q c r w) : Fits g K q c r w := h q le

theorem proofsIn_goes (typed : g.Typed) {rounds : Nat} {ps : List (Nat × Child I)} : ∀ {s s' : Room K I} {cs cs' : List Const}, s.Good g → proofsIn g rounds ps cs s = some (ok (cs', s')) → ps.Pairwise (fun a b => a.1 ≠ b.1) →
    s.Goes g s' ∧ cs'.length = cs.length ∧ ∀ (k : Nat) (c : Child I × Child I) r, cs[k]? = some r → (∀ q : Reader, s.reader.Le q → Fits g K q c r (waitsAt ps k)) → ∃ r', cs'[k]? = some r' ∧ ∀ q : Reader, s'.reader.Le q → Fits g K q c r' none := by
  induction ps with
  | nil =>
    intro s s' cs cs' h e _
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨.refl h, rfl, fun k c r hr f => ⟨r, hr, f⟩⟩
  | cons p ps ih =>
    obtain ⟨at_, v⟩ := p
    intro s s' cs cs' h e apart
    obtain ⟨others, apart⟩ := List.pairwise_cons.mp apart
    unfold proofsIn at e
    step r' s1 e1 at e
    obtain ⟨g1, k1⟩ := exprNo_goes typed h e1
    have some_ : r' ≠ NONE := let ⟨_, _, _, i⟩ := k1; g1.good.not_none i.has
    cases hc0 : cs[at_]? with
    | none => simp only [hc0] at e; cases (W.lift_ok.mp e).1
    | some c0 =>
      simp only [hc0] at e
      obtain ⟨g2, len, k2⟩ := ih g1.good e apart
      refine ⟨g1.trans g2, by rw [len, List.length_set], fun k c r hr f => ?_⟩
      have lt := (List.getElem?_eq_some_iff.mp hr).1
      by_cases same : at_ = k
      · subst same
        rw [hc0] at hr; cases hr
        have none_ : waitsAt ps at_ = none := by
          unfold waitsAt
          rw [Option.map_eq_none_iff, List.find?_eq_none]
          exact fun p hp => by simpa using fun e => others p hp e.symm
        have its : waitsAt ((at_, v) :: ps) at_ = some v := by simp [waitsAt]
        refine k2 at_ c { c0 with value := r' } (by rw [List.getElem?_set_self lt]) fun q le => ?_
        obtain ⟨n, x⟩ := f q (g1.reader.trans le)
        rw [its] at x
        rw [none_]
        exact ⟨n, x r' (k1.mono le) some_⟩
      · have its : waitsAt ((at_, v) :: ps) k = waitsAt ps k := by
          unfold waitsAt; rw [List.find?_cons_of_neg (by simpa using same)]
        refine k2 k c r (by rw [List.getElem?_set_ne same]; exact hr) fun q le => ?_
        rw [← its]
        exact f q (g1.reader.trans le)

/-! ## An official file -/

/-- What's so of an official file and of what's noted of it, the constants being `cs`: its imports, its entries, its extra names and its constants are the objects of the rows that its head names, and each constant is listed by the name that it has. (`from_`, `to_`: which of the constants are its.) -/
structure Head_.Ok (g : Graph I) (K : Beside) (q : Reader) (cs : List Const) (f : Official I) (h : Head_) : Prop where
  level : h.level = f.level
  /-- The objects that its `ModuleData` is made of, and those of its constants and of their names one after the other. -/
  its : ∃ (i : I) (scalars : Bytes) (imports names constants extra entries : Child I) (more : List (Child I)) (ns kn xs : List (Child I)) (xr : List Nat),
    f.root = .obj i ∧ g.node i = ok (.ctor 0 (imports :: names :: constants :: extra :: entries :: more) scalars) ∧ (more = [] ∨ more.length = 2) ∧ wholeWords scalars = flagBytes h.isModule ∧ arrayIn g names = ok ns ∧ arrayIn g constants = ok kn ∧ arrayIn g extra = ok xs ∧ ns.length = kn.length ∧
      RefOk g q K imports (.value h.imports) ∧ RefOk g q K entries (.value h.entries) ∧ q 9 h.extra = some (.list xr) ∧ Each (NameOk g q K) xs xr ∧ h.last = h.first + kn.length ∧ (3 ≤ h.level → kn = []) ∧
        ∀ (k : Nat) n c, ns[k]? = some n → kn[k]? = some c → ∃ r, cs[h.first + k]? = some r ∧ NameOk g q K n r.name ∧ ConstOk g q K c r

omit [DecidableEq I] in
theorem ConstOk.mono {p q : Reader} (le : p.Le q) {c : Child I} {r : Const} (h : ConstOk g p K c r) : ConstOk g q K c r := by
  obtain ⟨o, a, ⟨says, each⟩⟩ := h
  exact ⟨_, a, .mk (constInfo_mono le says) (ConstIs.mono_info le each)⟩

/-- **`Own::add`, with its proofs.** -/
theorem add_goes (typed : g.Typed) {rounds : Nat} {f : Official I} {s s1 s' : Room K I} {cs cs' : List Const} {its : (List Const × List (Nat × Child I)) × Head_} (h : s.Good g) (e : add g rounds cs.length f s = some (ok (its, s1))) (e' : proofsIn g rounds its.1.2 (cs ++ its.1.1) s1 = some (ok (cs', s'))) :
    s.Goes g s' ∧ cs.length ≤ cs'.length ∧ (∀ (k : Nat) r, cs[k]? = some r → ∃ r', cs'[k]? = some r' ∧ ∀ c, (∀ q : Reader, s.reader.Le q → Fits g K q c r none) → ∀ q : Reader, s'.reader.Le q → Fits g K q c r' none) ∧ its.2.last = cs'.length ∧ its.2.first = cs.length ∧ its.2.Ok g K s'.reader cs' f := by
  unfold add at e
  step data t1 l1 at e
  obtain ⟨m1, rfl⟩ := W.lift_ok.mp l1
  clear l1
  obtain ⟨fields, is⟩ := data
  obtain ⟨i, scalars, root, node, flags, len⟩ := dataIn_is m1
  clear m1
  match fields, len, node, e with
  | imports :: names :: constants :: extra :: entries :: more, len, node, e =>
    dsimp only at e
    step im t2 e2 at e
    obtain ⟨g1, k1⟩ := arrayRow_goes typed h e2
    step xs t3 l3 at e
    obtain ⟨m3, rfl⟩ := W.lift_ok.mp l3
    step xr t4 e4 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e4
    step x t5 e5 at e
    obtain ⟨g3, k3⟩ := row_goes (t := 9) g2.good (by decide) (fresh_row (t := 9) (x := .list xr) rfl trivial (by decide) (fun q hq => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
      exact k2.all' (P := fun n => n < (t4.table 0).length) (fun _ _ x => let ⟨_, _, _, i⟩ := x; i.has) n hn)) e5
    step ns t6 l6 at e
    obtain ⟨m6, rfl⟩ := W.lift_ok.mp l6
    step kn t7 l7 at e
    obtain ⟨m7, rfl⟩ := W.lift_ok.mp l7
    step u t8 l8 at e
    obtain ⟨m8, rfl⟩ := W.lift_ok.mp l8
    have same : ns.length = kn.length := of_decide_eq_true (when_ok.mp m8)
    step u' t9 l9 at e
    obtain ⟨m9, rfl⟩ := W.lift_ok.mp l9
    have code : f.level < 3 ∨ ns = [] := of_decide_eq_true (when_ok.mp m9)
    step one t10 e10 at e
    obtain ⟨g4, k4, k5, k6, k7⟩ := constsIn_goes typed g3.good e10
    step en t11 e11 at e
    obtain ⟨g5, k8⟩ := arrayRow_goes typed g4.good e11
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    dsimp only at e'
    obtain ⟨g6, len6, k9⟩ := proofsIn_goes typed g5.good e' k6
    have zip : (ns.zip kn).length = kn.length := by rw [List.length_zip, same, Nat.min_self]
    have top : cs'.length = cs.length + kn.length := by rw [len6, List.length_append, k4, zip]
    have all := (((g1.trans g2).trans g3).trans g4).trans g5
    refine ⟨all.trans g6, by omega, fun k r hr => ?_, by show cs.length + one.1.length = _; rw [k4, zip, top], rfl, rfl, i, scalars, imports, names, constants, extra, entries, more, ns, kn, xs, xr, root, node, ?_, flags, m6, m7, m3, same,
      k1.mono (((((g2.trans g3).trans g4).trans g5).trans g6).reader), k8.mono g6.reader, (((g4.trans g5).trans g6).reader _ _ _ k3), k2.mono fun _ _ x => x.mono ((((g3.trans g4).trans g5).trans g6).reader), by show cs.length + one.1.length = _; rw [k4, zip], fun lt => ?_, fun k n c hn hc => ?_⟩
    · -- those before stay what they were: no proof of this file is one of theirs
      have lt := (List.getElem?_eq_some_iff.mp hr).1
      have none_ : waitsAt one.2 k = none := waitsAt_later (fun p hp => (k5 p hp).1) lt
      have hr' : (cs ++ one.1)[k]? = some r := by rw [List.getElem?_append_left lt]; exact hr
      have lt' : k < cs'.length := by omega
      refine ⟨cs'[k], List.getElem?_eq_getElem lt', fun c f q le => ?_⟩
      obtain ⟨r', h1, h2⟩ := k9 k c r hr' fun q le => by rw [none_]; exact f q (all.reader.trans le)
      rw [List.getElem?_eq_getElem lt'] at h1
      cases h1
      exact h2 q le
    · simp only [List.length_cons] at len
      rcases len with len | len
      · exact .inl (List.length_eq_zero_iff.mp (by omega))
      · exact .inr (by omega)
    · rcases code with c | c
      · have : 3 ≤ f.level := lt; omega
      · subst c; exact List.length_eq_zero_iff.mp same.symm
    · have hz : (ns.zip kn)[k]? = some (n, c) := List.getElem?_zip_eq_some.mpr ⟨hn, hc⟩
      have lt := (List.getElem?_eq_some_iff.mp hz).1
      rw [← k4] at lt
      have hr := List.getElem?_eq_getElem lt
      obtain ⟨r', h1, h2⟩ := k9 (cs.length + k) (n, c) one.1[k] (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hr) fun q le => k7 k _ _ hz hr q (g5.reader.trans le)
      exact ⟨r', h1, h2 _ (.refl _)⟩
  | [], len, _, _ => simp at len
  | [_], len, _, _ => simp at len
  | [_, _], len, _, _ => simp at len
  | [_, _, _], len, _, _ => simp at len
  | [_, _, _, _], len, _, _ => simp at len


/-! ## All of a module's official files -/

omit [DecidableEq I] in
/-- What's so of a file and its head stays so, when the constants stay what they were. -/
theorem Head_.Ok.mono {p q : Reader} (le : p.Le q) {cs cs' : List Const} {f : Official I} {h : Head_} (stay : ∀ (k : Nat) r, cs[k]? = some r → ∃ r', cs'[k]? = some r' ∧ ∀ c : Child I × Child I, NameOk g p K c.1 r.name → ConstOk g p K c.2 r → NameOk g q K c.1 r'.name ∧ ConstOk g q K c.2 r')
    (o : h.Ok g K p cs f) : h.Ok g K q cs' f := by
  obtain ⟨level, i, scalars, imports, names, constants, extra, entries, more, ns, kn, xs, xr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := o
  refine ⟨level, i, scalars, imports, names, constants, extra, entries, more, ns, kn, xs, xr, a1, a2, a3, a4, a5, a6, a7, a8, a9.mono le, a10.mono le, le _ _ _ a11, a12.mono fun _ _ x => x.mono le, a13, a14, fun k n c hn hc => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := a15 k n c hn hc
  obtain ⟨r', h4, h5⟩ := stay _ r h1
  exact ⟨r', h4, h5 (n, c) h2 h3⟩

/-- The heads' constants follow each other, from `a` on up to `b`; a file of the module's code has none. -/
def HeadsFollow : Nat → List Head_ → Nat → Prop
  | a, [], b => a = b
  | a, h :: hs, b => h.first = a ∧ h.first ≤ h.last ∧ (3 ≤ h.level → h.last = h.first) ∧ HeadsFollow h.last hs b

omit [DecidableEq I] in
theorem HeadsFollow.snoc {a b : Nat} {hs : List Head_} {h : Head_} (f : HeadsFollow a hs b) (first : h.first = b) (le : h.first ≤ h.last) (code : 3 ≤ h.level → h.last = h.first) : HeadsFollow a (hs ++ [h]) h.last := by
  induction hs generalizing a with
  | nil => cases f; exact ⟨first, le, code, rfl⟩
  | cons x hs ih => obtain ⟨a1, a2, a3, a4⟩ := f; exact ⟨a1, a2, a3, ih a4⟩

theorem addAll_goes (typed : g.Typed) {rounds : Nat} {fs : List (Official I)} : ∀ {s s' : Room K I} {cs cs' : List Const} {hs hs' : List Head_} {done : List (Official I)}, s.Good g → Each (fun f h => h.Ok g K s.reader cs f) done hs → HeadsFollow 0 hs cs.length → addAll g rounds fs cs hs s = some (ok ((cs', hs'), s')) →
    s.Goes g s' ∧ Each (fun f h => h.Ok g K s'.reader cs' f) (done ++ fs) hs' ∧ HeadsFollow 0 hs' cs'.length := by
  induction fs with
  | nil =>
    intro s s' cs cs' hs hs' done h all follow e
    obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
    cases h1
    exact ⟨.refl h, by rw [List.append_nil]; exact all, follow⟩
  | cons f fs ih =>
    intro s s' cs cs' hs hs' done h all follow e
    unfold addAll at e
    step its s1 e1 at e
    step cs1 s2 e2 at e
    obtain ⟨g1, more, stay, last, first, its_⟩ := add_goes typed h e1 e2
    have all' : Each (fun f h => h.Ok g K s2.reader cs1 f) (done ++ [f]) (hs ++ [its.2]) := by
      refine (all.mono fun f h o => o.mono g1.reader fun k r hr => ?_).snoc its_
      obtain ⟨r', h1, h2⟩ := stay k r hr
      refine ⟨r', h1, fun c n x => ?_⟩
      have := h2 c (fun q le => ⟨n.mono le, x.mono le⟩) _ (.refl _)
      exact ⟨this.1, this.2⟩
    have follow' : HeadsFollow 0 (hs ++ [its.2]) cs1.length := by
      rw [← last]
      refine follow.snoc first (by omega) fun code => ?_
      obtain ⟨-, _, _, _, _, _, _, _, _, _, kn, _, _, -, -, -, -, -, -, -, -, -, -, -, -, a13, a14, -⟩ := its_
      rw [a13, a14 code]; rfl
    obtain ⟨g2, k, k'⟩ := ih g1.good all' follow' e
    exact ⟨g1.trans g2, by rw [List.append_assoc] at k; exact k, k'⟩

/-! ## Where it begins -/

/-- `Walk::new`, over a store with nothing in it but what every store has. -/
def Room.new (K : Beside) (I : Type) : Room K I where
  table := noTables
  data := fun t => if t = 0 then [K.anonymous] else if t = 2 then [K.zero] else []
  names := fun _ => none
  levels := fun _ => none
  lists := fun _ => none
  mdatas := fun _ => none
  syntaxes := fun _ => none
  exprs := fun _ => none
  noExprs := fun _ => false
  others := fun _ => none

omit [DecidableEq I] in
theorem Room.new_good : (Room.new K I).Good g := by
  have r : ∀ t, (Room.new K I).reader t 0 = (noTables t)[0]? := fun _ => rfl
  have one : ∀ {t r : Nat} {x : RawRow}, (noTables t)[r]? = some x → r = 0 ∧ (x = .name .anonymous ∨ x = .str [] ∨ x = .level .zero ∨ x = .levels []) := fun {t r x} e => by
    unfold noTables at e
    have single : ∀ {y : RawRow}, ([y] : List RawRow)[r]? = some x → r = 0 ∧ y = x := fun h => by
      cases r with
      | zero => exact ⟨rfl, by simpa using h⟩
      | succ r => simp at h
    repeat' split at e
    · obtain ⟨h, rfl⟩ := single e; exact ⟨h, .inl rfl⟩
    · obtain ⟨h, rfl⟩ := single e; exact ⟨h, .inr (.inl rfl)⟩
    · obtain ⟨h, rfl⟩ := single e; exact ⟨h, .inr (.inr (.inl rfl))⟩
    · obtain ⟨h, rfl⟩ := single e; exact ⟨h, .inr (.inr (.inr rfl))⟩
    · simp at e
  refine ⟨noTables_good, fun t r x e => ?_, ⟨rfl, rfl, rfl, rfl⟩, fun t ht => by rcases ht with rfl | rfl | rfl <;> rfl, fun t r w ht e => ?_, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  · obtain ⟨-, rfl | rfl | rfl | rfl⟩ := one e
    · exact ⟨trivial, nofun, nofun⟩
    · exact ⟨trivial, fun b h => by cases h; exact K.empty_text, nofun⟩
    · exact ⟨trivial, nofun, nofun⟩
    · exact ⟨trivial, nofun, nofun⟩
  · have at_0 : ∀ {v : Nat}, ([v] : List Nat)[r]? = some w → r = 0 ∧ w = v := fun h => by
      cases r with
      | zero => exact ⟨rfl, by simpa using h.symm⟩
      | succ r => simp at h
    rcases ht with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := at_0 (v := K.anonymous) e
      exact .name (.anonymous rfl)
    · obtain ⟨rfl, rfl⟩ := at_0 (v := K.zero) e
      exact .level (.zero rfl)
    · simp [Room.new] at e

/-- The name of a module's file, a string for each part (`Own::new`): each part's row behind those of the ones before it. -/
def nameParts : List Bytes → Nat → W K I Nat
  | [], n => pure n
  | b :: more, n => do
    let s ← row 1 (.str b)
    let h ← besides 0 n
    let n ← rowWith 0 (.name (.str n s)) (K.mix h (K.text b))
    nameParts more n

omit [DecidableEq I] in
theorem nameParts_goes {parts : List Bytes} (texts : ∀ b ∈ parts, K.isText b = true) : ∀ {s s' : Room K I} {n r h : Nat} {o : Obj}, s.Good g → NameIs K s.reader n o h → nameParts parts n s = some (ok (r, s')) → s.Goes g s' ∧ ∃ o h, NameIs K s'.reader r o h := by
  induction parts with
  | nil => intro s s' n r h o good i e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl good, o, h, i⟩
  | cons b parts ih =>
    intro s s' n r h o good i e
    unfold nameParts at e
    step t s1 e1 at e
    obtain ⟨g1, k1⟩ := text_goes good (texts b (by simp)) e1
    step w s2 e2 at e
    obtain ⟨rfl, rfl⟩ := besides_name g1.good e2 (i.mono g1.reader)
    step m s3 e3 at e
    obtain ⟨g2, k2⟩ := rowWith_goes (x := .name (.str n t)) (t := 0) g1.good (by simp) (fresh_row (t := 0) (x := .name (.str n t)) rfl trivial (by decide) (by
      simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl)
      · exact (i.mono g1.reader).has
      · exact Room.has k1)) (fun q r le e => .name (.str e ((i.mono g1.reader).mono le) (le _ _ _ k1))) e3
    obtain ⟨g3, k3⟩ := ih (fun b hb => texts b (List.mem_cons_of_mem _ hb)) g2.good (.str k2 ((i.mono g1.reader).mono g2.reader) (g2.reader _ _ _ k1)) e
    exact ⟨(g1.trans g2).trans g3, k3⟩

/-- **`Own::new`, `add_all`: the rows of a module.** What its rows and its heads say is what its official files are: each constant's object, its name, its imports, its entries and its extra names are the objects of the rows; and the tables are such as the writer asks for. -/
theorem module_goes (typed : g.Typed) {rounds : Nat} {parts : List Bytes} (texts : ∀ b ∈ parts, K.isText b = true) {fs : List (Official I)} {n : Nat} {s1 s' : Room K I} {cs : List Const} {hs : List Head_} (e : nameParts parts 0 (Room.new K I) = some (ok (n, s1))) (e' : addAll g rounds fs [] [] s1 = some (ok ((cs, hs), s'))) :
    s'.Good g ∧ noTables.Le s'.table ∧ n < (s'.table 0).length ∧ Each (fun f h => h.Ok g K s'.reader cs f) fs hs ∧ HeadsFollow 0 hs cs.length := by
  obtain ⟨g1, o, h, k1⟩ := nameParts_goes (g := g) texts Room.new_good (o := .scalar 0) (.anonymous rfl) e
  obtain ⟨g2, k2⟩ := addAll_goes typed g1.good (done := []) (cs := []) .nil rfl e'
  exact ⟨g2.good, (g1.trans g2).le, g2.longer k1.has, k2⟩


/-! ## Which constants are a file's (`Own::file`) -/

/-- `self.row.consts[l]`, `self.row.entries[l]`, `self.row.ir[l - 3]`: what `add` has put there of the file of the level `l`, or what's there from the beginning. -/
def rangeOf (hs : List Head_) (l : Nat) : Nat × Nat := match hs.find? fun h => h.level = l with
  | some h => (h.first, h.last)
  | none => (0, 0)
def entriesOf (hs : List Head_) (l : Nat) : Nat := match hs.find? fun h => h.level = l with
  | some h => h.entries
  | none => NONE
/-- The loop over them in `file`: the ranges of the levels that the module lacks are empty, and behind those that it has. -/
def withoutGaps : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | last, its :: more => if its.1 = its.2 ∧ its.2 = 0 then (last, last) :: withoutGaps last more else its :: withoutGaps its.2 more

/-- The module's 16 numbers (`Array::Modules` in `Order`'s front): `others` are the ones that nothing here goes by, its name, its flags, its imports, its extra names, its package, its first function and the last one. -/
def moduleNumbers (others : Nat → Nat) (hs : List Head_) : List Nat :=
  let consts := withoutGaps 0 [rangeOf hs 0, rangeOf hs 1, rangeOf hs 2]
  let its := fun l => consts.getD l (0, 0)
  [others 0, others 1, others 2, (its 0).1, (its 0).2 - (its 0).1, (its 1).2 - (its 1).1, (its 2).2 - (its 2).1, others 7, entriesOf hs 0, entriesOf hs 1, entriesOf hs 2, entriesOf hs 3, entriesOf hs 4, others 13, others 14, others 15]

/-- The first one of a list of these levels, or not. -/
theorem first_level {hs : List Head_} {x : Nat} {l : List Nat} (h : (hs.map (·.level)).Sublist (x :: l)) : (hs.map (·.level)).Sublist l ∨ ∃ h t, hs = h :: t ∧ h.level = x ∧ (t.map (·.level)).Sublist l := by
  cases hs with
  | nil => exact .inl (List.nil_sublist _)
  | cons a t =>
    simp only [List.map_cons] at h ⊢
    cases h with
    | cons _ h => exact .inl h
    | cons_cons _ h => exact .inr ⟨a, t, rfl, rfl, h⟩

theorem withoutGaps_is {r0 r1 r2 : Nat × Nat} {l0 l1 l2 : Nat} (h0 : r0 = (0, l0)) (h1 : r1 = (l0, l1) ∨ r1 = (0, 0) ∧ l1 = l0) (h2 : r2 = (l1, l2) ∨ r2 = (0, 0) ∧ l2 = l1) : withoutGaps 0 [r0, r1, r2] = [(0, l0), (l0, l1), (l1, l2)] := by
  subst h0
  have at_ : ∀ {last : Nat} {its : Nat × Nat} {more : List (Nat × Nat)} {x y : Nat}, (its = (x, y) ∨ its = (0, 0) ∧ y = x) → last = x → withoutGaps last (its :: more) = (x, y) :: withoutGaps y more := by
    intro last its more x y h e
    subst e
    rw [withoutGaps]
    rcases h with rfl | ⟨rfl, rfl⟩
    · by_cases c : last = y ∧ y = 0
      · rw [ite_eq_left c, c.1]
      · rw [ite_eq_right c]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
  rw [at_ (.inl rfl) rfl, at_ h1 rfl, at_ h2 rfl]; rfl

/-- What the files' ranges are, by their levels. -/
theorem ranges_are {hs : List Head_} (levels : (hs.map (·.level)).Sublist SHOWN) {n : Nat} (f : HeadsFollow 0 hs n) : ∃ l0 l1 l2, rangeOf hs 0 = (0, l0) ∧ (rangeOf hs 1 = (l0, l1) ∨ rangeOf hs 1 = (0, 0) ∧ l1 = l0) ∧ (rangeOf hs 2 = (l1, l2) ∨ rangeOf hs 2 = (0, 0) ∧ l2 = l1) ∧ l0 ≤ l1 ∧ l1 ≤ l2 ∧ l2 = n ∧
    ∀ h ∈ hs, entriesOf hs h.level = h.entries ∧ ((h.level = 0 ∧ h.first = 0 ∧ h.last = l0) ∨ (h.level = 1 ∧ h.first = l0 ∧ h.last = l1) ∨ (h.level = 2 ∧ h.first = l1 ∧ h.last = l2) ∨ ((h.level = 3 ∨ h.level = 4) ∧ h.last = h.first)) := by
  -- each file is there or not, in this order
  have none_ : ∀ {hs : List Head_}, (hs.map (·.level)).Sublist [] → hs = [] := fun h => by simpa using h
  refine ⟨(rangeOf hs 0).2, max (rangeOf hs 0).2 (rangeOf hs 1).2, max (max (rangeOf hs 0).2 (rangeOf hs 1).2) (rangeOf hs 2).2, ?_⟩
  unfold SHOWN at levels
  rcases first_level levels with l0 | ⟨h0, t0, rfl, e0, l0⟩ <;> rcases first_level l0 with l1 | ⟨h1, t1, rfl, e1, l1⟩ <;> rcases first_level l1 with l2 | ⟨h2, t2, rfl, e2, l2⟩ <;> rcases first_level l2 with l3 | ⟨h3, t3, rfl, e3, l3⟩ <;>
    rcases first_level l3 with l4 | ⟨h4, t4, rfl, e4, l4⟩ <;> (obtain rfl := none_ l4) <;> clear levels l0 l1 l2 l3 l4 none_ <;>
    simp_all [HeadsFollow, rangeOf, entriesOf, Prod.ext_iff] <;> omega

/-- **What the module's row says of each of its files is what was gathered:** its entries, and which constants are its. -/
theorem numbers_say {hs : List Head_} (levels : (hs.map (·.level)).Sublist SHOWN) {n : Nat} (f : HeadsFollow 0 hs n) (small : n < 2 ^ 32) (others : Nat → Nat) :
    ∀ h ∈ hs, ∃ first last, saysOf (moduleNumbers others hs) h.level = ok ((first, last), h.entries) ∧ last - first = h.last - h.first ∧ (h.first < h.last → first = h.first) := by
  obtain ⟨l0, l1, l2, r0, r1, r2, a, b, rfl, each⟩ := ranges_are levels f
  have numbers : moduleNumbers others hs = [others 0, others 1, others 2, 0, l0, l1 - l0, l2 - l1, others 7, entriesOf hs 0, entriesOf hs 1, entriesOf hs 2, entriesOf hs 3, entriesOf hs 4, others 13, others 14, others 15] := by
    unfold moduleNumbers
    rw [withoutGaps_is r0 r1 r2]; simp
  have s0 : l0 < 2 ^ 32 := by omega
  have s1 : l0 + (l1 - l0) < 2 ^ 32 := by omega
  have s2 : l0 + (l1 - l0) + (l2 - l1) < 2 ^ 32 := by omega
  intro h hh
  obtain ⟨en, its⟩ := each h hh
  rw [numbers]
  rcases its with ⟨e, x, y⟩ | ⟨e, x, y⟩ | ⟨e, x, y⟩ | ⟨e | e, x⟩ <;> rw [e] at en ⊢ <;> rw [← en]
  · exact ⟨0, l0, by simp [saysOf, levelsOf, idx, add32, s0, s1, s2], by omega, fun _ => x.symm⟩
  · exact ⟨l0, l0 + (l1 - l0), by simp [saysOf, levelsOf, idx, add32, s0, s1, s2], by omega, fun _ => x.symm⟩
  · exact ⟨l0 + (l1 - l0), l0 + (l1 - l0) + (l2 - l1), by simp [saysOf, levelsOf, idx, add32, s0, s1, s2], by omega, fun _ => by omega⟩
  · exact ⟨l0 + (l1 - l0) + (l2 - l1), l0 + (l1 - l0) + (l2 - l1), by simp [saysOf, levelsOf, idx, add32, s0, s1, s2], by omega, fun _ => by omega⟩
  · exact ⟨l0 + (l1 - l0) + (l2 - l1), l0 + (l1 - l0) + (l2 - l1), by simp [saysOf, levelsOf, idx, add32, s0, s1, s2], by omega, fun _ => by omega⟩

end

end RowsOfAFile
