import KernelDecide.Whole
/-!
# A whole program is by the rules, and what its run says is so

| here | in the code | as read |
|---|---|---|
| `lookIs` | `engines/slean-kernel/src/rules/make.rs` `Machine::first_look` | `e6c02a7c` |
-/
open Std
namespace Rules
variable {O : Type}

/-! ## The first looks (`Machine::first_look`) -/

/-- Whether a field's word, or its closed term's number, stands for that term without the metadata around it. -/
def fieldIs (B : Book O) (e : Nat) : Word ⊕ Nat → Bool
  | .inl w => wordFor B (B.t.bare (e + 1) e) w
  | .inr k => B.termOf k = B.t.bare (e + 1) e

theorem Table.bare_within (t : Table) : ∀ n e : Nat, (t.tm e).Within (t.tm (t.bare n e))
  | 0, _ => .it
  | n + 1, e => by
    simp only [Table.bare]
    split
    · rename_i h; rw [view_tm h]; exact .data (t.bare_within n _)
    · exact .it

def fieldsAre (B : Book O) : List (Word ⊕ Nat) → List Nat → Bool
  | [], [] => true
  | x :: xs, e :: es => fieldIs B e x && fieldsAre B xs es
  | _, _ => false

theorem fieldsAre_ok {B : Book O} : ∀ {xs : List (Word ⊕ Nat)} {es : List Nat}, fieldsAre B xs es = true →
    All (fun x a => ∃ b, a.Within b ∧ match x with | .inl w => WordFor B.E B.terms b w | .inr k => (B.terms k).1 = b) xs (es.map B.t.tm)
  | [], [], _ => .nil
  | x :: xs, e :: es, h => by
    simp only [fieldsAre, Bool.and_eq_true] at h
    refine .cons ⟨_, B.t.bare_within (e + 1) e, ?_⟩ (fieldsAre_ok h.2)
    cases x with
    | inl w => exact wordFor_ok h.1
    | inr k => have h1 := of_decide_eq_true h.1; show (B.terms k).1 = _; rw [B.termOf_ok, h1]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Whether the first look says of the closed term `e` what it is. `textOf`: the number of the term that a text is taken for. -/
def lookIs (B : Book O) (textOf : Nat → Option Nat) (e : Nat) : Look Nat → Bool
  | .number n => match B.t.view e with
    | .num m => m = n
    | .const c ls => n = 0 && B.E.zero = some c && ls = B.E.noLevels
    | _ => false
  | .con c fields => match B.t.const? e with
    | some (c', ls, as) => c' = c && !B.isNumbers c ls && match B.E.ctor c with
      | some (_, np, nf) => as.length = np + nf && fieldsAre B fields (as.drop np)
      | none => false
    | none => false
  | .closure f => match B.whose f with
    | some (.inl (c, ls, n)) => B.t.view e = .const c ls && 0 < n
    | some (.inr (e', [], lams)) => e' = e && 0 < lams
    | _ => false
  | .is f => match B.whose f with
    | some (.inl (c, ls, 0)) => B.t.view e = .const c ls
    | some (.inr (e', [], 0)) => e' = e || match B.t.view e with
      | .str s => textOf s = some e' && B.t.isClosed e'
      | _ => false
    | _ => false

theorem lookIs_ok {B : Book O} {textOf : Nat → Option Nat} (ht : ∀ s v, textOf s = some v → B.E.text s = some (B.t.tm v)) {e : Nat} {l : Look Nat} (h : lookIs B textOf e l = true) :
    LookIs B.E B.terms B.fns (B.t.tm e) l := by
  cases l with
  | number n =>
    simp only [lookIs] at h
    split at h
    · rename_i m hv; have := of_decide_eq_true h; subst this; exact .number (.inl (view_tm hv))
    · rename_i c ls hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, rfl⟩ := h
      exact .number (.inr ⟨c, rfl, h1, view_tm hv⟩)
    · cases h
  | con c fields =>
    simp only [lookIs] at h
    split at h
    · rename_i c' ls as hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ns⟩, h⟩ := h
      split at h
      · rename_i t np nf ct
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := fieldsAre_ok h.2
        rw [List.map_drop] at this
        exact .con (Table.const_ok hc) ct (B.numbers_ok ns) (by simpa using h.1) this
      · cases h
    · cases h
  | closure f =>
    simp only [lookIs] at h
    split at h
    · rename_i c ls n hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .const (view_tm h.1) h.2 (B.whose_ok hw)
    · rename_i e' lams hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, n0⟩ := h
      exact .lam n0 (B.whose_ok hw)
    · cases h
  | is f =>
    simp only [lookIs] at h
    split at h
    · rename_i c ls hw
      exact .isConst (view_tm (of_decide_eq_true h)) (B.whose_ok hw)
    · rename_i e' hw
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact .is_ (B.whose_ok hw)
      · split at h
        · rename_i s hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact .text (view_tm hv) (ht _ _ h.1) (B.t.closed B.good h.2) (B.whose_ok hw)
        · cases h
    · cases h

/-! ## All of it -/

/-- Each function's code, one after the other. -/
def functions (B : Book String) (ct : HashMap (Nat × Nat) Nat) : (gs : List Nat) → Err (PLift (∀ g ∈ gs, ∀ pc, B.P.start g = some pc → Body B.E B.P B.terms B.fns g pc))
  | [] => .ok ⟨fun _ h => by simp at h⟩
  | g :: gs => do
    let ⟨r⟩ ← functions B ct gs
    match hs : B.P.start g with
    | none => .ok ⟨fun g' h pc hp => by
        rcases List.mem_cons.1 h with rfl | h
        · rw [hs] at hp; cases hp
        · exact r g' h pc hp⟩
    | some pc => do
      let q ← function_ B g pc fun c ls => ct[(c, ls)]?
      .ok ⟨fun g' h pc' hp => by
        rcases List.mem_cons.1 h with rfl | h
        · rw [hs] at hp; cases hp; exact q.ok
        · exact r g' h pc' hp⟩

/-- The kernel's equality is asked of `Machine::op` alone: what it gives is what the environment's operation gives. -/
theorem ops_right (f : File) (t : Table) (E : World String) (h : E.gives = givesOf) : OpsRight E (f.program t E) := fun o a b r e => by rw [h]; exact e

theorem types_right (f : File) (t : Table) (E : World String) : TypesRight E (f.program t E) := fun c s np nf h => by
  show (match E.ctor c with | some (s, _, _) => s | none => 0) = s
  rw [h]

/-- A field that the program passes over is a proof by what's declared of its constructor. -/
theorem File.proofs_right (f : File) (t : Table) (c k : Nat) (h : (f.program t (f.world t)).proofs c k = true) : FieldIsProof (f.world t) c k := by
  have h : (((f.masks t).1[c]?).bind (·[k]?)).getD false = true := h
  cases hm : (f.masks t).1[c]? with
  | none => rw [hm] at h; cases h
  | some l =>
    rw [hm] at h
    have q := (f.masks t).2 c l hm
    unfold File.maskOf at q
    split at q
    · rename_i i x p n type hi
      cases q
      have hk : (t.takesProofs (fun c ls => f.types[(c, ls)]?) (fun l => (f.zeros[l]?).getD 0 == 2) (type + 1) [] type)[p + k]? = some true := by
        simp only [Option.bind_some, List.getElem?_drop] at h
        cases hv : (t.takesProofs (fun c ls => f.types[(c, ls)]?) (fun l => (f.zeros[l]?).getD 0 == 2) (type + 1) [] type)[p + k]? with
        | none => rw [hv] at h; cases h
        | some b => rw [hv] at h; exact congrArg some h
      refine ⟨t.tm type, i, p, n, by simp only [File.world, hi], by simp only [File.world, hi]; rfl, ?_⟩
      exact takesProofs_ok (E := f.world t) (Γ := []) (fun {c ls v} e => by simp only [File.world, e]; rfl) (fun {l} e => by simp only [File.world]; rw [eq_of_beq e]; rfl) hk
    · cases q

/-- The term of `Bool.false` or `Bool.true`, by its number. -/
def File.boolTerm (f : File) (b : Bool) : Option Nat := ((List.range f.cons.size).find? fun c => ((f.cons[c]?).getD (0, 0)).1 = (if b then f.pre 3 else f.pre 2)).bind fun c =>
  (f.cons[c]?).map (·.2)

theorem File.params_ok (f : File) {t : Table} {E : World String} (g : Nat) : (f.program t E).params g = (f.fnOf f.table g).params := by
  show (match f.funs[g]? with | some (_, _, .inl (_, _, n)) => n | some (_, _, .inr (_, named, lams)) => named.length + lams | none => 0) = (f.fnOf f.table g).params
  unfold File.fnOf
  cases f.funs[g]? with
  | none => rfl
  | some x => obtain ⟨_, _, x⟩ := x; cases x <;> rfl

/-- What was looked at, as the proof wants it. -/
theorem File.made (f : File) (hg : f.table.good = true) (hc : (List.range (f.terms.size + 1 + f.cons.size)).all (fun k => f.table.isClosed (f.closedTerm k)) = true)
    (body : ∀ g ∈ List.range f.funs.size, ∀ pc, (f.bookOf hg hc).P.start g = some pc → Body (f.bookOf hg hc).E (f.bookOf hg hc).P (f.bookOf hg hc).terms (f.bookOf hg hc).fns g pc)
    (vars : (List.range f.funs.size).all (fun g => (f.bookOf hg hc).P.params g ≤ (f.bookOf hg hc).P.vars g) = true)
    (looks : (List.range f.terms.size).all (fun k => match (f.bookOf hg hc).P.look k with
      | some l => lookIs (f.bookOf hg hc) (fun s => f.texts[s]?) ((f.bookOf hg hc).termOf k) l
      | none => true) = true)
    (bools : ([true, false].all fun b => match (f.bookOf hg hc).P.bools b with
      | .hole => true
      | w => match f.boolTerm b with
        | some e => (f.bookOf hg hc).t.view e = .const ((f.bookOf hg hc).E.bool b) (f.bookOf hg hc).E.noLevels && wordFor (f.bookOf hg hc) e w
        | none => false) = true)
    (words : (List.range f.code.size).all (fun pc => match (f.bookOf hg hc).P.code pc with | some (.word _ (.ref _)) => false | _ => true) = true) :
    Made (f.bookOf hg hc).E (f.bookOf hg hc).P (f.bookOf hg hc).terms (f.bookOf hg hc).fns where
  params := f.params_ok
  vars g := by
    by_cases h : g < f.funs.size
    · have q : (f.bookOf hg hc).P.params g ≤ (f.bookOf hg hc).P.vars g := by simpa using List.all_eq_true.1 vars g (List.mem_range.2 h)
      exact (f.params_ok g) ▸ q
    · have e : f.funs[g]? = none := Array.getElem?_eq_none (by omega)
      show (f.fnOf f.table g).params ≤ _
      unfold File.fnOf; rw [e]; exact Nat.zero_le _
  ops := ops_right f _ _ rfl
  types := types_right f _ _
  proofs := f.proofs_right _
  body g pc h := by
    refine body g ?_ pc h
    have h : (match f.funs[g]? with | some (_, at_, _) => at_ | none => none) = some pc := h
    refine List.mem_range.2 (Nat.lt_of_not_le fun l => ?_)
    rw [Array.getElem?_eq_none l] at h; cases h
  look k l h := by
    have h' : ((f.terms.map fun (_, l) => f.lookOf l)[k]?).join = some l := h
    have lt : k < f.terms.size := Nat.lt_of_not_le fun l' => by
      rw [Array.getElem?_eq_none (by simpa using l')] at h'; cases h'
    have q := List.all_eq_true.1 looks k (List.mem_range.2 lt)
    rw [h] at q
    rw [(f.bookOf hg hc).termOf_ok]
    exact lookIs_ok (fun s v e => by show Option.map _ _ = _; rw [e]; rfl) q
  bools b := by
    have q := List.all_eq_true.1 bools b (by cases b <;> simp)
    split at q
    · rename_i e; rw [e]; trivial
    · split at q
      · rename_i e _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at q
        have := wordFor_ok q.2
        rw [view_tm q.1] at this
        exact this
      · cases q
  words pc x w h a e := by
    subst e
    have h' : (f.code.map f.insOf)[pc]? = some (.word x (.ref a)) := h
    have lt : pc < f.code.size := Nat.lt_of_not_le fun l' => by
      rw [Array.getElem?_eq_none (by simpa using l')] at h'; cases h'
    have q := List.all_eq_true.1 words pc (List.mem_range.2 lt)
    rw [h] at q; cases q

/-- What was looked at of a file, and that it's right: `B` is the file's environment and program, the first function is the term's that was asked about, and its code begins at `pc`. -/
structure Checked (f : File) where
  /-- (It's kept as it is: made again for each step of a run it would cost more than the steps.) -/
  B : Book String
  E_ : B.E = f.world f.table
  t_ : B.t = f.table
  made : Made B.E B.P B.terms B.fns
  pc : Nat
  closed : (B.t.tm f.asked).Closed
  is : B.fns 0 = .term (B.t.tm f.asked) [] 0
  start : B.P.start 0 = some pc
  known : B.P.bools true ≠ .hole

/-- The question: the first function, without arguments. -/
def File.question_ (f : File) (B : Book String) (E_ : B.E = f.world f.table) (t_ : B.t = f.table) (made : Made B.E B.P B.terms B.fns) : Err (Checked f) :=
  match hw : B.whose 0 with
  | some (.inr (q, [], 0)) =>
    match hs : B.P.start 0 with
    | none => .error "the question's function has no code"
    | some pc =>
      if hk : B.P.bools true ≠ .hole ∧ B.t.isClosed f.asked = true ∧ q = f.asked then
        .ok { B, E_, t_, made, pc, closed := B.t.closed B.good hk.2.1, is := by rw [← hk.2.2]; exact B.whose_ok hw, start := hs, known := hk.1 }
      else .error "the first function isn't the question, or there's no word for `true`"
  | _ => .error "the first function isn't the question"

/-- Everything of a program that the proof asks for. -/
def File.check (f : File) : Err (Checked f) :=
  if hg : f.table.good = true then
    if hc : (List.range (f.terms.size + 1 + f.cons.size)).all (fun k => f.table.isClosed (f.closedTerm k)) = true then
      let B := f.bookOf hg hc
      match functions B f.constTerms (List.range f.funs.size) with
      | .error e => .error e
      | .ok ⟨body⟩ =>
        if h : (List.range f.funs.size).all (fun g => B.P.params g ≤ B.P.vars g) = true ∧
            (List.range f.terms.size).all (fun k => match B.P.look k with | some l => lookIs B (fun s => f.texts[s]?) (B.termOf k) l | none => true) = true ∧
            ([true, false].all fun b => match B.P.bools b with
              | .hole => true
              | w => match f.boolTerm b with
                | some e => B.t.view e = .const (B.E.bool b) B.E.noLevels && wordFor B e w
                | none => false) = true ∧
            (List.range f.code.size).all (fun pc => match B.P.code pc with | some (.word _ (.ref _)) => false | _ => true) = true then
          f.question_ B rfl rfl (f.made hg hc body h.1 h.2.1 h.2.2.1 h.2.2.2)
        else .error "a look, a word or a number of variables isn't right"
    else .error "a term that's looked up isn't closed"
  else .error "the masks aren't those of the terms"

/-- **What this gives.** Where a program was looked at and found right, and its run from the question's function on comes to the word for `Bool.true` with nobody waiting, the term that was
asked about equals `Bool.true` in every theory of the environment that was written down in which that term is good (`Theory`). -/
theorem Checked.says {f : File} (c : Checked f) {S : State Nat} (run : Steps c.B.P (begins c.B.P 0 c.pc) (S, .gives (c.B.P.bools true))) (nobody : S.waits = [])
    (T : Theory (f.world f.table)) (good : T.ok (f.table.tm f.asked)) : T.eq (f.table.tm f.asked) (.const (f.pre 3) 0) := by
  have h : ∀ T : Theory c.B.E, T.ok (c.B.t.tm f.asked) → T.eq (c.B.t.tm f.asked) (.const (c.B.E.bool true) c.B.E.noLevels) :=
    fun T good => decides c.made T c.closed good c.is c.start run nobody c.known
  rw [c.E_, c.t_] at h
  exact h T good

#print axioms Checked.says

end Rules
