import KernelDecide.CheckK
import KernelDecide.CheckProofs
/-! # The maker, once more: `K`'s rule by values (`Machine::rule_by_values`)

| here | in the code | as read |
|---|---|---|
| `valuesOfK`, `compared` | `engines/slean-kernel/src/rules/kind.rs` `Machine::rule_by_values` | `49b53931` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- The arguments of the two types, from the `k`-th on, held against one another; and where the code goes on behind that. -/
structure Compared (F : Fun_ O) (tI k : Nat) (as bs : List Nat) (c : Now) where
  d : Now
  mono : c.left = true → d.left = true
  ok : F.Stays d → Compares F.B.E F.B.P F.B.terms F.B.fns F.named F.N (F.B.t.tm tI) k as bs (c.place F.B.t) (d.place F.B.t)

/-- An instruction that sets no variable is here. -/
def Fun_.there (F : Fun_ O) (c : Now) (i : Ins Nat O) : Err (PLift (F.Stays c → F.B.P.code c.pc = some i)) :=
  if h : F.quiet = true ∨ c.left = true then .ok ⟨fun s => by rcases h with h | h; rw [s.1] at h; cases h; rw [s.2] at h; cases h⟩
  else if h : F.B.P.code c.pc = some i then .ok ⟨fun _ => h⟩
  else .error s!"at {c.pc} there's something else than what the maker writes, {i.says}"

omit [DecidableEq O] in
theorem Now.Same.place {c d : Now} (t : Table) (s : d.Same c) (e : d.S = c.S) : d.place t = c.place t := by simp only [Now.place, s.1, s.2.1, e]

/-- `proofs`: which arguments of the type are proofs. -/
def compared (M : Makers F) (tI : Nat) (proofs : List Bool) (hp : ∀ {k}, proofs[k]? = some true → TakesAProof F.B.E [] (F.B.t.tm tI) k) :
    (k : Nat) → (as bs : List Nat) → (c : Now) → Err (Compared F tI k as bs c)
  | _, [], [], c => .ok ⟨c, id, fun _ => .nil⟩
  | k, a :: as, b :: bs, c => match hv : c.S.terms[a]?, hw : c.S.terms[b]? with
    | some v, some w => match hr : isOne_ F v w c with
      | (d, some ⟨h⟩) => do
        let r ← compared M tI proofs hp (k + 1) as bs d
        have e := isOne_S hr
        .ok ⟨r.d, fun l => r.mono (e.2.2.2 ▸ l), fun s => .one (p := c.place F.B.t) (up_term hv) (up_term hw) h (by have q := r.ok s; rw [e.2.place F.B.t e.1] at q; exact q)⟩
      | (d, none) => have e := isOne_S hr
        if ht : proofs[k]? = some true then do
          let r ← compared M tI proofs hp (k + 1) as bs d
          .ok ⟨r.d, fun l => r.mono (e.2.2.2 ▸ l), fun s => .proof (hp ht) (by have q := r.ok s; rw [e.2.place F.B.t e.1] at q; exact q)⟩
        else do
          let x ← M.var a d
          let y ← M.var b x.d
          have m : c.left = true → y.d.left = true := fun l => y.mono (x.mono (e.2.2.2 ▸ l))
          if hl : y.d.left = true then .ok ⟨y.d, m, fun s => by rw [s.2] at hl; cases hl⟩ else do
          let ⟨i⟩ ← F.there y.d (.same x.x y.x)
          let r ← compared M tI proofs hp (k + 1) as bs { y.d with pc := y.d.pc + 1 }
          .ok ⟨r.d, fun l => r.mono (m l), fun s => by
            have sy : F.Stays y.d := s.before (c := { y.d with pc := y.d.pc + 1 }) r.mono
            have q : Rules.Mk F.B.E F.B.P F.B.terms F.B.fns F.named F.N (.vars [a, b] [x.x, y.x]) (d.place F.B.t) (y.d.place F.B.t) := .cons (x.ok (sy.before y.mono)) (.cons (y.ok sy) .nil)
            rw [e.2.place F.B.t e.1] at q
            exact .same q (i sy) (r.ok s)⟩
    | _, _ => .error "no such slots"
  | _, _, _, _ => .error "another number of arguments"

/-- What `rule_by_values` finds: the rule's side, behind the comparisons. -/
structure ValuesOfK (F : Fun_ O) (n ls : Nat) (r : Recursor) (as : List Nat) (c : Now) where
  side : Nat
  d : Now
  left : d.left = false
  ctor : Nat
  is_ : F.quiet = false → ByValues F.B.E F.B.P F.B.terms F.B.fns F.named F.N n ls r as ctor (c.place F.B.t) (d.place F.B.t)
  ru : IsRule F.B.E r n ls ctor 0 (F.B.t.tm side)

omit [DecidableEq O] in
theorem Binders.then_ {n : Nat} {a b c : Tm} (h : Binders n a b) (h' : Binders 0 b c) : Binders n a c := by
  induction h with
  | none => exact h'
  | data _ ih => exact .data (ih h')
  | pi _ ih => exact .pi (ih h')

theorem bare_binders (t : Table) : ∀ n e : Nat, Binders 0 (t.tm e) (t.tm (t.bare n e))
  | 0, _ => .none
  | n + 1, e => by
    simp only [Table.bare]
    split
    · rename_i h; rw [view_tm h]; exact .data (bare_binders t n _)
    · exact .none

/-- `as`: the recursor's arguments before its proof. -/
def valuesOfK (M : Makers F) (n ls : Nat) (r : Recursor) (as : List Nat) (c : Now) : Err (Option (ValuesOfK F n ls r as c)) :=
  match h1 : declared F.B n ls as.length with
  | none => .ok none
  | some e => match hv : F.B.t.view (F.B.t.bare (e + 1) e) with
    | .pi t b => match hh : heads F (t + 1) t as.reverse c.S [] with
      | none => .ok none
      | some (T, S1, k1) => match hd1 : ({ c with S := S1 } : Now).takes (as.length + k1) with
        | none => .ok none
        | some c1 => match hf : F.B.E.firstCtor T.c with
          | none => .ok none
          | some d => match hr : ruleOf F.B r n ls d, hu : declared F.B d T.ls (T.args.take r.params).length, hI : F.B.type T.c T.ls with
            | some (_, 0, side), some u, some tI => match hh2 : heads F (u + 1) u (T.args.take r.params).reverse c1.S [] with
              | none => .ok none
              | some (U, S2, k2) => match hd2 : ({ c1 with S := S2 } : Now).takes ((T.args.take r.params).length + k2) with
                | none => .ok none
                | some c2 =>
                  if h : T.c = r.of ∧ r.params ≤ T.args.length ∧ (F.B.E.ctor d).isSome = true ∧ F.B.t.isPlain (t + 1) t = true ∧ F.B.t.isPlain (u + 1) u = true ∧ U.c = T.c ∧ U.ls = T.ls ∧
                      U.args.length = T.args.length then do
                    let q ← compared M tI (F.B.t.takesProofs F.B.type F.B.is0 (tI + 1) [] tI) (fun h => takesProofs_ok (Γ := []) F.B.type_ok F.B.is0_ok h) 0 T.args U.args c2
                    if hl : q.d.left = true then .ok none else
                    .ok (some ⟨side, q.d, by simpa using hl, d, fun hq => by
                      have e1 := takes_S hd1
                      have e2 := takes_S hd2
                      have cs := q.ok ⟨hq, by simpa using hl⟩
                      have p2 : c2.place F.B.t = { c.place F.B.t with S := S2.up F.B.t } := by simp only [Now.place, e2.2.1, e2.2.2.1, e2.1, e1.2.1, e1.2.2.1]
                      rw [p2] at cs
                      have dt : Declared F.B.E n ls as (.pi (F.B.t.tm t) (F.B.t.tm b)) := by
                        obtain ⟨ty, h1, h2, h3⟩ := declared_ok h1
                        have := bare_binders F.B.t (e + 1) e
                        rw [view_tm hv] at this
                        exact ⟨ty, h1, h2, h3.then_ this⟩
                      have h1' := heads_ok hh
                      have h2' := heads_ok hh2
                      rw [h.1] at h1'
                      rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.1, e1.1] at h2'
                      exact ⟨F.B.t.tm t, F.B.t.tm b, F.B.t.tm u, F.B.t.tm tI, T.ls, T.args, U.args, S1.up F.B.t, S2.up F.B.t, dt, h1', isPlain_ok h.2.2.2.1, h.2.1, h.1 ▸ hf, h.2.2.1, declared_ok hu, h2',
                        isPlain_ok h.2.2.2.2.1, h.1 ▸ F.B.type_ok hI, cs⟩, ruleOf_ok hr⟩)
                  else .ok none
            | _, _, _ => .ok none
    | _ => .ok none

end Rules
