import KernelDecide.ByValues
/-!
# The code of a whole function (`Machine::{make_function, run, choose, ends}`)
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat}

/-- What's behind the way of a constructor: its rule, with the recursor's first arguments and the fields, and what comes after the major premise. -/
def wayCtx (ctx : List Frame) (r : Recursor) (its : List Nat) : List Frame := ((argsOf ctx).1.take r.first ++ its).map Frame.arg ++ ctx.drop (r.major + 1)

/-- The slots with new ones for the fields, which are the variables from `x` on. -/
def Slots.withFields (S : Slots) (x n : Nat) : Slots :=
  { S with vals := S.vals ++ (List.range n).map fun i => .var (x + i), terms := S.terms ++ (List.range n).map fun i => .var (x + i) }

/-- The slots of these. -/
def fieldSlots (S : Slots) (n : Nat) : List Nat := (List.range n).map (S.length + ·)

/-- `side` is the right side, at the levels `ls`, of the recursor's first rule for the constructor `d`, which says that it has `n` fields. -/
def IsRule (E : World O) (r : Recursor) (c ls d n : Nat) (side : Tm) : Prop :=
  side.Closed ∧ ∃ j, r.rules.findIdx? (·.1 = d) = some j ∧ r.rules[j]? = some (d, n) ∧ E.side c j ls = some side

/-- From this place on the code gives what's looked at. -/
inductive Code (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (named : List Nat) (N : Nat) : Look_ → List Frame → Place → Prop where
  | step {at_ at' ctx ctx' S' p} (h : MStep E named at_ ctx p.S at' ctx' S') (m : Code E P terms fns named N at' ctx' { p with S := S' }) : Code E P terms fns named N at_ ctx p
  -- the ends
  | leave {at_ ctx p} (at_ins : P.code p.pc = some .leave) : Code E P terms fns named N at_ ctx p
  | ret {at_ ctx x p q} (m : Mk E P terms fns named N (.value at_ ctx x) p q) (at_ins : P.code q.pc = some (.ret x)) : Code E P terms fns named N at_ ctx p
  | goes {at_ ctx f xs p q} (m : Mk E P terms fns named N (.fn at_ ctx f xs) p q) (at_ins : P.code q.pc = some (.goes f xs)) : Code E P terms fns named N at_ ctx p
  | gives {at_ ctx y xs p q} (m : Mk E P terms fns named N (.app at_ ctx y xs) p q) (at_ins : P.code q.pc = some (.gives y xs)) : Code E P terms fns named N at_ ctx p
  /-- By the major premise's constructor: a way for each that has a rule, the first one with its name; its fields go to the variables from here on. -/
  | case {c ls env ctx r major x ways p q} (rec_ : E.recursor c = some r) (nk : r.k = false) (hm : (argsOf ctx).1[r.major]? = some major)
      (m : Mk E P terms fns named N (.var major x) p q) (at_ins : P.code q.pc = some (.case x ways q.n))
      (side : Nat → Tm) (top : Nat → Nat) (is : ∀ d to n, ways.lookup d = some (to, n) → IsRule E r c ls d n (side d) ∧ q.n + n ≤ top d ∧ top d ≤ N)
      (way : ∀ d to n, ways.lookup d = some (to, n) → Code E P terms fns named N (.term (side d) []) (wayCtx ctx r (fieldSlots q.S n))
        { pc := to, n := top d, S := (q.S.withFields q.n n).add (.con x d (fieldSlots q.S n)) }) :
      Code E P terms fns named N (.term (.const c ls) env) ctx p
  /-- The major premise may be one object with a variable `y` of which it's known that it's the constructor `d`: then the first rule with that name goes on, with `y`'s fields; else it's as if
  nobody had asked (`Ins::Twin`). -/
  | twin {c ls env ctx r major x y d its side other top p q} (rec_ : E.recursor c = some r) (nk : r.k = false) (hm : (argsOf ctx).1[r.major]? = some major)
      (m : Mk E P terms fns named N (.var major x) p q) (at_ins : P.code q.pc = some (.twin y x other)) (known : Fact.con y d its ∈ q.S.facts)
      (is : IsRule E r c ls d its.length side)
      (one : Code E P terms fns named N (.term side []) (wayCtx ctx r its) { q with pc := q.pc + 1, S := q.S.add (.con x d its) })
      (l : q.n ≤ top) (two : Code E P terms fns named N (.term (.const c ls) env) ctx { pc := other, n := top, S := q.S }) :
      Code E P terms fns named N (.term (.const c ls) env) ctx p
  /-- A recursor of `K`'s kind: the rule for its type's first constructor. -/
  | k {c ls env ctx r major d side S p} (rec_ : E.recursor c = some r) (k : r.k = true) (hm : (argsOf ctx).1[r.major]? = some major) (is_ : IsK E named r p.S major d S)
      (ru : IsRule E r c ls d 0 side) (rest : Code E P terms fns named N (.term side []) (wayCtx ctx r []) { p with S := S }) : Code E P terms fns named N (.term (.const c ls) env) ctx p
  /-- The same where nobody asks the proof for its type: behind comparisons of values. -/
  | kv {c ls env ctx r major d side p q} (g : E.grounded = true) (rec_ : E.recursor c = some r) (k : r.k = true) (hm : (argsOf ctx).1[r.major]? = some major)
      (is_ : ByValues E P terms fns named N c ls r ((argsOf ctx).1.take r.major) d p q) (ru : IsRule E r c ls d 0 side) (rest : Code E P terms fns named N (.term side []) (wayCtx ctx r []) q) :
      Code E P terms fns named N (.term (.const c ls) env) ctx p
  /-- By a number: zero, or the one before it. -/
  | nat {c ls env ctx r major x to z s side0 side1 p q} (rec_ : E.recursor c = some r) (nk : r.k = false) (hm : (argsOf ctx).1[r.major]? = some major)
      (m : Mk E P terms fns named N (.var major x) p q) (at_ins : P.code q.pc = some (.nat x to q.n)) (l : q.n < N) (n0 n1 : Nat) (l0 : q.n < n0) (l1 : q.n < n1)
      (hz : E.zero = some z) (hs : E.succ = some s) (is0 : IsRule E r c ls z 0 side0) (is1 : IsRule E r c ls s 1 side1)
      (zero_ : Code E P terms fns named N (.term side0 []) (wayCtx ctx r []) { pc := to, n := n0, S := q.S })
      (succ_ : Code E P terms fns named N (.term side1 []) (wayCtx ctx r [q.S.length]) { pc := q.pc + 1, n := n1, S := q.S.push (.var q.n) }) :
      Code E P terms fns named N (.term (.const c ls) env) ctx p

theorem range_map_get {α : Type} (f : Nat → α) {n i : Nat} {a : α} (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  cases hr : (List.range n)[i]? with
  | none => rw [hr] at h; cases h
  | some j =>
    rw [hr] at h; cases h
    have := List.getElem?_eq_some_iff.1 hr
    simp at this
    exact ⟨this.1, by rw [this.2]⟩

theorem get_putAll {α : Type} : ∀ {as l : List α} {k x : Nat}, x < k → (putAll l k as)[x]? = l[x]?
  | [], _, _, _, _ => rfl
  | a :: as, l, k, x, h => by
    simp only [putAll]
    rw [get_putAll (as := as) (Nat.lt_succ_of_lt h), List.getElem?_set_ne (Nat.ne_of_gt h)]

theorem get_putAll_new {α : Type} : ∀ {as l : List α} {k i : Nat}, k + as.length ≤ l.length → i < as.length → (putAll l k as)[k + i]? = as[i]?
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, l, k, 0, h, _ => by
    simp only [putAll, Nat.add_zero]
    rw [get_putAll (Nat.lt_succ_self k), List.getElem?_set_self (by simp at h; omega)]; rfl
  | a :: as, l, k, i + 1, h, hi => by
    simp only [putAll]
    rw [show k + (i + 1) = k + 1 + i by omega, get_putAll_new (as := as) (by simp at h ⊢; omega) (by simpa using hi)]; rfl

/-- New slots for the fields, which have been put into the variables from `x` on. -/
theorem Fine.fields {D : Den} {σ : List CTm} {p : Place} (f : Fine T D named σ N p) (fs : List CTm) (gf : ∀ a ∈ fs, T.ok a.1) (l : p.n + fs.length ≤ N) {top pc : Nat} (ht : p.n + fs.length ≤ top) :
    ∃ D', Alike p.S.length D D' ∧ ((fieldSlots p.S fs.length).map fun s => (D' s).1) = fs.map (·.1) ∧
      Fine T D' named (putAll σ p.n fs) N { pc := pc, n := top, S := p.S.withFields p.n fs.length } := by
  let D' : Den := fun s => if s < p.S.length then D s else (fs[s - p.S.length]?).getD ⟨.sort 0, trivial⟩
  have a : Alike p.S.length D D' := fun s h => by simp [D', h]
  have g : ∀ i t, fs[i]? = some t → D' (p.S.length + i) = t := fun i t h => by
    simp only [D', ite_eq_right (Nat.not_lt.2 (Nat.le_add_right p.S.length i)), Nat.add_sub_cancel_left, h, Option.getD_some]
  have len : (p.S.withFields p.n fs.length).length = p.S.length + fs.length := by simp [Slots.withFields, Slots.length]
  have get : ∀ {s : Nat} {v : Val}, (p.S.withFields p.n fs.length).vals[s]? = some v → (s < p.S.length ∧ p.S.vals[s]? = some v) ∨
      ∃ j, j < fs.length ∧ s = p.S.length + j ∧ v = .var (p.n + j) := by
    intro s v h
    simp only [Slots.withFields, List.getElem?_append] at h
    split at h
    · exact .inl ⟨by assumption, h⟩
    · rename_i hs
      obtain ⟨hj, rfl⟩ := range_map_get _ h
      exact .inr ⟨_, hj, by simp only [Slots.length]; omega, rfl⟩
  have f' := f.other (σ' := putAll σ p.n fs) (pc := pc) (n := top) (by rw [length_putAll]; exact f.len) (fun x hx => get_putAll hx) (by omega)
  have sz := f.ok.size
  have get' : ∀ {s : Nat} {v : Val}, (p.S.withFields p.n fs.length).terms[s]? = some v → (s < p.S.length ∧ p.S.terms[s]? = some v) ∨
      ∃ j, j < fs.length ∧ s = p.S.length + j ∧ v = .var (p.n + j) := by
    intro s v h
    simp only [Slots.withFields, List.getElem?_append] at h
    split at h
    · exact .inl ⟨by omega, h⟩
    · rename_i hs
      obtain ⟨hj, rfl⟩ := range_map_get _ h
      exact .inr ⟨_, hj, by omega, rfl⟩
  refine ⟨D', a, ?_, ⟨by rw [len]; have := f.ok.first; omega, fun s v h i hi => ?_, fun s v h => ?_, fun g m i hi => ?_, fun g m => ?_,
    by rw [len, ← sz]; simp [Slots.withFields], fun s v h i hi => ?_, fun s v h => ?_, fun s hs => ?_⟩, f'.len, fun s x h => ?_, f'.facts, fun s x h => ?_⟩
  · apply List.ext_getElem?
    intro i
    simp only [fieldSlots, List.map_map, List.getElem?_map]
    cases hi : fs[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 hi
      simp [this]
    | some t =>
      have := (List.getElem?_eq_some_iff.1 hi).1
      simp [this, g i t hi]
  · rw [len]
    rcases get h with ⟨_, h⟩ | ⟨j, _, _, rfl⟩
    · have := f.ok.there s v h i hi; omega
    · exact hi.elim
  · rcases get h with ⟨hs, h⟩ | ⟨j, hj, rfl, rfl⟩
    · exact knows_alike a f.ok.first hs (f.ok.there s v h) (f'.ok.knows s v h)
    · refine ⟨fs[j], ?_, ?_⟩
      · rw [get_putAll_new (by rw [f.len]; exact l) hj, List.getElem?_eq_getElem hj]
      · rw [g j _ (List.getElem?_eq_getElem hj)]; exact .refl _
  · rw [len]; have := f.ok.facts_in g m i hi; omega
  · exact isSo_alike a (f.ok.facts_in g m) (f'.ok.facts g m)
  · rw [len]
    rcases get' h with ⟨_, h⟩ | ⟨j, _, _, rfl⟩
    · have := f.ok.there' s v h i hi; omega
    · exact hi.elim
  · rcases get' h with ⟨hs, h⟩ | ⟨j, hj, rfl, rfl⟩
    · exact stands_alike a f.ok.first hs (f.ok.there' s v h) (f'.ok.stands s v h)
    · show (putAll σ p.n fs)[p.n + j]? = some (D' (p.S.length + j))
      rw [get_putAll_new (by rw [f.len]; exact l) hj, List.getElem?_eq_getElem hj, g j _ (List.getElem?_eq_getElem hj)]
  · rw [len] at hs
    by_cases h : s < p.S.length
    · rw [← a s h]; exact f.ok.good s h
    · obtain ⟨j, rfl⟩ : ∃ j, s = p.S.length + j := ⟨s - p.S.length, by omega⟩
      have hj : j < fs.length := by omega
      rw [g j _ (List.getElem?_eq_getElem hj)]; exact gf _ (List.getElem_mem hj)
  · rcases get h with ⟨_, h⟩ | ⟨j, hj, _, e⟩
    · exact f'.vars s x h
    · cases e; show p.n + j < top; omega
  · rcases get' h with ⟨_, h⟩ | ⟨j, hj, _, e⟩
    · exact f'.terms s x h
    · cases e; show p.n + j < top; omega

/-- The code gives what's meant, whatever the function's variables stand for. -/
theorem code_right (ops : OpsRight E P) (types : TypesRight E P) {at_ : Look_} {ctx : List Frame} {p : Place} (h : Code E P terms fns named N at_ ctx p) :
    ∀ {D : Den} {σ : List CTm} {t : CTm}, Fine T D named σ N p → There p.S.length at_ ctx → T.ok (D.all named at_ ctx) → T.Same t.1 (D.all named at_ ctx) → Gives (theKernel T terms fns) P p.pc σ t := by
  induction h with
  | @step at_ at' ctx ctx' S' p h m ih =>
    intro D σ t f th hk e
    obtain ⟨D1, a1, ok1, l1, th1, e1⟩ := step_right h f.ok th hk
    exact ih (f.set_.fine ok1 f.len (step_vars h f.set_)) th1 (e1.good hk) (.trans e e1)
  | leave at_ins => intro D σ t _ _ _ _; exact .leave at_ins
  | @ret at_ ctx x p q m at_ins =>
    intro D σ t f th hk e
    obtain ⟨D', σ', mv, _, u, hu, eq⟩ := mk_right ops types m f th hk
    refine mv.puts.gives (.ret at_ins hu ?_)
    rw [all_alike mv.alike f.ok.first th] at e
    exact .trans e (.symm eq)
  | @goes at_ ctx fn xs p q m at_ins =>
    intro D σ t f th hk e
    obtain ⟨D', σ', mv, len, us, args, eq, gs⟩ := mk_right ops types m f th hk
    refine mv.puts.gives (.goes at_ins len args ?_ gs)
    rw [all_alike mv.alike f.ok.first th] at e
    exact .trans e eq
  | @gives at_ ctx y xs p q m at_ins =>
    intro D σ t f th hk e
    obtain ⟨D', σ', mv, g, us, hg, args, eq⟩ := mk_right ops types m f th hk
    refine mv.puts.gives (.gives at_ins hg args ?_)
    rw [all_alike mv.alike f.ok.first th] at e
    show T.Same _ _
    rw [theKernel_apps]; exact .trans e eq
  | @case c ls env ctx r major x ways p q rec_ nk hm m at_ins side top is _ ih =>
    intro D σ t f th hk e
    have hma : major < p.S.length := args_in th.2 major (List.mem_of_getElem? hm)
    obtain ⟨D', σ', mv, lx, u, hu, eu⟩ := mk_right ops types m f hma trivial
    have th' := th.more mv.slots
    refine mv.puts.gives (.case at_ins hu fun d to n w b fs con lf eq => ?_)
    obtain ⟨⟨cl, j, f1, i1, s1⟩, lt, lN⟩ := is d to n w
    subst lf
    have hma' : major < q.S.length := Nat.lt_of_lt_of_le hma mv.slots
    have gb : T.ok b.1 := (Theory.Same.trans eu.symm eq).good (mv.fine.ok.good _ hma')
    have gf : ∀ a ∈ fs, T.ok a.1 := (theKernel T terms fns).ok_con con gb
    obtain ⟨D2, a2, hfs, f2⟩ := mv.fine.fields (pc := to) fs gf (Nat.le_trans lt lN) lt
    have em : T.Same (D2 major).1 b.1 := by rw [← a2 major hma']; exact .trans (.symm eu) eq
    have fin : ∀ i ∈ fieldSlots q.S fs.length, i < (q.S.withFields q.n fs.length).length := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      have : k < fs.length := by simpa using hk
      simp [Slots.withFields, Slots.length]; omega
    have f3 : Fine T D2 named (putAll σ' q.n fs) N { pc := to, n := top d, S := (q.S.withFields q.n fs.length).add (.con x d (fieldSlots q.S fs.length)) } := by
      refine ⟨f2.ok.fact fin ⟨u, by rw [get_putAll lx]; exact hu, b.1, by rw [hfs]; exact con, eq⟩, f2.len, f2.vars, fun g mg => ?_, f2.terms⟩
      rcases List.mem_cons.1 mg with rfl | mg
      · exact Nat.lt_of_lt_of_le lx (Nat.le_trans (Nat.le_add_right _ _) lt)
      · exact f2.facts g mg
    have lq : q.S.length ≤ ((q.S.withFields q.n fs.length).add (.con x d (fieldSlots q.S fs.length))).length := by simp [Slots.withFields, Slots.add, Slots.length]
    have ai := args_in th'.2
    have way_ : T.Same (D.all named (.term (.const c ls) env) ctx) (D2.all named (.term (side d) []) (wayCtx ctx r (fieldSlots q.S fs.length))) := ?_
    · refine ih d to _ w f3 ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in (fun g m => (th'.more lq).2 g m) _)⟩ (way_.good hk) (.trans e way_)
      rcases List.mem_append.1 m with m | m
      · exact Nat.lt_of_lt_of_le (ai i (List.mem_of_mem_take m)) lq
      · exact fin i m
    · rw [all_alike (mv.alike.trans a2 mv.slots) f.ok.first th] at hk ⊢
      obtain ⟨ls', ps, s', np', nf', ct, lp, hb, cp, ns⟩ := con
      have hm1 : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 hm).1
      have fm : r.first ≤ r.major := Nat.le_add_right ..
      rw [all_args D2 named _ hm1] at hk
      rw [all_args D2 named _ hm1, Den.all, wayCtx, frames_args, look_of_closed D2 named [] cl]
      refine frames_same D2 hk ?_
      have k0 := frames_ok D2 hk
      have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by rw [List.take_add_one, hm]; rfl
      rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
      have cf : ∀ a ∈ fs.map (·.1), a.Closed := fun a m => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 m; exact b.2
      have R := Red.rule (E := E) (R := T.eq) (ls := ls) (ls' := ls') (as := ((argsOf ctx).1.take r.major).map fun s => (D2 s).1) (ps := ps) (fs := fs.map (·.1)) rec_ nk (by simp; omega) ct (fun _ => lp) ns f1 i1 s1 (by simp)
      have q := Theory.Same.app k0 (.refl _) (hb ▸ em)
      refine .trans q (.trans (.step (q.good k0) R (rule_closed (slots_closed D2 _) cp cf) (side_closed cl (slots_closed D2 _) cf)) ?_)
      rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.map_append, hfs]
      exact .refl _
  | @twin c ls env ctx r major x y d its side other top p q rec_ nk hm m at_ins known is _ l _ ih1 ih2 =>
    intro D σ t f th hk e
    have hma : major < p.S.length := args_in th.2 major (List.mem_of_getElem? hm)
    obtain ⟨D', σ', mv, lx, u, hu, eu⟩ := mk_right ops types m f hma trivial
    have th' := th.more mv.slots
    obtain ⟨a, ha, w, con, ew⟩ := mv.fine.ok.facts _ known
    rw [all_alike mv.alike f.ok.first th] at e hk
    refine mv.puts.gives (.twin at_ins ha hu (fun eq => ?_) ?_)
    · have eq : T.Same a.1 u.1 := eq
      obtain ⟨cl, j, f1, i1, s1⟩ := is
      have ai := args_in th'.2
      have f2 : Fine T D' named σ' N { q with pc := q.pc + 1 } := mv.fine.other mv.fine.len (fun _ _ => rfl) (Nat.le_refl _)
      have f3 : Fine T D' named σ' N { q with pc := q.pc + 1, S := q.S.add (.con x d its) } := by
        refine ⟨f2.ok.fact (fun i m => mv.fine.ok.facts_in _ known i m) ⟨u, hu, w, con, .trans (.symm eq) ew⟩, f2.len, f2.vars, fun g mg => ?_, f2.terms⟩
        rcases List.mem_cons.1 mg with rfl | mg
        · exact lx
        · exact f2.facts g mg
      have way_ : T.Same (D'.all named (.term (.const c ls) env) ctx) (D'.all named (.term side []) (wayCtx ctx r its)) := ?_
      · refine ih1 f3 ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in th'.2 _)⟩ (way_.good hk) (.trans e way_)
        rcases List.mem_append.1 m with m | m
        · exact ai i (List.mem_of_mem_take m)
        · exact mv.fine.ok.facts_in _ known i m
      · obtain ⟨ls', ps, s', np', nf', ct, lp, hb, cp, ns⟩ := con
        have hm1 : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 hm).1
        have fm : r.first ≤ r.major := Nat.le_add_right ..
        rw [all_args D' named _ hm1] at hk
        rw [all_args D' named _ hm1, Den.all, wayCtx, frames_args, look_of_closed D' named [] cl]
        refine frames_same D' hk ?_
        have k0 := frames_ok D' hk
        have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by rw [List.take_add_one, hm]; rfl
        rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
        have em : T.Same (D' major).1 w := .trans (.symm eu) (.trans (.symm eq) ew)
        have R := Red.rule (E := E) (R := T.eq) (ls := ls) (ls' := ls') (as := ((argsOf ctx).1.take r.major).map fun s => (D' s).1) (ps := ps) (fs := its.map fun s => (D' s).1) rec_ nk (by simp; omega) ct (fun _ => lp) ns f1 i1 s1 (by simp)
        have q := Theory.Same.app k0 (.refl _) (hb ▸ em)
        refine .trans q (.trans (.step (q.good k0) R (rule_closed (slots_closed D' _) cp (slots_closed D' _)) (side_closed cl (slots_closed D' _) (slots_closed D' _))) ?_)
        rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.map_append]
        exact .refl _
    · exact ih2 (mv.fine.other mv.fine.len (fun _ _ => rfl) l) th' hk e
  | @k c ls env ctx r major d side S p rec_ k hm is_ ru _ ih =>
    intro D σ t f th hk e
    have hma : major < p.S.length := args_in th.2 major (List.mem_of_getElem? hm)
    obtain ⟨D', a, ok', l, red⟩ := is_.right rec_ k f.ok hma
    have f' : Fine T D' named σ N { p with S := S } := f.set_.fine ok' f.len (is_.vars f.set_)
    have th' := th.more l
    have ai := args_in th'.2
    obtain ⟨cl, j, f0, i0, s0⟩ := ru
    have way_ : T.Same (D.all named (.term (.const c ls) env) ctx) (D'.all named (.term side []) (wayCtx ctx r [])) := ?_
    · refine ih f' ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in th'.2 _)⟩ (way_.good hk) (.trans e way_)
      exact ai i (List.mem_of_mem_take (by simpa using m))
    · have hm1 : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 hm).1
      have fm : r.first ≤ r.major := Nat.le_add_right ..
      have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by rw [List.take_add_one, hm]; rfl
      rw [all_alike a f.ok.first th, all_args D' named _ hm1] at hk
      rw [all_alike a f.ok.first th, all_args D' named _ hm1, Den.all, wayCtx, frames_args, look_of_closed D' named [] cl]
      refine frames_same D' hk ?_
      have k0 := frames_ok D' hk
      rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
      have R := red (as := ((argsOf ctx).1.take r.major).map fun s => (D' s).1) (ls := ls) (by simp; omega) f0 i0 s0
      refine .trans (.step k0 R ⟨Tm.apps_closed (f := .const c ls) trivial (slots_closed D' _), (D' major).2⟩ (Tm.apps_closed cl fun a m => slots_closed D' _ a (List.mem_of_mem_take m))) ?_
      rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.append_nil]
      exact .refl _
  | @kv c ls env ctx r major d side p q g rec_ k hm is_ ru _ ih =>
    intro D σ t f th hk e
    have ai := args_in th.2
    have hm1 : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 hm).1
    have fm : r.first ≤ r.major := Nat.le_add_right ..
    have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by rw [List.take_add_one, hm]; rfl
    have hk0 := hk
    rw [all_args D named _ hm1] at hk0
    have k0 := frames_ok D hk0
    rw [tk, List.map_append, Tm.apps_append] at k0
    refine is_.gives ops types g rec_ k (by simp; omega) f (fun s m => ai s (List.mem_of_mem_take m)) (T.fn k0) fun {D' σ'} a l f' red => ?_
    have th' := th.more l
    have ai' := args_in th'.2
    obtain ⟨cl, j, f0, i0, s0⟩ := ru
    have way_ : T.Same (D.all named (.term (.const c ls) env) ctx) (D'.all named (.term side []) (wayCtx ctx r [])) := ?_
    · refine ih f' ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in th'.2 _)⟩ (way_.good hk) (.trans e way_)
      exact ai' i (List.mem_of_mem_take (by simpa using m))
    · rw [all_alike a f.ok.first th, all_args D' named _ hm1] at hk
      rw [all_alike a f.ok.first th, all_args D' named _ hm1, Den.all, wayCtx, frames_args, look_of_closed D' named [] cl]
      refine frames_same D' hk ?_
      have k0 := frames_ok D' hk
      rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
      refine .trans (.step k0 (red f0 i0 s0) ⟨Tm.apps_closed (f := .const c ls) trivial (slots_closed D' _), (D' major).2⟩ (Tm.apps_closed cl fun a m => slots_closed D' _ a (List.mem_of_mem_take m))) ?_
      rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.append_nil]
      exact .refl _
  | @nat c ls env ctx r major x to z s side0 side1 p q rec_ nk hm m at_ins l n0 n1 l0 l1 hz hs is0 is1 _ _ ih0 ih1 =>
    intro D σ t f th hk e
    have hma : major < p.S.length := args_in th.2 major (List.mem_of_getElem? hm)
    obtain ⟨D', σ', mv, lx, u, hu, eu⟩ := mk_right ops types m f hma trivial
    have th' := th.more mv.slots
    have hm1 : r.major + 1 ≤ (argsOf ctx).1.length := (List.getElem?_eq_some_iff.1 hm).1
    have fm : r.first ≤ r.major := Nat.le_add_right ..
    have tk : (argsOf ctx).1.take (r.major + 1) = (argsOf ctx).1.take r.major ++ [major] := by rw [List.take_add_one, hm]; rfl
    have ai := args_in th'.2
    refine mv.puts.gives (.nat at_ins hu (fun z0 => ?_) fun n zn => ?_)
    · obtain ⟨cl, j, f1, i1, s1⟩ := is0
      have way_ : T.Same (D.all named (.term (.const c ls) env) ctx) (D'.all named (.term side0 []) (wayCtx ctx r [])) := ?_
      · refine ih0 (mv.fine.other mv.fine.len (fun _ _ => rfl) (Nat.le_of_lt l0)) ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in th'.2 _)⟩ (way_.good hk) (.trans e way_)
        exact ai i (List.mem_of_mem_take (by simpa using m))
      · rw [all_alike mv.alike f.ok.first th, all_args D' named _ hm1] at hk
        rw [all_alike mv.alike f.ok.first th, all_args D' named _ hm1, Den.all, wayCtx, frames_args, look_of_closed D' named [] cl]
        refine frames_same D' hk ?_
        have k0 := frames_ok D' hk
        rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
        have z0 : T.Same u.1 (.num 0) := z0
        have q := Theory.Same.app k0 (.refl _) (.trans (.symm eu) z0)
        refine .trans q (.trans (.step (q.good k0) (.ruleZero rec_ nk (by simp; omega) hz f1 i1 s1) ⟨Tm.apps_closed (f := .const c ls) trivial (slots_closed D' _), trivial⟩ (Tm.apps_closed cl fun a m => slots_closed D' _ a (List.mem_of_mem_take m))) ?_)
        rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.append_nil]
        exact .refl _
    · obtain ⟨cl, j, f1, i1, s1⟩ := is1
      let w : CTm := ⟨.num n, trivial⟩
      have zn : T.Same u.1 (.num (n + 1)) := zn
      -- (the number before a good one is good: the greater one is this one's successor)
      have gw : T.ok w.1 := T.arg (T.num (c := s) (n := n) hs)
      have k : ∀ y, y < q.n → (σ'.set q.n w)[y]? = σ'[y]? := fun y hy => List.getElem?_set_ne (Nat.ne_of_gt hy)
      have f2 : Fine T D' named (σ'.set q.n w) N { pc := q.pc + 1, n := n1, S := q.S } := mv.fine.other (by rw [List.length_set]; exact mv.fine.len) k (Nat.le_of_lt l1)
      have a2 := alike_new D' q.S.length w
      have got : (σ'.set q.n w)[q.n]? = some w := List.getElem?_set_self (by rw [mv.fine.len]; exact l)
      have f3 : Fine T (D'.new q.S.length w) named (σ'.set q.n w) N { pc := q.pc + 1, n := n1, S := q.S.push (.var q.n) } := by
        refine ⟨f2.ok.push gw (fun i hi => hi.elim) ⟨w, got, by simp [Den.new]; exact .refl _⟩ (by show (σ'.set q.n w)[q.n]? = _; rw [got]; simp [Den.new]), f2.len, fun s y h => ?_, f2.facts, fun s y h => ?_⟩
        · rcases get_push h with ⟨_, h⟩ | ⟨_, h⟩
          · exact f2.vars s y h
          · cases h; exact l1
        · rcases get_push' mv.fine.ok.size h with ⟨_, h⟩ | ⟨_, h⟩
          · exact f2.terms s y h
          · cases h; exact l1
      have lq : q.S.length ≤ (q.S.push (Val.var q.n)).length := by rw [length_push]; exact Nat.le_succ _
      have way_ : T.Same (D.all named (.term (.const c ls) env) ctx) ((D'.new q.S.length w).all named (.term side1 []) (wayCtx ctx r [q.S.length])) := ?_
      · refine ih1 f3 ⟨fun i m => by simp at m, frames_in (fun i m => ?_) (drop_in (fun g m => (th'.more lq).2 g m) _)⟩ (way_.good hk) (.trans e way_)
        rcases List.mem_append.1 m with m | m
        · exact Nat.lt_of_lt_of_le (ai i (List.mem_of_mem_take m)) lq
        · have : i = q.S.length := by simpa using m
          subst this; rw [length_push]; exact Nat.lt_succ_self _
      · rw [all_alike (mv.alike.trans a2 mv.slots) f.ok.first th, all_args _ named _ hm1] at hk
        rw [all_alike (mv.alike.trans a2 mv.slots) f.ok.first th, all_args _ named _ hm1, Den.all, wayCtx, frames_args, look_of_closed _ named [] cl]
        refine frames_same _ hk ?_
        have k0 := frames_ok _ hk
        have em : T.Same (D'.new q.S.length w major).1 (.num (n + 1)) := by rw [← a2 major (Nat.lt_of_lt_of_le hma mv.slots)]; exact .trans (.symm eu) zn
        rw [tk, List.map_append, Tm.apps_append] at k0 ⊢
        have e0 := Theory.Same.app k0 (.refl _) em
        refine .trans e0 (.trans (.step (e0.good k0) (.ruleSucc rec_ nk (by simp; omega) hs f1 i1 s1) ⟨Tm.apps_closed (f := .const c ls) trivial (slots_closed _ _), trivial⟩
          (side_closed cl (slots_closed _ _) fun a m => by have : a = .num n := by simpa using m
                                                           subst this; trivial)) ?_)
        rw [← List.map_take, List.take_take, Nat.min_eq_left fm, List.map_append]
        have : [q.S.length].map (fun s => (D'.new q.S.length w s).1) = [.num n] := by simp [Den.new, w]
        rw [this]
        exact .refl _

end Rules
