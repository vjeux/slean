import Own.HandOver
import Own.Steps
import Own.Once

/-! # Runs in which fields change hands

Compiled code does with some of an object's fields what `Own.handed_right` says (spec 015 FR130): where the function reads them, counts them and then releases the object,
with nothing else than counts and reads of fields in between, these counts wait until the release, which asks first whether only the function holds the object. Here is what
such code does (`RunH`), and that it does nothing that the function's own code doesn't (`hands_ok`). -/


namespace Own

section
variable {P : Prog} {H H1 : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e1 : Env} {p q : St} {gv : List V}

theorem two_le_sumTo {n f i j} (hi : i < n) (hj : j < n) (hne : i ≠ j) : f i + f j ≤ sumTo n f := by
  have h1 := sumTo_upd (f := f) (g := fun k => if k = i then 0 else f k) hi fun k hk => by simp [hk]
  have h2 := le_sumTo (f := fun k => if k = i then 0 else f k) hj
  simp only [Ne.symm hne, ite_true, ite_false] at h1 h2; omega

/-- What's held once, whole and there for the function isn't its own field: nobody else could have got to it. -/
theorem Sat.not_its_own (h : Sat P H F top W gv α e p) {r a c} (hal : Alive p r) (hno : (p.get r).opened = false) (hnu : (p.get r).untouched = false)
    (ha : α r = .ptr a) (hc : H a = some c) (h1 : c.count = 1) : V.ptr a ∉ c.fields := fun hm => by
  have hF : F a = c.fields := Classical.byContradiction fun hne => by
    rcases h.full a c hc hne with h2 | ⟨s, h2, h3⟩
    · have := (h.priv a h2.1).2.2.2.2 r hal.lt ha; rw [hnu] at this; cases this
    · have := h.alone (h.opened_lt h2) h3 hc h1 (h.opened_own h2) hal ha (.refl _)
      subst this; rw [hno] at h2; cases h2
  have hself : 0 < cnt a (F a) := by rw [hF]; exact cnt_pos.2 hm
  have htop := h.inv.lt hc
  have hrefs : cnt a (F a) ≤ refs F top a := le_sumTo (f := fun b => cnt a (F b)) htop
  obtain ⟨d, hd, h2⟩ := h.inv.acc a (by omega)
  rw [hc] at hd; cases hd
  -- (it's the only one that has a reference to it)
  have only : ∀ b, V.ptr a ∈ F b → b = a := fun b hb => Classical.byContradiction fun hne => by
    have hbt : b < top := by
      rcases Nat.lt_or_ge b top with h3 | h3
      · exact h3
      · rw [h.inv.dead b (h.inv.bound b h3)] at hb; cases hb
    have h3 := two_le_sumTo (f := fun b => cnt a (F b)) hbt htop hne
    have h4 := cnt_pos.2 hb
    simp only [refs] at h2; omega
  obtain ⟨t, h3, h4⟩ := h.prot hal a ha
  have : t = a := by
    suffices ∀ b, Reach F t b → b = a → t = a from this a h4 rfl
    intro b hr
    induction hr with
    | refl => exact id
    | step _ hm' ih => intro e; subst e; exact ih (only _ hm')
  subst this
  rcases h3 with h3 | ⟨d, h3, h4⟩
  · dsimp only at h3; omega
  · rw [hc] at h3; cases h3; omega

/-- So it is where the function counts it, or releases it. -/
theorem not_its_own_inc (h : Sat P H F top W [] α e p) {x n sigs find} (hq : step sigs find p (.inc x n) = .ok q) {a c}
    (ha : e x = .ptr a) (hc : H a = some c) (h1 : c.count = 1) : V.ptr a ∉ c.fields := by
  simp only [step] at hq
  obtain ⟨w, h2, hq⟩ := bind_ok hq
  have hw := var_ok h h2
  rw [ha] at hw
  cases w with
  | imm k => cases k <;> simp [VRel, isPtr] at hw
  | flag s => simp [VRel] at hw
  | gone => simp only [St.var] at h2; split at h2 <;> simp_all
  | ref s =>
    obtain ⟨hs, hx⟩ := hw
    simp only at hq
    split at hq
    · rename_i hip
      simp only [Bool.or_eq_true] at hip
      rcases hip with hip | hip
      · obtain ⟨m, hm, _⟩ := (h.objs s hs).imm hip; rw [← hx] at hm; cases hm
      · obtain ⟨d, hd, h0⟩ := (h.objs s hs).pers hip a hx.symm
        rw [hc] at hd; cases hd; omega
    split at hq
    · cases hq
    · rename_i hnu
      obtain ⟨p1, h3, hq⟩ := bind_ok hq
      split at hq
      · rename_i hal
        obtain ⟨s0, _, o0⟩ := noFlags_ok h
        obtain ⟨F1, s1, _, m1, ho1⟩ := (close_ok (fuel p)).1 s0 h3
        obtain ⟨s2, m2⟩ := tidy_ok s1
        refine s2.not_its_own (alive_sound hal) (by rw [tidy_get]; exact ho1) ?_ hx.symm hc h1
        rw [m2.untouched, m1.untouched]; simpa [St.get, o0] using hnu
      · cases hq

theorem not_its_own_dec (h : Sat P H F top W [] α e p) {x sigs find} (hq : step sigs find p (.dec x 1) = .ok q) {a c}
    (ha : e x = .ptr a) (hc : H a = some c) (h1 : c.count = 1) : V.ptr a ∉ c.fields := by
  simp only [step] at hq
  obtain ⟨w, h2, hq⟩ := bind_ok hq
  have hw := var_ok h h2
  rw [ha] at hw
  cases w with
  | imm k => cases k <;> simp [VRel, isPtr] at hw
  | flag s => simp [VRel] at hw
  | gone => simp only [St.var] at h2; split at h2 <;> simp_all
  | ref s =>
    obtain ⟨hs, hx⟩ := hw
    obtain ⟨p1, h3, _⟩ := bind_ok hq
    simp only [consumeN] at h3
    obtain ⟨p2, h3, _⟩ := bind_ok h3
    simp only [consume] at h3
    obtain ⟨p3, h4, h3⟩ := bind_ok h3
    obtain ⟨s0, _, o0⟩ := noFlags_ok h
    obtain ⟨F1, s1, _, m1, ho1⟩ := (close_ok _).1 s0 h4
    have hs3 : s < p3.objs.length := by rw [m1.len, o0]; exact hs
    split at h3
    · rename_i hip
      simp only [Bool.or_eq_true] at hip
      rcases hip with hip | hip
      · obtain ⟨m, hm, _⟩ := (s1.objs s hs3).imm hip; rw [← hx] at hm; cases hm
      · obtain ⟨d, hd, h0⟩ := (s1.objs s hs3).pers hip a hx.symm
        rw [hc] at hd; cases hd; omega
    · split at h3
      · cases h3
      · rename_i hn
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hn
        exact s1.not_its_own (.base (by simp [Obj.base]; omega)) ho1 hn.2 hx.symm hc h1

end

/-! ## What the code does -/

/-- An instruction that makes no call. -/
def NoCalls : Nat → String → Heap → List V → Out → Prop := fun _ _ _ _ _ => False

/-- An instruction that touches an object which isn't there, or changes one that something else holds, too. -/
inductive Breaks (P : Prog) : Heap → Env → Instr → Prop where
  | bad {H e x o ex} : Eval P H e ex .bad → Breaks P H e (.vdecl x o ex)
  | dangling {H e x o y ys a} : From H ((Arg.var y :: ys).map (Env.arg e)) a → H a = none → Breaks P H e (.vdecl x o (.ap y ys))
  | set {H e x i y a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) → Breaks P H e (.set x i y)
  | setTag {H e x k a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) → Breaks P H e (.setTag x k)
  | sset {H e x k y a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) → Breaks P H e (.sset x k y)
  | inc {H e x n a} : e x = .ptr a → H a = none → Breaks P H e (.inc x n)
  | dec {H e x n} : Drop H (List.replicate n (e x)) none → Breaks P H e (.dec x n)
  | del {H e x a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) → Breaks P H e (.del x)

/-- An end of a run where the code ends, or where a `case` finds no alternative. -/
inductive Over (g : Fn) : Heap → Env → Term → Out → Prop where
  | ret {H e a} : (isPtr (Env.arg e a) = true → g.sig.ret = true) → Over g H e (.ret a) (.ok H (Env.arg e a))
  | retConfused {H e a} : isPtr (Env.arg e a) = true → g.sig.ret = false → Over g H e (.ret a) .confused
  | unreachable {H e} : Over g H e .unreachable .confused
  | lost {H e j ys} : (∀ b, (blocksB g.body).find? (·.j == j) = some b → b.params.length ≠ ys.length) → Over g H e (.jmp j ys) .confused
  | caseBad {H e x as a} : e x = .ptr a → H a = none → Over g H e (.case x as) .bad
  | caseNone {H e x as t p} : tagOf H (e x) = some (t, p) → pick t.1 as = none → Over g H e (.case x as) .confused
  | caseKind {H e x as t p k q b} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.ctor k q b) → (t, p) ≠ (k, q) → Over g H e (.case x as) .confused

/-- Whether an instruction only counts, or reads a field: these may stand between the counts and the release. (Of a read: what it binds, and which field of what it reads.) -/
def readOf : Instr → Option (Nat × Option (Nat × Nat))
  | .vdecl f _ (.proj i y) => some (f, some (i, y))
  | .vdecl f _ (.scalar _ _) => some (f, none)
  | _ => none

/-- The variables that hold fields of `x`, after a read of `r` into `f`. `rd`: those before, each with its field. -/
def noted (x : Nat) (rd : List (Nat × Nat)) (f : Nat) (r : Option (Nat × Nat)) : List (Nat × Nat) :=
  (match r with | some (i, y) => if y = x then [(f, i)] else [] | none => []) ++ rd.filter (·.1 != f)

/-- What the generator asks of such a stretch `js` before the release of `x` (`jit/hands.rs`, `find`). Each instruction with whether it's a count that waits: it's of a variable that was read
from a field of `x` in this stretch, of one reference or more. A read binds neither `x` nor what waits. `ws`: the variables whose counts wait. -/
def stretch (x : Nat) : List (Nat × Nat) → List Nat → List (Instr × Bool) → Bool
  | _, _, [] => true
  | rd, ws, (.inc f n, true) :: js => (lookup f rd).isSome && decide (0 < n) && stretch x rd (ws ++ [f]) js
  | rd, ws, (.inc _ _, false) :: js => stretch x rd ws js
  | rd, ws, (i, false) :: js => match readOf i with
    | some (f, r) => f != x && !ws.contains f && stretch x (noted x rd f r) ws js
    | none => false
  | _, _, _ => false

inductive ConfH where
  | call (f : String) (H : Heap) (vs : List V)
  | code (fn : Fn) (H : Heap) (e : Env) (is : List Instr) (t : Term)
  /-- In a stretch `js` before the release of `x`: the counts `w` wait. Behind the release comes `is; t`. -/
  | stretch (fn : Fn) (H : Heap) (e : Env) (w : List Taking) (rd : List (Nat × Nat)) (x : Nat) (js : List (Instr × Bool)) (is : List Instr) (t : Term)

/-- **A run of compiled code:** as `Run`, but that at the release of an object some of whose fields' counts wait it's asked first who holds the object. `M`: the functions in which that's done. -/
inductive RunH (P : Prog) (M : Fn → Prop) : Nat → ConfH → Out → Prop where
  | stop {c} : RunH P M 0 c .more
  -- a call
  | fn {f H vs g r N} : P.fns f = some g → g.sig.params.length = vs.length → argsOk (P.sig f).params vs = true →
      RunH P M N (.code g H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm) r → RunH P M (N + 1) (.call f H vs) r
  | other {f H vs r} : P.fns f = none → Run P 0 (.call f H vs) r → RunH P M 0 (.call f H vs) r
  | given {f H vs r} : Run P 0 (.call f H vs) r → r ≠ .more → RunH P M 0 (.call f H vs) r
  -- an instruction, and the rest
  | goes {g H e i H1 e1 is t r n} : Onwards P NoCalls 0 H e i H1 e1 → RunH P M n (.code g H1 e1 is t) r → RunH P M n (.code g H e (i :: is) t) r
  | halts {g H e i is t r} : Halts P NoCalls 0 H e i r → RunH P M 0 (.code g H e (i :: is) t) r
  | breaks {g H e i is t} : Breaks P H e i → RunH P M 0 (.code g H e (i :: is) t) .bad
  | goesCall {g H e x o f ys is t H' v r K N} : RunH P M K (.call f H (ys.map (Env.arg e))) (.ok H' v) → (isPtr v = true → o = true) →
      RunH P M N (.code g H' (upd e x v) is t) r → RunH P M (K + N) (.code g H e (.vdecl x o (.call f ys) :: is) t) r
  | haltsCall {g H e x o f ys is t r N} : RunH P M N (.call f H (ys.map (Env.arg e))) r → (∀ H' v, r ≠ .ok H' v) → RunH P M N (.code g H e (.vdecl x o (.call f ys) :: is) t) r
  | callMistyped {g H e x f ys is t H' v N} : RunH P M N (.call f H (ys.map (Env.arg e))) (.ok H' v) → isPtr v = true →
      RunH P M N (.code g H e (.vdecl x false (.call f ys) :: is) t) .confused
  -- ends
  | jmp {g H e j ys b r N} : (blocksB g.body).find? (·.j == j) = some b → b.params.length = ys.length →
      RunH P M N (.code g H (bindAll e b.params (ys.map (Env.arg e))) b.body.is b.body.tm) r → RunH P M (N + 1) (.code g H e [] (.jmp j ys)) r
  | caseCtor {g H e x as p k b r N} : tagOf H (e x) = some (k, p) → pick k.1 as = some (.ctor k p b) → RunH P M N (.code g H e b.is b.tm) r →
      RunH P M N (.code g H e [] (.case x as)) r
  | caseDefault {g H e x as t p b r N} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.default b) → RunH P M N (.code g H e b.is b.tm) r →
      RunH P M N (.code g H e [] (.case x as)) r
  | ends {g H e t r} : Over g H e t r → RunH P M 0 (.code g H e [] t) r
  -- a stretch before a release
  | enter {g H e x js is t r N} : M g → Own.stretch x [] [] js = true → RunH P M N (.stretch g H e [] [] x js is t) r →
      RunH P M N (.code g H e (js.map (·.1) ++ .dec x 1 :: is) t) r
  | waits {g H e w rd x f n i js is t r N} : lookup f rd = some i → RunH P M N (.stretch g H e (w ++ [⟨i, f, n⟩]) rd x js is t) r →
      RunH P M N (.stretch g H e w rd x ((.inc f n, true) :: js) is t) r
  | counts {g H e w rd x f n H1 js is t r N} : Onwards P NoCalls 0 H e (.inc f n) H1 e → RunH P M N (.stretch g H1 e w rd x js is t) r →
      RunH P M N (.stretch g H e w rd x ((.inc f n, false) :: js) is t) r
  | reads {g H e w rd x i f s H1 e1 js is t r N} : readOf i = some (f, s) → Onwards P NoCalls 0 H e i H1 e1 → RunH P M N (.stretch g H1 e1 w (noted x rd f s) x js is t) r →
      RunH P M N (.stretch g H e w rd x ((i, false) :: js) is t) r
  | within {g H e w rd x i js is t r} : Halts P NoCalls 0 H e i r → RunH P M 0 (.stretch g H e w rd x ((i, false) :: js) is t) r
  | breaksIn {g H e w rd x i js is t} : Breaks P H e i → RunH P M 0 (.stretch g H e w rd x ((i, false) :: js) is t) .bad
  -- the release: of what only the function holds, or as it is
  | alone {g H e w rd x is t r a c H1 N} : e x = .ptr a → H a = some c → c.count = 1 →
      Drop ((raise (givenTo e (oneLess [] w)) H).set a none) (fieldsBut (w.map (·.field)) 0 c.fields) (some H1) → RunH P M N (.code g H1 e is t) r →
      RunH P M N (.stretch g H e w rd x [] is t) r
  | aloneBad {g H e w rd x is t a c} : e x = .ptr a → H a = some c → c.count = 1 →
      Drop ((raise (givenTo e (oneLess [] w)) H).set a none) (fieldsBut (w.map (·.field)) 0 c.fields) none → RunH P M 0 (.stretch g H e w rd x [] is t) .bad
  | shared {g H e w rd x is t r H1 N} : Drop (raise (givenTo e w) H) [e x] (some H1) → RunH P M N (.code g H1 e is t) r → RunH P M N (.stretch g H e w rd x [] is t) r
  | sharedBad {g H e w rd x is t} : Drop (raise (givenTo e w) H) [e x] none → RunH P M 0 (.stretch g H e w rd x [] is t) .bad

/-! ## It does nothing else than the function's own code -/

section
variable {P : Prog}

theorem Breaks.ends {C : CallsDo} {H e i} (h : Breaks P H e i) {g : Fn} {is t} : Code P C g 0 H e (i :: is) t .bad := by
  cases h with
  | bad h => exact .bad h
  | dangling h1 h2 => exact .applyDangling h1 h2
  | set h1 h2 => exact .setBad h1 h2
  | setTag h1 h2 => exact .setTagBad h1 h2
  | sset h1 h2 => exact .ssetBad h1 h2
  | inc h1 h2 => exact .incBad h1 h2
  | dec h => exact .decBad h
  | del h1 h2 => exact .delBad h1 h2

theorem Onwards.first {C : CallsDo} {g : Fn} {H e i H1 e1 is t r n} (h : Onwards P NoCalls 0 H e i H1 e1) (hr : Code P C g n H1 e1 is t r) : Code P C g n H e (i :: is) t r := by
  cases h with
  | call h => exact h.elim
  | bind h1 h2 => exact .bind h1 h2 hr
  | apply h1 h2 => exact .apply h1 h2 hr
  | jdecl => exact .jdecl hr
  | set h1 h2 h3 h4 => exact .set h1 h2 h3 h4 hr
  | setTag h1 h2 h3 => exact .setTag h1 h2 h3 hr
  | sset h1 h2 h3 h4 h5 => exact .sset h1 h2 h3 h4 h5 hr
  | incImm h1 => exact .incImm h1 hr
  | incPers h1 h2 h3 => exact .incPers h1 h2 h3 hr
  | inc h1 h2 h3 => exact .inc h1 h2 h3 hr
  | dec h1 => exact .dec h1 hr
  | delImm h1 => exact .delImm h1 hr
  | del h1 h2 h3 => exact .del h1 h2 h3 hr

theorem Halts.ends {C : CallsDo} {g : Fn} {H e i r is t} (h : Halts P NoCalls 0 H e i r) : Code P C g 0 H e (i :: is) t r := by
  cases h with
  | callConfused h | callMore h | callMistyped h => exact h.elim
  | stop => exact .stop
  | confused h => exact .confused h
  | mistyped h1 h2 => exact .mistyped h1 h2
  | applyMistyped h1 h2 => exact .applyMistyped h1 h2
  | setConfused h => exact .setConfused h
  | setTagImm h => exact .setTagImm h
  | ssetConfused h => exact .ssetConfused h
  | ssetImm h => exact .ssetImm h

theorem Over.ends {C : CallsDo} {g : Fn} {H e t r} (h : Over g H e t r) : Code P C g 0 H e [] t r := by
  cases h with
  | ret h => exact .ret h
  | retConfused h1 h2 => exact .retConfused h1 h2
  | unreachable => exact .unreachable
  | lost h => exact .lost h
  | caseBad h1 h2 => exact .caseBad h1 h2
  | caseNone h1 h2 => exact .caseNone h1 h2
  | caseKind h1 h2 h3 => exact .caseKind h1 h2 h3

theorem givenTo_append {e : Env} (l' : List Taking) : ∀ l : List Taking, givenTo e (l ++ l') = fun b => givenTo e l b + givenTo e l' b
  | [] => by funext b; simp [givenTo]
  | c :: l => by funext b; simp only [List.cons_append, givenTo, givenTo_append l' l]; omega

/-- A count: the heap with so many references more. -/
theorem inc_raise {R} {H : Heap} {e : Env} {f n} (h : ∀ b, e f = .ptr b → ∃ c, H b = some c) : Onwards P R 0 H e (.inc f n) (raise (times (e f) n) H) e := by
  cases hf : e f with
  | imm m =>
    have : raise (times (.imm m) n) H = H := raise_zero fun _ _ _ _ => by simp [times]
    rw [this]; exact .incImm hf
  | ptr b =>
    obtain ⟨c, hc⟩ := h b hf
    by_cases h0 : c.count = 0
    · have : raise (times (.ptr b) n) H = H := raise_zero fun a d hd hd0 => by
        have : b ≠ a := fun e => by subst e; rw [hc] at hd; cases hd; exact hd0 h0
        simp [times, this]
      rw [this]; exact .incPers hf hc h0
    · have : raise (times (.ptr b) n) H = H.set b (some { c with count := c.count + n }) := by
        funext a
        by_cases e1 : a = b
        · subst e1; rw [Heap.set_same, raise_some hc]; simp [times, h0]
        · rw [Heap.set_ne _ _ e1]
          have e2 : b ≠ a := fun x => e1 x.symm
          cases ha : H a with
          | none => exact raise_none.2 ha
          | some d =>
            rw [raise_some ha]; simp only [times, V.ptr.injEq, e2, ite_false, Nat.add_zero]
            by_cases h1 : d.count = 0
            · rw [ite_eq_left h1, ← h1]
            · rw [ite_eq_right h1]
      rw [this]; exact .inc hf hc h0

/-- And there's no other. -/
theorem inc_is {R m} {H H1 : Heap} {e e1 : Env} {f n} (h : Onwards P R m H e (.inc f n) H1 e1) : H1 = raise (times (e f) n) H ∧ e1 = e ∧ ∀ b, e f = .ptr b → ∃ c, H b = some c := by
  have there : ∀ b, e f = .ptr b → ∃ c, H b = some c := fun b hb => by
    cases h with
    | incImm h1 => rw [hb] at h1; cases h1
    | incPers h1 h2 => rw [hb] at h1; cases h1; exact ⟨_, h2⟩
    | inc h1 h2 => rw [hb] at h1; cases h1; exact ⟨_, h2⟩
  have h2 := inc_raise (P := P) (R := R) (n := n) there
  refine ⟨?_, by cases h <;> rfl, there⟩
  generalize raise (times (e f) n) H = H2 at h2
  cases h with
  | incImm h1 => cases h2 with
    | incImm => rfl
    | incPers h3 | inc h3 => exact nomatch h1.symm.trans h3
  | incPers h1 h3 h4 => cases h2 with
    | incImm h5 => exact nomatch h1.symm.trans h5
    | incPers => rfl
    | inc h5 h6 h7 => rw [h1] at h5; cases h5; rw [h3] at h6; cases h6; exact absurd h4 h7
  | inc h1 h3 h4 => cases h2 with
    | incImm h5 => exact nomatch h1.symm.trans h5
    | incPers h5 h6 h7 => rw [h1] at h5; cases h5; rw [h3] at h6; cases h6; exact absurd h7 h4
    | inc h5 h6 _ => rw [h1] at h5; cases h5; rw [h3] at h6; cases h6; rfl

theorem scalar_raise {H : Heap} {e : Env} {k y a c} (d : Nat → Nat) (h : e y = .ptr a) (hc : H a = some c) : Eval P (raise d H) e (.scalar k y) (.ok (raise d H) (.imm (c.nums k))) :=
  .scalar (c := { c with count := if c.count = 0 then 0 else c.count + d a }) h (raise_some hc)

/-- Nothing that only reads can tell how often an object is counted. -/
theorem read_raise {R} {H H1 : Heap} {e e1 : Env} {i f s} (d : Nat → Nat) (hi : readOf i = some (f, s)) {m} (h : Onwards P NoCalls m H e i H1 e1) :
    H1 = H ∧ Onwards P R m (raise d H) e i (raise d H) e1 ∧ ∃ v, e1 = upd e f v ∧ ∀ k y, s = some (k, y) → ∃ a c, e y = .ptr a ∧ H a = some c ∧ c.fields[k]? = some v := by
  cases i with
  | vdecl f' o ex => cases ex with
    | proj k y =>
      simp only [readOf, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      cases h with
      | bind h1 h2 => cases h1 with
        | proj h3 h4 h5 =>
          exact ⟨rfl, .bind (.proj h3 (raise_some h4) h5) h2, _, rfl, fun k' y' e1 => by cases e1; exact ⟨_, _, h3, h4, h5⟩⟩
    | scalar k y =>
      simp only [readOf, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      cases h with
      | bind h1 h2 => cases h1 with
        | scalar h3 h4 => exact ⟨rfl, .bind (scalar_raise d h3 h4) h2, _, rfl, fun _ _ e1 => by cases e1⟩
        | scalarImm h3 => exact ⟨rfl, .bind (.scalarImm h3) h2, _, rfl, fun _ _ e1 => by cases e1⟩
    | _ => simp [readOf] at hi
  | _ => simp [readOf] at hi

/-- A count, or a read. -/
def Quiet (i : Instr) : Prop := (∃ f n, i = .inc f n) ∨ ∃ y, readOf i = some y

theorem halts_raise {H : Heap} {e : Env} {i r} (d : Nat → Nat) (hi : Quiet i) {m} (h : Halts P NoCalls m H e i r) : Halts P NoCalls m (raise d H) e i r := by
  rcases hi with ⟨f, n, rfl⟩ | ⟨⟨f, s⟩, hi⟩
  · cases h; exact .stop
  · cases i with
    | vdecl f' o ex => cases ex with
      | proj k y => cases h with
        | stop => exact .stop
        | confused h1 => cases h1 with
          | projNone h3 h4 h5 => exact .confused (.projNone h3 (raise_some h4) h5)
          | projImm h3 => exact .confused (.projImm h3)
        | mistyped h1 h2 => cases h1 with
          | proj h3 h4 h5 => exact .mistyped (.proj h3 (raise_some h4) h5) h2
      | scalar k y => cases h with
        | stop => exact .stop
        | confused h1 => cases h1 with
          | scalarNone h3 => exact .confused (.scalarNone h3)
        | mistyped h1 h2 => cases h1 with
          | scalar h3 h4 => exact .mistyped (scalar_raise d h3 h4) h2
          | scalarImm h3 => exact .mistyped (.scalarImm h3) h2
      | _ => simp [readOf] at hi
    | _ => simp [readOf] at hi

theorem breaks_raise {H : Heap} {e : Env} {i} (d : Nat → Nat) (hi : Quiet i) (h : Breaks P H e i) : Breaks P (raise d H) e i := by
  rcases hi with ⟨f, n, rfl⟩ | ⟨⟨f, s⟩, hi⟩
  · cases h with | inc h1 h2 => exact .inc h1 (raise_none.2 h2)
  · cases i with
    | vdecl f' o ex => cases ex with
      | proj k y => cases h with
        | bad h1 => cases h1 with | projDead h3 h4 => exact .bad (.projDead h3 (raise_none.2 h4))
      | scalar k y => cases h with
        | bad h1 => cases h1 with | scalarDead h3 h4 => exact .bad (.scalarDead h3 (raise_none.2 h4))
      | _ => simp [readOf] at hi
    | _ => simp [readOf] at hi

theorem raise_comm {d d' : Nat → Nat} {H : Heap} : raise d (raise d' H) = raise d' (raise d H) := by
  rw [raise_raise, raise_raise]; congr 1; funext b; omega

theorem raise_givenTo_more {H : Heap} {e : Env} {w : List Taking} {i f n} : raise (givenTo e (w ++ [⟨i, f, n⟩])) H = raise (times (e f) n) (raise (givenTo e w) H) := by
  rw [raise_raise, givenTo_append]; congr 1

theorem givenTo_nothing {H : Heap} {e : Env} : raise (givenTo e []) H = H := raise_zero fun _ _ _ _ => rfl

theorem givenTo_congr {e e1 : Env} : ∀ {w : List Taking}, (∀ k, k ∈ w → e1 k.f = e k.f) → givenTo e1 w = givenTo e w
  | [], _ => rfl
  | c :: w, h => by
    funext b
    simp only [givenTo, h c (List.mem_cons_self ..), givenTo_congr fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem lookup_but {f f' : Nat} : ∀ {rd : List (Nat × Nat)}, f' ≠ f → lookup f' (rd.filter (·.1 != f)) = lookup f' rd
  | [], _ => rfl
  | (g, i) :: rd, h => by
    by_cases e : g = f
    · subst e
      have : ((g, i).1 != g) = false := by simp
      rw [List.filter_cons, this]; simp only [Bool.false_eq_true, ite_false, lookup, h]
      exact lookup_but h
    · have : ((g, i).1 != f) = true := by simpa using e
      rw [List.filter_cons, this]; simp only [ite_true, lookup, lookup_but (rd := rd) h]

theorem lookup_none {f : Nat} : ∀ {rd : List (Nat × Nat)}, lookup f (rd.filter (·.1 != f)) = none
  | [] => rfl
  | (g, i) :: rd => by
    by_cases e : g = f
    · subst e
      have : ((g, i).1 != g) = false := by simp
      rw [List.filter_cons, this]; simp only [Bool.false_eq_true, ite_false]; exact lookup_none
    · have : ((g, i).1 != f) = true := by simpa using e
      rw [List.filter_cons, this]; simp only [ite_true, lookup, Ne.symm e, ite_false]; exact lookup_none

/-- What the check says of the state after an instruction that makes no call is so. -/
theorem goes_there (hW : WorldOk P) {g : Fn} {cert} {H H1 : Heap} {F top W α e e1 p q i} (hg : FnOk P g cert) (h : Sat P H F top W [] α e p)
    (hq : step g.callees findSig p i = .ok q) (hs : Onwards P NoCalls 0 H e i H1 e1) :
    ∃ F1 top1 α1, ∃ L : Nat → Nat, Sat P H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e1 q := by
  have sig := fun f σ hσ => hg.callees f σ (findSig_mem hσ)
  have same : ∀ {H1 : Heap} {F1 : Nat → List V} {top1 α1 e1}, Sat P H1 F1 top1 W [] α1 e1 q → ∃ F1 top1 α1, ∃ L : Nat → Nat,
      Sat P H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e1 q := fun h1 => ⟨_, _, _, fun _ => 0, h1⟩
  cases hs with
  | call h1 => exact h1.elim
  | bind h1 h2 =>
    obtain ⟨q1, w, h3, e1⟩ := chk_let hq
    subst e1
    obtain ⟨F1, top1, α1, L, s1, _, hw, _⟩ := (eval_ok (tidy_ok h).1 (tidy_nodeps p) sig h3 h1).2 _ _ rfl h2
    exact ⟨F1, top1, α1, L, bind_env s1 hw⟩
  | apply h1 h2 =>
    obtain ⟨F1, W1, hpre, hk⟩ := chk_apply h hq
    obtain ⟨F2, top2, L, α', s2, _⟩ := hk _ _ (hW.apply h1 hpre) h2
    exact ⟨F2, top2, α', L, s2⟩
  | jdecl => simp only [step] at hq; cases hq; exact same h
  | set h1 h2 _ h4 => obtain ⟨F1, s1, _⟩ := set_ok h hq h1 h2 h4; exact same s1
  | setTag h1 h2 _ => obtain ⟨F1, s1, _⟩ := setTag_ok h hq h1 h2; exact same s1
  | sset h1 h2 _ _ _ => obtain ⟨F1, s1, _⟩ := sset_ok h hq h1 h2; exact same s1
  | incImm h1 => obtain ⟨F1, s1, _⟩ := (inc_step h hq).1 _ h1; exact same s1
  | incPers h1 h2 h3 =>
    obtain ⟨c, h4, h5, _⟩ := (inc_step h hq).2 _ h1
    rw [h2] at h4; cases h4
    obtain ⟨F1, s1, _⟩ := h5 h3; exact same s1
  | inc h1 h2 h3 =>
    obtain ⟨c, h4, _, h5⟩ := (inc_step h hq).2 _ h1
    rw [h2] at h4; cases h4
    obtain ⟨F1, s1, _⟩ := h5 h3; exact same s1
  | dec h1 => obtain ⟨H2, F1, e1, s1, _⟩ := dec_step h hq h1; cases e1; exact same s1
  | delImm h1 => exact same ((del_step h hq).1 _ h1)
  | del h1 _ _ => obtain ⟨_, F1, s1, _⟩ := (del_step h hq).2 _ h1; exact same s1

/-- What's known in a stretch before the release of `x`: what was read of its fields, and what the counts are of that wait. While only the function holds the object, none of them is of
that itself. -/
structure Within (H : Heap) (e : Env) (w : List Taking) (rd : List (Nat × Nat)) (x : Nat) : Prop where
  read : ∀ f i, lookup f rd = some i → ∃ a c, e x = .ptr a ∧ H a = some c ∧ c.fields[i]? = some (e f)
  waits : ∀ k, k ∈ w → 0 < k.n ∧ (∃ a c, e x = .ptr a ∧ H a = some c ∧ c.fields[k.field]? = some (e k.f)) ∧ ∀ b, e k.f = .ptr b → ∃ c, H b = some c
  own : ∀ a c, e x = .ptr a → H a = some c → c.count = 1 → ∀ k, k ∈ w → e k.f ≠ .ptr a

theorem Within.raise {H e w rd x} (h : Within H e w rd x) (d) : Within (raise d H) e w rd x where
  read := fun f i h1 => by obtain ⟨a, c, h2, h3, h4⟩ := h.read f i h1; exact ⟨a, _, h2, raise_some h3, h4⟩
  waits := fun k hk => by
    obtain ⟨h1, ⟨a, c, h2, h3, h4⟩, h5⟩ := h.waits k hk
    exact ⟨h1, ⟨a, _, h2, raise_some h3, h4⟩, fun b hb => by obtain ⟨c, hc⟩ := h5 b hb; exact ⟨_, raise_some hc⟩⟩
  own := fun a c h1 h2 h3 k hk => by
    cases h4 : H a with
    | none => rw [raise_none.2 h4] at h2; cases h2
    | some c0 =>
      rw [raise_some h4] at h2; cases h2
      refine h.own a c0 h1 h4 ?_ k hk
      dsimp only at h3; split at h3 <;> omega

/-- What calls do in compiled code. -/
def CallsH (P : Prog) (M : Fn → Prop) : CallsDo := fun k f H vs r => RunH P M k (.call f H vs) r

/-- What's shown of a run of compiled code in up to `N` steps, of a function that the first check says yes to: it's one of the function's own code, with as many functions and join points
entered, whatever the calls do. -/
def DoesH (P : Prog) (M : Fn → Prop) (N n : Nat) : ConfH → Out → Prop
  | .call .., _ => True
  | .code g H e is t, r => n ≤ N → ∀ cert F top W α p, FnOk P g cert → Sat P H F top W [] α e p → chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok () →
      Code P (CallsH P M) g n H e is t r
  | .stretch g H e w rd x js is t, r => n ≤ N → ∀ cert F top W α p, FnOk P g cert → Sat P (raise (givenTo e w) H) F top W [] α e p →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (js.map (·.1) ++ .dec x 1 :: is) t = .ok () → Within H e w rd x →
      stretch x rd (w.map (·.f)) js = true → Code P (CallsH P M) g n (raise (givenTo e w) H) e (js.map (·.1) ++ .dec x 1 :: is) t r

/-- What a call of compiled code in up to `N` steps gives back, given what its signature asks for, is what that promises. -/
def GivesH (P : Prog) (M : Fn → Prop) (N : Nat) : Prop := ∀ k, k ≤ N → ∀ {f H vs H' v F top W}, (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs →
  CallsH P M k f H vs (.ok H' v) → Post H F W H' v ∧ HeldRet (P.sig f).held H' v

/-- **Compiled code that hands fields over does what the function's own code does**, in a function that the first check says yes to. -/
theorem hands_does {M : Fn → Prop} (hW : WorldOk P) {N} (hcalls : GivesH P M N) {n c r} (h : RunH P M n c r) : DoesH P M N n c r := by
  -- a step of the function's own code that makes no call, and the rest
  have next : ∀ {g : Fn} {cert H F top W α e p i is t H1 e1 n r}, FnOk P g cert → Sat P H F top W [] α e p →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (i :: is) t = .ok () → Onwards P NoCalls 0 H e i H1 e1 →
      (∀ F1 top1 W1 α1 q, Sat P H1 F1 top1 W1 [] α1 e1 q → chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q is t = .ok () → Code P (CallsH P M) g n H1 e1 is t r) →
      Code P (CallsH P M) g n H e (i :: is) t r := by
    intro g cert H F top W α e p i is t H1 e1 n r hg h hq hs hk
    obtain ⟨q, h1, h2⟩ := chk_step hq
    obtain ⟨F1, top1, α1, L, s1⟩ := goes_there hW hg h h1 hs
    exact hs.first (hk _ _ _ _ _ s1 h2)
  -- the release: what it leaves
  have release : ∀ {g : Fn} {cert H F top W α e p x is t H1 n r}, n ≤ N → FnOk P g cert → Sat P H F top W [] α e p →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (.dec x 1 :: is) t = .ok () → Drop H [e x] (some H1) → DoesH P M N n (.code g H1 e is t) r →
      Code P (CallsH P M) g n H e (.dec x 1 :: is) t r := fun hn hg h hq hd ih =>
    next hg h hq (.dec hd) fun F1 top1 W1 α1 q s1 h2 => ih hn _ F1 top1 W1 α1 q hg s1 h2
  have quiet : ∀ {x rd ws i js}, stretch x rd ws ((i, false) :: js) = true → Quiet i := fun {x rd ws i js} h => by
    cases i with
    | inc f n => exact .inl ⟨f, n, rfl⟩
    | _ =>
      simp only [stretch] at h
      split at h
      · rename_i h1; exact .inr ⟨_, h1⟩
      · cases h
  induction h with
  | @stop c => cases c with
    | call => trivial
    | code => exact fun _ _ _ _ _ _ _ _ _ _ => .stop
    | stretch => exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .stop
  | fn | other | given => trivial
  | goes h1 _ ih => exact fun hn cert F top W α p hg h hq => next hg h hq h1 fun F1 top1 W1 α1 q s1 h2 => ih hn cert F1 top1 W1 α1 q hg s1 h2
  | halts h1 => exact fun _ _ _ _ _ _ _ _ _ _ => h1.ends
  | breaks h1 => exact fun _ _ _ _ _ _ _ _ _ _ => h1.ends
  | goesCall hc ho _ _ ih2 =>
    intro hn cert F top W α p hg h hq
    obtain ⟨q, h1, h2⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h h1
    obtain ⟨F2, top2, L, α', s2, _⟩ := hk _ _ (hcalls _ (Nat.le_trans (Nat.le_add_right ..) hn) hl hpre hc) ho
    exact .call hc ho (ih2 (Nat.le_trans (Nat.le_add_left ..) hn) cert F2 top2 _ α' q hg s2 h2)
  | @haltsCall _ _ _ _ _ _ _ _ _ r _ hc hr _ =>
    intro _ _ _ _ _ _ _ _ _ _
    cases r with
    | ok H' v => exact absurd rfl (hr H' v)
    | bad => exact .callBad hc
    | confused => exact .callConfused hc
    | more => exact .callMore hc
  | callMistyped hc hv _ => exact fun _ _ _ _ _ _ _ _ _ _ => .callMistyped hc hv
  | jmp hb hl _ ih =>
    intro hn cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨q, F1, L, α', h1, _, s1⟩ := jump_ok h hq hb
    exact .jmp hb hl (ih (Nat.le_of_succ_le hn) cert F1 top _ α' q hg s1 (cert_mem hg.certified h1 hb))
  | caseCtor ht hp _ ih =>
    intro hn cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · obtain ⟨_, hm⟩ := pick_ctor hp
      obtain ⟨o, h2, h3⟩ := chkA_ctor hq hm
      obtain ⟨q, F1, e1, s1, _⟩ := enter_ctor h (var_ok h h1) h2 ht
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      exact .caseCtor ht hp (ih hn cert F1 top W α q hg s1 h4)
    · cases hq
  | @caseDefault g H e x as t r b _ _ ht hp _ ih =>
    intro hn0 cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · have hn : t.1 ∉ named as := fun hn => by
        obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [hp] at h2; cases h2
      obtain ⟨o, h2, h3⟩ := chkA_default hq (pick_default hp)
      obtain ⟨q, F1, e1, s1, _⟩ := enter_default h (var_ok h h1) h2 ht hn
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      exact .caseDefault ht hp (ih hn0 cert F1 top W α q hg s1 h4)
    · cases hq
  | ends h1 => exact fun _ _ _ _ _ _ _ _ _ _ => h1.ends
  | enter _ hs _ ih =>
    intro hn cert F top W α p hg h hq
    have := ih hn cert F top W α p hg (by rw [givenTo_nothing]; exact h) hq ⟨fun _ _ h => by simp [lookup] at h, fun _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h⟩ hs
    rwa [givenTo_nothing] at this
  | @waits g H e w rd x f n i js is t r N hf _ ih =>
    intro hN cert F top W α p hg h hq hw hs
    simp only [stretch, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨_, hn⟩, hs⟩ := hs
    obtain ⟨q, h1, _⟩ := chk_step hq
    have there : ∀ b, e f = .ptr b → ∃ c, H b = some c := fun b hb => by
      obtain ⟨c, hc, _⟩ := (inc_step h h1).2 b hb
      cases h2 : H b with
      | none => rw [raise_none.2 h2] at hc; cases hc
      | some c => exact ⟨c, rfl⟩
    refine next hg h hq (inc_raise fun b hb => by obtain ⟨c, hc⟩ := there b hb; exact ⟨_, raise_some hc⟩) fun F1 top1 W1 α1 q s1 h2 => ?_
    rw [← raise_givenTo_more (i := i)] at s1 ⊢
    refine ih hN cert F1 top1 W1 α1 q hg s1 h2 ⟨hw.read, fun k hk => ?_, fun a c ha hc h1c k hk => ?_⟩ (by rw [List.map_append]; exact hs)
    · rcases List.mem_append.1 hk with hk | hk
      · exact hw.waits k hk
      · cases List.mem_singleton.1 hk; exact ⟨hn, hw.read f i hf, there⟩
    · rcases List.mem_append.1 hk with hk | hk
      · exact hw.own a c ha hc h1c k hk
      · cases List.mem_singleton.1 hk
        intro hfa
        obtain ⟨a', c', h3, h4, h5⟩ := hw.read f i hf
        rw [ha] at h3; cases h3; rw [hc] at h4; cases h4
        have h6 : givenTo e w a = 0 := givenTo_none (hw.own a c ha hc h1c)
        refine not_its_own_inc h h1 hfa (raise_some hc) (by simp [h1c, h6]) ?_
        dsimp only at hfa ⊢
        rw [← hfa]; exact List.mem_iff_getElem?.2 ⟨i, h5⟩
  | @counts g H e w rd x f n H1 js is t r N h1 _ ih =>
    intro hN cert F top W α p hg h hq hw hs
    obtain ⟨rfl, _, there⟩ := inc_is h1
    refine next hg h hq (inc_raise fun b hb => by obtain ⟨c, hc⟩ := there b hb; exact ⟨_, raise_some hc⟩) fun F1 top1 W1 α1 q s1 h2 => ?_
    rw [raise_comm] at s1 ⊢
    exact ih hN cert F1 top1 W1 α1 q hg s1 h2 (hw.raise _) (by simpa only [stretch] using hs)
  | @reads g H e w rd x i f s H1 e1 js is t r N hi h1 _ ih =>
    intro hN cert F top W α p hg h hq hw hs
    obtain ⟨rfl, h2, v, rfl, h3⟩ := read_raise (R := NoCalls) (givenTo e w) hi h1
    obtain ⟨hx, hf, hs⟩ : f ≠ x ∧ f ∉ w.map (·.f) ∧ stretch x (noted x rd f s) (w.map (·.f)) js = true := by
      cases i with
      | inc => simp [readOf] at hi
      | _ => simp only [stretch, hi, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hs; exact ⟨hs.1.1, by simpa using hs.1.2, hs.2⟩
    have hold : ∀ k, k ∈ w → upd e f v k.f = e k.f := fun k hk => upd_ne _ _ fun e1 => hf (by rw [← e1]; exact List.mem_map.2 ⟨k, hk, rfl⟩)
    have hxe : upd e f v x = e x := upd_ne _ _ (Ne.symm hx)
    refine next hg h hq h2 fun F1 top1 W1 α1 q s1 h4 => ?_
    rw [← givenTo_congr hold] at s1 ⊢
    refine ih hN cert F1 top1 W1 α1 q hg s1 h4 ⟨fun f' i' h5 => ?_, fun k hk => ?_, fun a c ha hc h1c k hk => ?_⟩ hs
    · rw [hxe]
      by_cases e1 : f' = f
      · subst e1
        rw [upd_same]
        simp only [noted] at h5
        split at h5
        · rename_i i0 y
          split at h5
          · rename_i hy; subst hy
            simp only [List.cons_append, List.nil_append, lookup, ite_true, Option.some.injEq] at h5
            subst h5
            exact h3 _ _ rfl
          · rw [List.nil_append, lookup_none] at h5; cases h5
        · rw [List.nil_append, lookup_none] at h5; cases h5
      · rw [upd_ne _ _ e1]
        refine hw.read f' i' ?_
        simp only [noted] at h5
        split at h5
        · split at h5
          · simp only [List.cons_append, List.nil_append, lookup, e1, ite_false, lookup_but e1] at h5; exact h5
          · rwa [List.nil_append, lookup_but e1] at h5
        · rwa [List.nil_append, lookup_but e1] at h5
    · rw [hxe, hold k hk]; exact hw.waits k hk
    · rw [hxe] at ha; rw [hold k hk]; exact hw.own a c ha hc h1c k hk
  | within h1 => exact fun _ _ _ _ _ _ _ _ _ _ _ hs => (halts_raise _ (quiet hs) h1).ends
  | breaksIn h1 => exact fun _ _ _ _ _ _ _ _ _ _ _ hs => (breaks_raise _ (quiet hs) h1).ends
  | @alone g H e w rd x is t r a c H1 _ hx hc h1c hd _ ih =>
    intro hN cert F top W α p hg h hq hw _
    refine release hN hg h hq ?_ ih
    obtain ⟨q, h1, _⟩ := chk_step hq
    have h6 : givenTo e w a = 0 := givenTo_none (hw.own a c hx hc h1c)
    have hself := not_its_own_dec h h1 hx (raise_some hc) (by simp [h1c, h6])
    have hb : Bounded H := ⟨top, fun b hb => raise_none.1 (h.inv.bound b hb)⟩
    rw [hx]
    refine (handed_right hb hc h1c hself (fun k hk => ?_) (fun k b hk h5 => (hw.waits k hk).2.2 b h5) _).2 hd
    obtain ⟨h1, ⟨a', c', h2, h3, h4⟩, _⟩ := hw.waits k hk
    rw [hx] at h2; cases h2; rw [hc] at h3; cases h3; exact ⟨h4, h1⟩
  | @aloneBad g H e w rd x is t a c hx hc h1c hd =>
    intro _ cert F top W α p hg h hq hw _
    obtain ⟨q, h1, _⟩ := chk_step hq
    have h6 : givenTo e w a = 0 := givenTo_none (hw.own a c hx hc h1c)
    have hself := not_its_own_dec h h1 hx (raise_some hc) (by simp [h1c, h6])
    have hb : Bounded H := ⟨top, fun b hb => raise_none.1 (h.inv.bound b hb)⟩
    refine .decBad ?_
    show Drop _ [e x] none
    rw [hx]
    refine (handed_right hb hc h1c hself (fun k hk => ?_) (fun k b hk h5 => (hw.waits k hk).2.2 b h5) _).2 hd
    obtain ⟨h1, ⟨a', c', h2, h3, h4⟩, _⟩ := hw.waits k hk
    rw [hx] at h2; cases h2; rw [hc] at h3; cases h3; exact ⟨h4, h1⟩
  | shared hd _ ih => exact fun hN cert F top W α p hg h hq _ _ => release hN hg h hq hd ih
  | sharedBad hd => exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .decBad hd

/-- Where no field changes hands compiled code is the function's own. -/
theorem plain_does {M : Fn → Prop} {n c r} (h : RunH P M n c r) : ∀ {g H e is t}, c = .code g H e is t → ¬ M g → Code P (CallsH P M) g n H e is t r := by
  induction h <;> intro g H e is t hc hm <;> cases hc
  case stop => exact .stop
  case goes h1 _ ih => exact h1.first (ih rfl hm)
  case halts h1 => exact h1.ends
  case breaks h1 => exact h1.ends
  case goesCall h1 h2 _ _ ih => exact .call h1 h2 (ih rfl hm)
  case haltsCall r _ h1 h2 _ => cases r with
    | ok H' v => exact absurd rfl (h2 H' v)
    | bad => exact .callBad h1
    | confused => exact .callConfused h1
    | more => exact .callMore h1
  case callMistyped h1 h2 _ => exact .callMistyped h1 h2
  case jmp h1 h2 _ ih => exact .jmp h1 h2 (ih rfl hm)
  case caseCtor h1 h2 _ ih => exact .caseCtor h1 h2 (ih rfl hm)
  case caseDefault h1 h2 _ ih => exact .caseDefault h1 h2 (ih rfl hm)
  case ends h1 => exact h1.ends
  case enter h1 _ _ _ => exact absurd h1 hm

end

/-! ## A whole program -/

section
variable {P Q R : Prog} {second : String → Option String} {M : Fn → Prop}

/-- A call that enters a function which is in both programs as it was, or changed as the third check allows, does in `P` what it does in `Q`, if all calls in no more steps do. -/
theorem enter_ok (hP : ProgOk P) (hw : SameWorld P Q) {C : CallsDo} {N} (hcalls : CallsOk P Q C (N + 1)) {f g} (hf : Q.fns f = some g)
    (hc : Q.fns f = P.fns f ∨ ∃ gr old new pl, Changed P Q f gr old new pl) {H vs F top W r} (hpre : Pre P H F top W (P.sig f).params vs)
    (hl : g.sig.params.length = vs.length) (ha : argsOk (P.sig f).params vs = true)
    (hr : Code Q C g N H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm r) : Old P 0 (N + 1) (.call f H vs) r := by
  rcases hc with h | ⟨gr, old, new, pl, h⟩
  · rw [h] at hf
    have hs := hP.sig f g hf
    obtain ⟨cert, hg⟩ := hP.fns f g hf
    rw [hs] at hpre
    obtain ⟨p, α, s1, h1⟩ := fn_start hg.certified hl (by rw [← hs]; exact ha) hpre
    obtain ⟨m, h2, h3⟩ := unchanged_does (of := id) hw hP.world (fun k hk h _ _ _ _ _ _ hl hpre hr => hcalls.is (by omega) hl hpre hr)
      (fun k hk h _ _ _ _ _ _ _ _ hl hpre _ hr => (safe hP hr _ _ _ hl hpre).2 _ _ rfl) (fun _ _ _ => rfl) hg hr (Nat.le_refl _) F top W α p s1 h1
    exact ⟨m + 1, old_succ h2, .fn hf hl ha h3⟩
  · rw [h.now] at hf; cases hf
    have hs := hP.sig f old h.was
    rw [hs] at hpre ha
    exact enter_same hP h (has hP hw h _ hcalls N (Nat.lt_succ_self _)) hpre (by rw [← h.parts.1.1]; exact hl) ha hr

theorem RunH.none {k f H vs r} (h : RunH P M k (.call f H vs) r) (hf : P.fns f = none) : Run P k (.call f H vs) r := by
  cases h with
  | stop => exact .stop
  | fn h1 => rw [hf] at h1; cases h1
  | other _ h1 => exact h1
  | given h1 => exact h1

/-- What a call does that ends at once is the same in every program of one world in which that function has no code, or in which it has. -/
theorem same_start (hw : SameWorld P Q) {f H vs r} (h : Run Q 0 (.call f H vs) r) (hf : Q.fns f = none → P.fns f = none) : Run P 0 (.call f H vs) r := by
  have hsig : Q.sig = P.sig := by rw [hw]
  have hext : Q.extern = P.extern := by rw [hw]
  generalize hn : (0 : Nat) = n at h
  cases h with
  | fn => cases hn
  | stop => exact .stop
  | dangling h1 h2 h3 h4 => exact .dangling (hsig ▸ h1) (hsig ▸ h2) h3 h4
  | misgiven h1 => exact .misgiven (hsig ▸ h1)
  | miscounted h1 => exact .miscounted (hsig ▸ h1)
  | extern h1 h2 h3 h4 h5 => exact .extern (hf h1) (hsig ▸ h2) (hsig ▸ h3) (hsig ▸ h4) (hext ▸ h5)
  | unheld h1 h2 h3 h4 => exact .unheld (hf h1) (hsig ▸ h2) (hsig ▸ h3) (hsig ▸ h4)

/-- **What compiled code does, whatever it's made of.** `P`: certified code; `Q`: the same with functions changed, each as the third check allows; `R`: the same as `Q`, where some calls
of C functions go to their second forms, which don't ask who holds what they're given, and the first check has accepted each function with such a call. And in functions that it says yes to
as they are, fields may change hands at an object's release (`M`). Whatever a call does in the compiled code (`RunH`), given what its signature asks for, it does in `P`: the same result,
the same objects in memory, each counted as often, and an end where `P` ends. And it never goes bad. -/
theorem hands_ok (hP : ProgOk P) (hw : SameWorld P Q) (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ gr old new pl, Changed P Q f gr old new pl)
    (ha : Asked second Q R) (hR : ∀ f, R.fns f = Q.fns f ∨ ∀ g, R.fns f = some g → ∃ cert, FnOk R g cert)
    (hM : ∀ f g, R.fns f = some g → M g → ∃ cert, FnOk R g cert)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : RunH R M n (.call f H vs) r) : (∃ m, n ≤ many * m ∧ Run P m (.call f H vs) r) ∧ r ≠ .bad ∧
      ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  have hw' : SameWorld P R := ha.world.trans hw
  have hsig : R.sig = P.sig := by rw [hw']
  have hsigQ : Q.sig = P.sig := by rw [hw]
  -- what has no code in one has none in the others
  have noneQ : ∀ {f}, Q.fns f = none → R.fns f = none := fun {f} h => by
    rcases ha.fns f with ⟨_, h1⟩ | ⟨_, _, _, h1, _⟩
    · exact h1
    · rw [h] at h1; cases h1
  have backQ : ∀ {f}, R.fns f = none → Q.fns f = none := fun {f} h => by
    rcases ha.fns f with ⟨h1, _⟩ | ⟨_, _, _, _, h1, _⟩
    · exact h1
    · rw [h] at h1; cases h1
  have noneR : ∀ {f}, R.fns f = none → P.fns f = none := fun {f} h => by
    rcases hc f with h1 | ⟨_, _, _, _, h1⟩
    · rw [← h1]; exact backQ h
    · have := h1.now; rw [backQ h] at this; cases this
  have hWR : WorldOk R := by
    refine ⟨fun hf hl hx hpre => ?_, fun hx hpre => ?_⟩
    · rw [hsig] at hl hpre ⊢
      exact hP.world.extern (noneR hf) hl (by rw [← show R.extern = P.extern by rw [hw']]; exact hx) (hpre.world hw'.symm)
    · exact hP.world.apply (by rw [← show R.apply = P.apply by rw [hw']]; exact hx) (hpre.world hw'.symm)
  suffices calls : ∀ n f H vs r F top W, Pre P H F top W (P.sig f).params vs → (P.sig f).params.length = vs.length → RunH R M n (.call f H vs) r →
      Old P 0 n (.call f H vs) r ∧ r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v by
    obtain ⟨⟨m, h1, h2⟩, h3⟩ := calls n f H vs r F top W hpre hl hrun
    exact ⟨⟨m, by omega, h2⟩, h3⟩
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro f H vs r F top W hpre hl hrun
  -- (that it doesn't go wrong follows from that it's one of the first program's)
  suffices one : r ≠ .bad ∧ Old P 0 n (.call f H vs) r by
    obtain ⟨h1, m, h2, h3⟩ := one
    exact ⟨⟨m, h2, h3⟩, h1, (safe hP h3 F top W hl hpre).2⟩
  -- what ends at once
  have at_once : Run R 0 (.call f H vs) r → n = 0 → r ≠ .bad ∧ Old P 0 n (.call f H vs) r := fun h h0 => by
    subst h0
    have h' := same_start hw' h noneR
    exact ⟨(safe hP h' F top W hl hpre).1, 0, Nat.zero_le _, h'⟩
  have safeC : ∀ k, k < n → ∀ f H vs r, RunH R M k (.call f H vs) r → Safe R (.call f H vs) r := fun k hk f H vs r h F top W hl hpre => by
    rw [hsig] at hl hpre ⊢
    exact (ih k hk f H vs r F top W (hpre.world hw'.symm) hl h).2
  cases hrun with
  | stop => exact ⟨by simp, 0, Nat.zero_le _, .stop⟩
  | other _ h | given h => exact at_once h rfl
  | @fn _ _ _ g _ N hf hl' ha' hr =>
    have ha1 := ha'
    rw [hsig] at ha1
    -- the code that the first check has said yes to, or that no field changes hands in
    have key : ∀ {cert}, FnOk R g cert → Code R (CallsH R M) g N H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm r := fun {cert} hg => by
      have hs : R.sig f = g.sig := by
        rcases ha.fns f with ⟨_, h1⟩ | ⟨g0, g1, _, h1, h2, h3, _⟩
        · rw [h1] at hf; cases hf
        · rw [h2] at hf; cases hf
          rw [h3, hsig]
          rcases hc f with h4 | ⟨_, _, _, _, h4⟩
          · exact hP.sig f g0 (by rw [← h4]; exact h1)
          · have := h4.now; rw [h1] at this; cases this
            rw [h4.parts.1.1]; exact hP.sig f _ h4.was
      have hpre' := hpre.world hw'
      rw [← hsig, hs] at hpre'
      obtain ⟨p, α, s1, h1⟩ := fn_start hg.certified hl' (by rw [← hs]; exact ha') hpre'
      exact hands_does (M := M) (N := N) hWR (fun k hk f H vs H' v F top W hl hpre h => (safeC k (by omega) f H vs _ h F top W hl hpre).2 _ _ rfl) hr (Nat.le_refl _) cert F top W α p hg s1 h1
    have code : Code R (CallsH R M) g N H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm r := by
      by_cases hm : M g
      · obtain ⟨cert, hg⟩ := hM f g hf hm; exact key hg
      · exact plain_does hr rfl hm
    -- none of its calls goes bad, and each does in `P` what it does here
    have within : Code R (fun k f H vs r => k ≤ N ∧ RunH R M k (.call f H vs) r) g N H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm r :=
      code.mono (P := R) (Q := R) rfl (fun hk h => ⟨hk, h⟩) (Nat.le_refl _)
    rcases ha.fns f with ⟨_, h1⟩ | ⟨g0, g1, xs, h1, h2, h3, h4⟩
    · rw [h1] at hf; cases hf
    rw [h2] at hf; cases hf
    have callsQ : CallsOk P Q (fun k f H vs r => r ≠ .bad ∧ k ≤ N ∧ (∃ f', (f' = f ∨ second f = some f') ∧ RunH R M k (.call f' H vs) r)) (N + 1) := by
      refine ⟨fun {k f H vs r F top W} hk hl hpre ⟨hb, _, f', hf', h⟩ => ?_, fun {k f H vs r} hk hf ⟨hb, _, f', hf', h⟩ => ?_⟩
      · rcases hf' with e | hf'
        · subst e; exact (ih k (by omega) _ _ _ _ F top W hpre hl h).1
        · obtain ⟨h5, h6, _⟩ := ha.forms f f' hf'
          -- (a second form is a function without code)
          have h7 : Run Q k (.call f' H vs) r := by
            have h8 := h.none (noneQ h6)
            have h0 : k = 0 := by
              cases h8 with
              | fn hg => rw [noneQ h6] at hg; cases hg
              | _ => rfl
            subst h0; exact same_start ha.world h8 backQ
          have h9 := in_first ha hf' h7 hb
          have h0 : k = 0 := by
            cases h9 with
            | fn hg => rw [h5] at hg; cases hg
            | _ => rfl
          subst h0
          exact ⟨0, Nat.zero_le _, same_start hw h9 fun hn => noneR (noneQ hn)⟩
      · have h8 : ∀ {f'}, Q.fns f' = none → RunH R M k (.call f' H vs) r → Run Q k (.call f' H vs) r := fun {f'} hn h => by
          have h8 := h.none (noneQ hn)
          have h0 : k = 0 := by
            cases h8 with
            | fn hg => rw [noneQ hn] at hg; cases hg
            | _ => rfl
          subst h0; exact same_start ha.world h8 backQ
        rcases hf' with e | hf'
        · subst e; exact h8 hf h
        · exact in_first ha hf' (h8 (ha.forms f f' hf').2.1 h) hb
    -- the first check's word that the code itself doesn't go bad, or the third one's
    have good : (∃ cert, FnOk R g cert) → r ≠ .bad := fun ⟨cert, hg⟩ => by
      have hs : R.sig f = g.sig := by
        rw [h3, hsig]
        rcases hc f with h4 | ⟨_, _, _, _, h4⟩
        · exact hP.sig f g0 (by rw [← h4]; exact h1)
        · have := h4.now; rw [h1] at this; cases this
          rw [h4.parts.1.1]; exact hP.sig f _ h4.was
      have hpre' := hpre.world hw'
      rw [← hsig, hs] at hpre'
      obtain ⟨p, α, s1, h5⟩ := fn_start hg.certified hl' (by rw [← hs]; exact ha') hpre'
      exact (safe_code (C := CallsH R M) (N := N) hWR (fun k hk f H vs r h => safeC k (by omega) f H vs r h) code (Nat.le_refl _) cert F top W α p hg s1 h5).1
    have old : ∀ {r'}, r' ≠ .bad → r' = r → Old P 0 (N + 1) (.call f H vs) r' := fun {r'} hb e => by
      subst e
      have cQ := in_old_code (D := fun k f H vs r => r ≠ .bad ∧ k ≤ N ∧ (∃ f', (f' = f ∨ second f = some f') ∧ RunH R M k (.call f' H vs) r)) ha
        (fun {k f0 f H vs r} hf hc hb => ⟨hb, hc.1, f, hf, hc.2⟩) within g0 xs _ _ h3 h4 (by rw [h4, once_is]) (by rw [h4, once_tm]) hb
      rw [h3] at cQ hl'
      exact enter_ok hP hw callsQ h1 (hc f) hpre hl' ha1 cQ
    rcases hR f with e | h
    case inr => exact ⟨good (h g h2), old (good (h g h2)) rfl⟩
    -- (as the third check left it: then it's one of the first program's, even if it goes bad, and those don't)
    have callsH : CallsOk P Q (CallsH R M) (N + 1) := by
      refine ⟨fun {k f H vs r F top W} hk hl hpre h => (ih k (by omega) _ _ _ _ F top W hpre hl h).1, fun {k f H vs r} hk hf h => ?_⟩
      have h8 := RunH.none h (noneQ hf)
      have h0 : k = 0 := by
        cases h8 with
        | fn hg => rw [noneQ hf] at hg; cases hg
        | _ => rfl
      subst h0; exact same_start ha.world h8 backQ
    have hq : Q.fns f = some g := by rw [← e]; exact h2
    have := enter_ok hP hw callsH hq (hc f) hpre hl' ha1 (code.mono (P := Q) (Q := R) (D := CallsH R M) (N := N) ha.world (fun _ h => h) (Nat.le_refl _))
    obtain ⟨m, h5, h6⟩ := this
    exact ⟨(safe hP h6 F top W hl hpre).1, m, h5, h6⟩

end

#print axioms hands_ok

end Own
