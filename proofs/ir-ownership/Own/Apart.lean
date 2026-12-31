import Own.Slot

/-! # Runs in which a field, or a slot of an array, may hold a copy

What's taken for granted of the code that Lean's compiler makes is said of these runs, and of nothing else (spec 048 DEC-5). -/

namespace Own

/-- Places in code. -/
structure CodePlaces where
  /-- A function, a variable that holds an object, one of that object's fields, the code that's left behind the count, and what the heap and the variables hold there. -/
  fields : Fn → Nat → Nat → List Instr → Term → Heap → Env → Prop
  /-- A function, a variable that holds an array, one that holds the index of one of its slots, the code that's left, and what the heap and the variables hold there. -/
  slots : Fn → Nat → Nat → List Instr → Term → Heap → Env → Prop
  /-- A function, a variable that holds an object, a call that's given that, the code that's left behind it, and in which heap the call begins, with what in the variables. -/
  kept : Fn → Nat → Instr → List Instr → Term → Heap → Env → Prop

/-- **A run in which a field may hold a copy, or a slot:** as `Run`, with two steps more. At the places `M.fields`, right after a function has counted what field `i` of `x` holds,
where nobody else holds `x`, that field may hold a copy of it from then on: other objects, that nobody counts, which hold the same (`apart`). So what the function has counted for itself is
held once less often. At the places `M.slots`, where nobody else holds array `x`, the slot at the index that `k` holds may hold a copy of what it holds, and that itself is released (`slot`).
So whoever else has it holds it once less often, too. There `x` holds an array, or the run has found a value of another type than the code says (`noArray`). At the places `M.kept`, a call
that's given what `x` holds, which the function has counted for itself, too, `x` may hold a copy of that from the call on, and the call finds the object held once less often (`kept`,
`keptHalts`). What's a place goes by the heap and the variables there, too, not by the code alone: the same code can stand at two places, and this isn't so of both (Own/Kept.lean). -/
inductive RunC (P : Prog) (M : CodePlaces) : Nat → Conf → Out → Prop where
  | stop {c} : RunC P M 0 c .more
  | fn {f H vs g r N} : P.fns f = some g → g.sig.params.length = vs.length → argsOk (P.sig f).params vs = true →
      RunC P M N (.code g H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm) r → RunC P M (N + 1) (.call f H vs) r
  | misgiven {f H vs} : argsOk (P.sig f).params vs = false → RunC P M 0 (.call f H vs) .confused
  | miscounted {f H vs} : (P.sig f).params.length ≠ vs.length → RunC P M 0 (.call f H vs) .confused
  | extern {f H vs H' v} : P.fns f = none → argsOk (P.sig f).params vs = true → (P.sig f).params.length = vs.length → HeldIn H (heldV (P.sig f).params vs) →
      P.extern f H vs H' v → RunC P M 0 (.call f H vs) (.ok H' v)
  /-- An instruction, and the rest. (A call's own run is one of these, too.) -/
  | goes {g H e i H1 e1 is t r m n} : Onwards P (fun n f H vs r => RunC P M n (.call f H vs) r) m H e i H1 e1 → RunC P M n (.code g H1 e1 is t) r →
      RunC P M (m + n) (.code g H e (i :: is) t) r
  | halts {g H e i is t r n} : Halts P (fun n f H vs r => RunC P M n (.call f H vs) r) n H e i r → RunC P M n (.code g H e (i :: is) t) r
  | apart {g H e x i y is t a b c d E b' r n} : M.fields g x i is t H e → e x = .ptr a → H a = some c → c.count = 1 → c.fields[i]? = some (.ptr b) →
      e y = .ptr b → H b = some d → d.count ≠ 0 →
      Static E → Bounded E → (∀ z z', H z = some z' → E z = none) → SameVal (fun _ _ => True) H (.ptr b) (H.and E) (.ptr b') → E b' ≠ none →
      RunC P M n (.code g ((H.and E).set a (some (c.put i (.ptr b')))) e is t) r → RunC P M n (.code g H e (.inc y 1 :: is) t) r
  | slot {g H e x k i is t a b c H1 E b' r n} : M.slots g x k is t H e → e x = .ptr a → H a = some c → c.count = 1 → e k = .imm i → c.fields[i]? = some (.ptr b) →
      Drop (H.set a (some (c.put i (.imm 0)))) [.ptr b] (some H1) →
      Static E → Bounded E → (∀ z z', H z = some z' → E z = none) → SameVal (fun _ _ => True) H (.ptr b) (H.and E) (.ptr b') → E b' ≠ none →
      RunC P M n (.code g ((H1.and E).set a (some (c.put i (.ptr b')))) e is t) r → RunC P M n (.code g H e is t) r
  | noArray {g H e x k is t m} : M.slots g x k is t H e → e x = .imm m → RunC P M 0 (.code g H e is t) .confused
  | kept {g H e x i is t a c k H1 e1 E a' r m n} : M.kept g x i is t (H.set a (some { c with count := k + 1 })) e → e x = .ptr a → H a = some c → c.count = k + 2 →
      Onwards P (fun n f H vs r => RunC P M n (.call f H vs) r) m (H.set a (some { c with count := k + 1 })) e i H1 e1 →
      Static E → Bounded E → (∀ z z', H z = some z' → E z = none) → (∀ z z', H1 z = some z' → E z = none) →
      SameVal (fun _ _ => True) H (.ptr a) (H.and E) (.ptr a') → E a' ≠ none →
      RunC P M n (.code g (H1.and E) (upd e1 x (.ptr a')) is t) r → RunC P M (m + n) (.code g H e (i :: is) t) r
  | keptHalts {g H e x i is t a c k r n} : M.kept g x i is t (H.set a (some { c with count := k + 1 })) e → e x = .ptr a → H a = some c → c.count = k + 2 →
      Halts P (fun n f H vs r => RunC P M n (.call f H vs) r) n (H.set a (some { c with count := k + 1 })) e i r → RunC P M n (.code g H e (i :: is) t) r
  | ret {g H e a} : (isPtr (Env.arg e a) = true → g.sig.ret = true) → RunC P M 0 (.code g H e [] (.ret a)) (.ok H (Env.arg e a))
  | retConfused {g H e a} : isPtr (Env.arg e a) = true → g.sig.ret = false → RunC P M 0 (.code g H e [] (.ret a)) .confused
  | unreachable {g H e} : RunC P M 0 (.code g H e [] .unreachable) .confused
  | jmp {g H e j ys b r n} : (blocksB g.body).find? (·.j == j) = some b → b.params.length = ys.length →
      RunC P M n (.code g H (bindAll e b.params (ys.map (Env.arg e))) b.body.is b.body.tm) r → RunC P M (n + 1) (.code g H e [] (.jmp j ys)) r
  | lost {g H e j ys} : (∀ b, (blocksB g.body).find? (·.j == j) = some b → b.params.length ≠ ys.length) → RunC P M 0 (.code g H e [] (.jmp j ys)) .confused
  | caseCtor {g H e x as p k b r n} : tagOf H (e x) = some (k, p) → pick k.1 as = some (.ctor k p b) →
      RunC P M n (.code g H e b.is b.tm) r → RunC P M n (.code g H e [] (.case x as)) r
  | caseDefault {g H e x as t p b r n} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.default b) →
      RunC P M n (.code g H e b.is b.tm) r → RunC P M n (.code g H e [] (.case x as)) r
  | caseNone {g H e x as t p} : tagOf H (e x) = some (t, p) → pick t.1 as = none → RunC P M 0 (.code g H e [] (.case x as)) .confused
  | caseKind {g H e x as t p k q b} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.ctor k q b) → (t, p) ≠ (k, q) →
      RunC P M 0 (.code g H e [] (.case x as)) .confused

/-- A call that ends, whatever it does: some number of functions and join points is more than any of its runs enters. -/
def Ends (R : Nat → Conf → Out → Prop) (c : Conf) : Prop := ∃ N, ∀ n, R n c .more → n ≤ N

/-- **What is taken for granted of `P0`, the program that Lean's compiler makes** (spec 048 DEC-5): wherever in its code a compiled function is, it goes on to the same value from the same
values, whoever else holds them. Said here of no more than what's needed: at the places `M` a field may hold a copy of what the function has just counted, in place of that itself, a slot
of an array that only the function holds a copy of what's there (and it's an array that's there), and a variable whose object a call is given and the function has counted for itself a copy
of that, from the call on. `P` is the
same code among closures, and code compiled elsewhere that calls it, in which that may be so, too (`Elsewhere`); in `P0` it's so nowhere. `has`: which numbers an object of a kind has; what's
at any other place is what was in memory. `typed`: which calls are given values of the types that the function's parameters have in Lean. Of others nothing is said: what's no array where
one belongs may be found at a place, and only handed on in `P0`. -/
structure Fair (P0 P : Prog) (M : CodePlaces) (typed : String → Heap → List V → Prop) (has : Kind → Nat → Prop) : Prop where
  code : P.fns = P0.fns ∧ P.sig = P0.sig
  same : ∀ {f H vs F top W n H1 v}, typed f H vs → Pre P H F top W (P.sig f).params vs → (P.sig f).params.length = vs.length → RunC P M n (.call f H vs) (.ok H1 v) →
    ∃ m H2 v2, Run P0 m (.call f H vs) (.ok H2 v2) ∧ SameVal has H1 v H2 v2
  /-- Nor does it find a value of another type than the code says. -/
  types : ∀ {f H vs F top W n}, typed f H vs → Pre P H F top W (P.sig f).params vs → (P.sig f).params.length = vs.length → RunC P M n (.call f H vs) .confused →
    ∃ m, Run P0 m (.call f H vs) .confused
  /-- And it comes to an end, if it does. -/
  ends : ∀ {f H vs F top W}, typed f H vs → Pre P H F top W (P.sig f).params vs → (P.sig f).params.length = vs.length → Ends (Run P0) (.call f H vs) → Ends (RunC P M) (.call f H vs)

/-- What code compiled elsewhere does with the new functions, it does with the old ones, in runs where fields may hold copies: closures are applied there, too. -/
structure Elsewhere (P Q : Prog) : Prop where
  const : Q.const = P.const
  interp : Q.interp = P.interp
  lit : Q.lit = P.lit
  sig : Q.sig = P.sig
  extern : ∀ {f H vs H1 v}, Q.extern f H vs H1 v → ∀ C, ∃ E, Above C E ∧ Static E ∧ Bounded E ∧ P.extern f H vs (H1.and E) v
  apply : ∀ {H vs H1 v}, Q.apply H vs H1 v → ∀ C, ∃ E, Above C E ∧ Static E ∧ Bounded E ∧ P.apply H vs (H1.and E) v

/-- Every plain run is one of those. -/
theorem Run.plain {P : Prog} {M : CodePlaces} {n c r} (h : Run P n c r) (hb : r ≠ .bad) : RunC P M n c r := by
  have goes : ∀ {g H e i H1 e1 is t r m n}, Onwards P (fun n f H vs r => RunC P M n (.call f H vs) r) m H e i H1 e1 → RunC P M n (.code g H1 e1 is t) r →
      m = 0 → RunC P M n (.code g H e (i :: is) t) r := fun h1 h2 h3 => by subst h3; have := RunC.goes h1 h2; rwa [Nat.zero_add] at this
  induction h with
  | stop => exact .stop
  | dangling | unheld | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad | caseBad => exact absurd rfl hb
  | fn h1 h2 h3 _ ih => exact .fn h1 h2 h3 (ih hb)
  | misgiven h1 => exact .misgiven h1
  | miscounted h1 => exact .miscounted h1
  | extern h1 h2 h3 h4 h5 => exact .extern h1 h2 h3 h4 h5
  | confused h1 => exact .halts (.confused h1)
  | bind h1 h2 _ ih => exact goes (.bind h1 h2) (ih hb) rfl
  | callConfused _ ih => exact .halts (.callConfused (ih (by simp)))
  | callMore _ ih => exact .halts (.callMore (ih (by simp)))
  | call _ h2 _ ih1 ih2 => exact .goes (.call (ih1 (by simp)) h2) (ih2 hb)
  | callMistyped _ h2 ih => exact .halts (.callMistyped (ih (by simp)) h2)
  | apply h1 h2 _ ih => exact goes (.apply h1 h2) (ih hb) rfl
  | applyMistyped h1 h2 => exact .halts (.applyMistyped h1 h2)
  | mistyped h1 h2 => exact .halts (.mistyped h1 h2)
  | jdecl _ ih => exact goes .jdecl (ih hb) rfl
  | set h1 h2 h3 h4 _ ih => exact goes (.set h1 h2 h3 h4) (ih hb) rfl
  | setConfused h1 => exact .halts (.setConfused h1)
  | setTag h1 h2 h3 _ ih => exact goes (.setTag h1 h2 h3) (ih hb) rfl
  | setTagImm h1 => exact .halts (.setTagImm h1)
  | sset h1 h2 h3 h4 h5 _ ih => exact goes (.sset h1 h2 h3 h4 h5) (ih hb) rfl
  | ssetConfused h1 => exact .halts (.ssetConfused h1)
  | ssetImm h1 => exact .halts (.ssetImm h1)
  | incImm h1 _ ih => exact goes (.incImm h1) (ih hb) rfl
  | incPers h1 h2 h3 _ ih => exact goes (.incPers h1 h2 h3) (ih hb) rfl
  | inc h1 h2 h3 _ ih => exact goes (.inc h1 h2 h3) (ih hb) rfl
  | dec h1 _ ih => exact goes (.dec h1) (ih hb) rfl
  | delImm h1 _ ih => exact goes (.delImm h1) (ih hb) rfl
  | del h1 h2 h3 _ ih => exact goes (.del h1 h2 h3) (ih hb) rfl
  | ret h1 => exact .ret h1
  | retConfused h1 h2 => exact .retConfused h1 h2
  | unreachable => exact .unreachable
  | jmp h1 h2 _ ih => exact .jmp h1 h2 (ih hb)
  | lost h1 => exact .lost h1
  | caseCtor h1 h2 _ ih => exact .caseCtor h1 h2 (ih hb)
  | caseDefault h1 h2 _ ih => exact .caseDefault h1 h2 (ih hb)
  | caseNone h1 h2 => exact .caseNone h1 h2
  | caseKind h1 h2 h3 => exact .caseKind h1 h2 h3

end Own
