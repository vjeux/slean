import Own.State

/-! # A run of a function's code in which calls do what's said of them

`Run` tells what calls do by the code of what's called. Here it's given (`C`), so that something can be said of one function while the others are compiled otherwise. -/

namespace Own

/-- What calls do: in how many steps, which function, from which heap, given what, and how that ends. -/
abbrev CallsDo := Nat → String → Heap → List V → Out → Prop

/-- What they do in a program. -/
def Calls (P : Prog) : CallsDo := fun n f H vs r => Run P n (.call f H vs) r

/-- A run of code of `fn`, step for step as `Run` has it. -/
inductive Code (P : Prog) (C : CallsDo) (fn : Fn) : Nat → Heap → Env → List Instr → Term → Out → Prop where
  | stop {H e is t} : Code P C fn 0 H e is t .more
  -- `let x := e`
  | bad {H e x o ex is t} : Eval P H e ex .bad → Code P C fn 0 H e (.vdecl x o ex :: is) t .bad
  | confused {H e x o ex is t} : Eval P H e ex .confused →
      Code P C fn 0 H e (.vdecl x o ex :: is) t .confused
  | bind {H e x is t H' v r} {o : IsObj} {ex : Expr} : Eval P H e ex (.ok H' v) →
      (isPtr v = true → o = true) → Code P C fn N H' (upd e x v) is t r →
      Code P C fn N H e (.vdecl x o ex :: is) t r
  | callBad {H e x o f ys is t} : C N f H (ys.map (Env.arg e)) .bad →
      Code P C fn N H e (.vdecl x o (.call f ys) :: is) t .bad
  | callConfused {H e x o f ys is t} : C N f H (ys.map (Env.arg e)) .confused →
      Code P C fn N H e (.vdecl x o (.call f ys) :: is) t .confused
  | callMore {H e x o f ys is t} : C N f H (ys.map (Env.arg e)) .more →
      Code P C fn N H e (.vdecl x o (.call f ys) :: is) t .more
  | call {H e x f ys is t H' v r} {o : IsObj} {M} : C M f H (ys.map (Env.arg e)) (.ok H' v) →
      (isPtr v = true → o = true) → Code P C fn N H' (upd e x v) is t r →
      Code P C fn (M + N) H e (.vdecl x o (.call f ys) :: is) t r
  | callMistyped {H e x f ys is t H' v} : C N f H (ys.map (Env.arg e)) (.ok H' v) →
      isPtr v = true → Code P C fn N H e (.vdecl x false (.call f ys) :: is) t .confused
  | apply {H e x y ys is t H' v r} {o : IsObj} :
      P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v →
      (isPtr v = true → o = true) → Code P C fn N H' (upd e x v) is t r →
      Code P C fn N H e (.vdecl x o (.ap y ys) :: is) t r
  | applyDangling {H e x o y ys is t a} : From H ((Arg.var y :: ys).map (Env.arg e)) a → H a = none →
      Code P C fn 0 H e (.vdecl x o (.ap y ys) :: is) t .bad
  | applyMistyped {H e x y ys is t H' v} : P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v →
      isPtr v = true → Code P C fn 0 H e (.vdecl x false (.ap y ys) :: is) t .confused
  /-- An object where the IR's type says a number. -/
  | mistyped {H e x ex is t H' v} : Eval P H e ex (.ok H' v) → isPtr v = true →
      Code P C fn 0 H e (.vdecl x false ex :: is) t .confused
  -- the other instructions
  | jdecl {H e j ps b is t r} : Code P C fn N H e is t r →
      Code P C fn N H e (.jdecl j ps b :: is) t r
  | set {H e x i y is t a c r} : e x = .ptr a → H a = some c → c.count = 1 → i < c.fields.length →
      Code P C fn N (H.set a (some { c with fields := c.fields.set i (Env.arg e y) })) e is t r →
      Code P C fn N H e (.set x i y :: is) t r
  | setBad {H e x i y is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Code P C fn 0 H e (.set x i y :: is) t .bad
  | setConfused {H e x i y is t} : (∀ a c, e x = .ptr a → H a = some c → c.fields.length ≤ i) →
      Code P C fn 0 H e (.set x i y :: is) t .confused
  | setTag {H e x k is t a c r} : e x = .ptr a → H a = some c → c.count = 1 →
      Code P C fn N (H.set a (some { c with tag := (k, c.tag.2) })) e is t r →
      Code P C fn N H e (.setTag x k :: is) t r
  | setTagBad {H e x k is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Code P C fn 0 H e (.setTag x k :: is) t .bad
  /-- A number, which has no tag to write. -/
  | setTagImm {H e x k is t n} : e x = .imm n → Code P C fn 0 H e (.setTag x k :: is) t .confused
  /-- (What it leaves at a place that has a byte in common with its own is any number.) -/
  | sset {H e x k y is t a c n w r} : e x = .ptr a → H a = some c → c.count = 1 → e y = .imm n → Wrote c.nums k n w →
      Code P C fn N (H.set a (some { c with nums := w })) e is t r →
      Code P C fn N H e (.sset x k y :: is) t r
  | ssetBad {H e x k y is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Code P C fn 0 H e (.sset x k y :: is) t .bad
  | ssetConfused {H e x k y is t a} : e y = .ptr a → Code P C fn 0 H e (.sset x k y :: is) t .confused
  | ssetImm {H e x k y is t n} : e x = .imm n → Code P C fn 0 H e (.sset x k y :: is) t .confused
  | incImm {H e x n is t m r} : e x = .imm m → Code P C fn N H e is t r →
      Code P C fn N H e (.inc x n :: is) t r
  | incPers {H e x n is t a c r} : e x = .ptr a → H a = some c → c.count = 0 →
      Code P C fn N H e is t r → Code P C fn N H e (.inc x n :: is) t r
  | inc {H e x n is t a c r} : e x = .ptr a → H a = some c → c.count ≠ 0 →
      Code P C fn N (H.set a (some { c with count := c.count + n })) e is t r →
      Code P C fn N H e (.inc x n :: is) t r
  | incBad {H e x n is t a} : e x = .ptr a → H a = none →
      Code P C fn 0 H e (.inc x n :: is) t .bad
  | dec {H e x n is t H' r} : Drop H (List.replicate n (e x)) (some H') →
      Code P C fn N H' e is t r → Code P C fn N H e (.dec x n :: is) t r
  | decBad {H e x n is t} : Drop H (List.replicate n (e x)) none →
      Code P C fn 0 H e (.dec x n :: is) t .bad
  | delImm {H e x is t m r} : e x = .imm m → Code P C fn N H e is t r →
      Code P C fn N H e (.del x :: is) t r
  | del {H e x is t a c r} : e x = .ptr a → H a = some c → c.count = 1 →
      Code P C fn N (H.set a none) e is t r → Code P C fn N H e (.del x :: is) t r
  | delBad {H e x is t a} : e x = .ptr a → (∀ c, H a = some c → c.count ≠ 1) →
      Code P C fn 0 H e (.del x :: is) t .bad
  -- ends
  | ret {H e a} : (isPtr (Env.arg e a) = true → fn.sig.ret = true) →
      Code P C fn 0 H e [] (.ret a) (.ok H (Env.arg e a))
  | retConfused {H e a} : isPtr (Env.arg e a) = true → fn.sig.ret = false →
      Code P C fn 0 H e [] (.ret a) .confused
  | unreachable {H e} : Code P C fn 0 H e [] .unreachable .confused
  | jmp {H e j ys b r} : (blocksB fn.body).find? (·.j == j) = some b →
      b.params.length = ys.length →
      Code P C fn N H (bindAll e b.params (ys.map (Env.arg e))) b.body.is b.body.tm r →
      Code P C fn (N + 1) H e [] (.jmp j ys) r
  /-- A join point that is not there, or one with more or fewer parameters. -/
  | lost {H e j ys} : (∀ b, (blocksB fn.body).find? (·.j == j) = some b → b.params.length ≠ ys.length) →
      Code P C fn 0 H e [] (.jmp j ys) .confused
  | caseBad {H e x as a} : e x = .ptr a → H a = none → Code P C fn 0 H e [] (.case x as) .bad
  | caseCtor {H e x as p k b r} : tagOf H (e x) = some (k, p) → pick k.1 as = some (.ctor k p b) →
      Code P C fn N H e b.is b.tm r → Code P C fn N H e [] (.case x as) r
  | caseDefault {H e x as t p b r} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.default b) →
      Code P C fn N H e b.is b.tm r → Code P C fn N H e [] (.case x as) r
  /-- No alternative for the tag. -/
  | caseNone {H e x as t p} : tagOf H (e x) = some (t, p) → pick t.1 as = none →
      Code P C fn 0 H e [] (.case x as) .confused
  /-- An alternative for another kind of value than its type says. -/
  | caseKind {H e x as t p k q b} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.ctor k q b) →
      (t, p) ≠ (k, q) → Code P C fn 0 H e [] (.case x as) .confused


theorem Run.code {P : Prog} {n c r} (h : Run P n c r) : ∀ {g H e is t}, c = .code g H e is t → Code P (Calls P) g n H e is t r := by
  induction h <;> intro g H e is t hc <;> cases hc
  case stop => exact .stop
  case bad h => exact .bad h
  case confused h => exact .confused h
  case bind h1 h2 _ ih => exact .bind h1 h2 (ih rfl)
  case callBad h _ => exact .callBad h
  case callConfused h _ => exact .callConfused h
  case callMore h _ => exact .callMore h
  case call h1 h2 _ _ ih => exact .call h1 h2 (ih rfl)
  case callMistyped h1 h2 _ => exact .callMistyped h1 h2
  case apply h1 h2 _ ih => exact .apply h1 h2 (ih rfl)
  case applyDangling h1 h2 => exact .applyDangling h1 h2
  case applyMistyped h1 h2 => exact .applyMistyped h1 h2
  case mistyped h1 h2 => exact .mistyped h1 h2
  case jdecl _ ih => exact .jdecl (ih rfl)
  case set h1 h2 h3 h4 _ ih => exact .set h1 h2 h3 h4 (ih rfl)
  case setBad h1 h2 => exact .setBad h1 h2
  case setConfused h1 => exact .setConfused h1
  case setTag h1 h2 h3 _ ih => exact .setTag h1 h2 h3 (ih rfl)
  case setTagBad h1 h2 => exact .setTagBad h1 h2
  case setTagImm h1 => exact .setTagImm h1
  case sset h1 h2 h3 h4 h5 _ ih => exact .sset h1 h2 h3 h4 h5 (ih rfl)
  case ssetBad h1 h2 => exact .ssetBad h1 h2
  case ssetConfused h1 => exact .ssetConfused h1
  case ssetImm h1 => exact .ssetImm h1
  case incImm h1 _ ih => exact .incImm h1 (ih rfl)
  case incPers h1 h2 h3 _ ih => exact .incPers h1 h2 h3 (ih rfl)
  case inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 (ih rfl)
  case incBad h1 h2 => exact .incBad h1 h2
  case dec h1 _ ih => exact .dec h1 (ih rfl)
  case decBad h1 => exact .decBad h1
  case delImm h1 _ ih => exact .delImm h1 (ih rfl)
  case del h1 h2 h3 _ ih => exact .del h1 h2 h3 (ih rfl)
  case delBad h1 h2 => exact .delBad h1 h2
  case ret h1 => exact .ret h1
  case retConfused h1 h2 => exact .retConfused h1 h2
  case unreachable => exact .unreachable
  case jmp h1 h2 _ ih => exact .jmp h1 h2 (ih rfl)
  case lost h1 => exact .lost h1
  case caseBad h1 h2 => exact .caseBad h1 h2
  case caseCtor h1 h2 _ ih => exact .caseCtor h1 h2 (ih rfl)
  case caseDefault h1 h2 _ ih => exact .caseDefault h1 h2 (ih rfl)
  case caseNone h1 h2 => exact .caseNone h1 h2
  case caseKind h1 h2 h3 => exact .caseKind h1 h2 h3

/-- Code whose calls do what they do in the program is a run of it. -/
theorem Code.run {P : Prog} {g n H e is t r} (h : Code P (Calls P) g n H e is t r) : Run P n (.code g H e is t) r := by
  induction h with
  | stop => exact .stop
  | bad h => exact .bad h
  | confused h => exact .confused h
  | bind h1 h2 _ ih => exact .bind h1 h2 ih
  | callBad h => exact .callBad h
  | callConfused h => exact .callConfused h
  | callMore h => exact .callMore h
  | call h1 h2 _ ih => exact .call h1 h2 ih
  | callMistyped h1 h2 => exact .callMistyped h1 h2
  | apply h1 h2 _ ih => exact .apply h1 h2 ih
  | applyDangling h1 h2 => exact .applyDangling h1 h2
  | applyMistyped h1 h2 => exact .applyMistyped h1 h2
  | mistyped h1 h2 => exact .mistyped h1 h2
  | jdecl _ ih => exact .jdecl ih
  | set h1 h2 h3 h4 _ ih => exact .set h1 h2 h3 h4 ih
  | setBad h1 h2 => exact .setBad h1 h2
  | setConfused h1 => exact .setConfused h1
  | setTag h1 h2 h3 _ ih => exact .setTag h1 h2 h3 ih
  | setTagBad h1 h2 => exact .setTagBad h1 h2
  | setTagImm h1 => exact .setTagImm h1
  | sset h1 h2 h3 h4 h5 _ ih => exact .sset h1 h2 h3 h4 h5 ih
  | ssetBad h1 h2 => exact .ssetBad h1 h2
  | ssetConfused h1 => exact .ssetConfused h1
  | ssetImm h1 => exact .ssetImm h1
  | incImm h1 _ ih => exact .incImm h1 ih
  | incPers h1 h2 h3 _ ih => exact .incPers h1 h2 h3 ih
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 ih
  | incBad h1 h2 => exact .incBad h1 h2
  | dec h1 _ ih => exact .dec h1 ih
  | decBad h1 => exact .decBad h1
  | delImm h1 _ ih => exact .delImm h1 ih
  | del h1 h2 h3 _ ih => exact .del h1 h2 h3 ih
  | delBad h1 h2 => exact .delBad h1 h2
  | ret h1 => exact .ret h1
  | retConfused h1 h2 => exact .retConfused h1 h2
  | unreachable => exact .unreachable
  | jmp h1 h2 _ ih => exact .jmp h1 h2 ih
  | lost h1 => exact .lost h1
  | caseBad h1 h2 => exact .caseBad h1 h2
  | caseCtor h1 h2 _ ih => exact .caseCtor h1 h2 ih
  | caseDefault h1 h2 _ ih => exact .caseDefault h1 h2 ih
  | caseNone h1 h2 => exact .caseNone h1 h2
  | caseKind h1 h2 h3 => exact .caseKind h1 h2 h3

end Own
