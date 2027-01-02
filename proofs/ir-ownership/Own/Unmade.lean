import Own.Steps
import Own.More
import Own.Forget
import Own.InlineRel
import Own.TakeOk
import Own.Order

/-! # Closures that needn't be made: the check, and runs in which a closure's application enters its function

`let c := pap h xs`, where on each way the code uses `c` exactly once: it applies `c` to all that it lacks, releases it, or gives it to a function that does
only that. Then no closure is made: in the place of the use stands a call of `h` with `xs` before the other arguments, or a release of each of `xs`, or a call
of a copy of that function that has `xs` for parameters in the closure's place. Both codes are read side by side; at most one such closure waits at a time. -/

namespace Own

/-- A closure that isn't made: the variable that has it in the old code, its function, and the variables that have in the new code what it holds. -/
structure Clo where
  c : Nat
  h : String
  xs : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- `copy` is `g`, which has for its parameter `k` a closure of `h` with `m` values, with these values for parameters instead. -/
structure Spec where
  g : String
  k : Nat
  h : String
  m : Nat
  copy : String
  deriving DecidableEq, Repr, Inhabited

/-- What is compared. `out`: the variables that the two codes don't have in common: those whose closures aren't made, and in a copy its new parameters. Nothing else in the
code names them. `waits`: the join points that are entered while a closure waits, with which. `specs`: every copy that there is. `lens`: how many arguments a function takes. -/
structure Unm where
  old : Fn
  new : Fn
  out : List Nat
  waits : List (Nat × Clo)
  specs : List Spec
  lens : String → Nat

namespace Unm

def quiet (c : Unm) (ys : List Nat) : Bool := ys.all fun y => !c.out.contains y

/-- Whether `f` is none of the copies. -/
def known (c : Unm) (f : String) : Bool := c.specs.all fun s => s.copy != f

def calls : Instr → Option String
  | .vdecl _ _ (.call f _) => some f
  | _ => none

/-- Whether `x` is neither the closure's variable nor one of those that have what it holds. -/
def apart (q : Clo) (x : Nat) : Bool := x != q.c && !q.xs.contains x

/-- Whether an instruction that stays names nothing that the other code doesn't have, calls no copy by its name, and leaves alone what waits. -/
def stays (c : Unm) (on : Option Clo) (i : Instr) : Bool :=
  c.quiet i.vars && (calls i).all c.known && on.all fun q => i.binds.all (apart q)

/-- The closure that an instruction makes, if the new code doesn't. -/
def makes (c : Unm) : Instr → Option Clo
  | .vdecl x true (.pap h ys) =>
    let xs := ys.flatMap argVar
    if c.out.contains x && decide (ys = xs.map .var) && c.quiet xs then some ⟨x, h, xs⟩ else none
  | _ => none

/-- The arguments before the variable `x`, and those behind it. -/
def around (x : Nat) : List Arg → Option (List Arg × List Arg)
  | [] => none
  | y :: ys => if y = .var x then some ([], ys) else (around x ys).map fun (a, b) => (y :: a, b)

/-- What stands in the new code for the use of closure `q`. (Lean's runtime releases what a closure holds from the last on.) -/
def use (c : Unm) (q : Clo) : Instr → Option (List Instr)
  | .dec x 1 => if x = q.c then some (q.xs.reverse.map (.dec · 1)) else none
  | .vdecl y o (.ap f ys) =>
    if f = q.c && c.quiet (ys.flatMap argVar) && c.known q.h && decide (c.lens q.h = q.xs.length + ys.length)
    then some [.vdecl y o (.call q.h (q.xs.map .var ++ ys))] else none
  | .vdecl y o (.call g ys) => match around q.c ys with
    | some (a, b) => match c.specs.find? fun s => s.g == g && s.k == a.length && s.h == q.h && s.m == q.xs.length with
      | some s => if c.quiet ((a ++ b).flatMap argVar) then some [.vdecl y o (.call s.copy (a ++ q.xs.map .var ++ b))] else none
      | none => none
    | none => none
  | _ => none

/-- Whether an instruction is the same in both. (A join point's code is compared by itself.) -/
def same : Instr → Instr → Bool
  | .vdecl x o e, .vdecl x' o' e' => decide (x = x') && decide (o = o') && decide (e = e')
  | .jdecl j ps _, .jdecl j' ps' _ => decide (j = j') && decide (ps = ps')
  | .set x i y, .set x' i' y' => decide (x = x') && decide (i = i') && decide (y = y')
  | .setTag x k, .setTag x' k' => decide (x = x') && decide (k = k')
  | .sset x k y, .sset x' k' y' => decide (x = x') && decide (k = k') && decide (y = y')
  | .inc x n, .inc x' n' => decide (x = x') && decide (n = n')
  | .dec x n, .dec x' n' => decide (x = x') && decide (n = n')
  | .del x, .del x' => decide (x = x')
  | _, _ => false

/-- What's left of `js` behind `ks`, if it begins so. (`ks`: what stands for a use; there's no join point's code in it.) -/
def behind : List Instr → List Instr → Option (List Instr)
  | [], js => some js
  | k :: ks, j :: js => if same k j then behind ks js else none
  | _ :: _, [] => none

/-- Whether the two codes end alike. `f`: what compares the alternatives' codes. -/
def ends (c : Unm) (f : Body → Body → Bool) (on : Option Clo) : Term → Term → Bool
  | .ret a, .ret a' => on.isNone && decide (a = a') && c.quiet (argVar a)
  | .jmp j ys, .jmp j' ys' => decide (j = j') && decide (ys = ys') && c.quiet (ys.flatMap argVar) && decide (lookup j c.waits = on)
  | .case x as, .case x' as' => decide (x = x') && c.quiet [x] && Inl.tiedA f as as'
  | .unreachable, .unreachable => true
  | _, _ => false

/-- Whether the new code `js; u` does what the old one's `is; t` does, where closure `on` waits. -/
def walk (c : Unm) : Nat → Option Clo → List Instr → Term → List Instr → Term → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, on, [], t, js, u => js.isEmpty && c.ends (fun b b' => walk c n on b.is b.tm b'.is b'.tm) on t u
  | n + 1, on, i :: is, t, js, u =>
    match on.bind fun q => c.use q i with
    | some ks => (behind ks js).any fun js => walk c n none is t js u
    | none => match (if on.isNone then c.makes i else none) with
      | some q => walk c n (some q) is t js u
      | none => match js with
        | j :: js => c.stays on i && same i j && walk c n on is t js u
        | [] => false

/-- Whether the join points are the same ones, each with the same code, and none binds what waits there. -/
def blocksOk (c : Unm) (n : Nat) : List Block → List Block → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => decide (b.j = b'.j) && decide (b.params = b'.params) && ((lookup b.j c.waits).all fun q => b.params.all fun p => apart q p.x) &&
    c.walk n (lookup b.j c.waits) b.body.is b.body.tm b'.body.is b'.body.tm && blocksOk c n bs bs'
  | _, _ => false

/-- Whether the new function does what the old one does, with the same parameters. -/
def ok (c : Unm) (n : Nat) : Bool :=
  decide (c.new.sig = c.old.sig) && c.blocksOk n (blocksB c.old.body) (blocksB c.new.body) &&
  c.walk n none c.old.body.is c.old.body.tm c.new.body.is c.new.body.tm

/-- Whether it does what the old one does where that's given closure `q` for its parameter `k`, and this what the closure holds. -/
def okCopy (c : Unm) (n : Nat) (k : Nat) (q : Clo) : Bool :=
  match c.old.sig.params.drop k with
  | [] => false
  | p :: post =>
    let pre := c.old.sig.params.take k
    let mid := (c.new.sig.params.drop k).take q.xs.length
    decide (c.new.sig.params = pre ++ mid ++ post) && decide (c.new.sig.ret = c.old.sig.ret) && decide (mid.map (·.x) = q.xs) && decide (q.xs.Nodup) && mid.all (·.obj) &&
    decide (p.x = q.c) && p.obj && ((q.c :: q.xs).all fun x => c.out.contains x) && ((pre ++ post).all fun r => apart q r.x) &&
    c.blocksOk n (blocksB c.old.body) (blocksB c.new.body) && c.walk n (some q) c.old.body.is c.old.body.tm c.new.body.is c.new.body.tm

end Unm

/-! ## Runs in which a closure's application enters its function -/

/-- The cell of a closure of `h` that holds `vs`, and that nobody else has. -/
def World.closure (w : World) (h : String) (vs : List V) : Cell := ⟨1, (245, 0), vs, w.lit h⟩

/-- **A run that enters what it applies:** as `Run` where that doesn't go bad, but that applying a closure which nobody else has, to all that it lacks, can also be
what the runtime does then: the closure goes, and its function is called with what it held and the arguments. So the function's steps count, too. -/
inductive RunA (P : Prog) : Nat → Conf → Out → Prop where
  | stop {c} : RunA P 0 c .more
  | fn {f H vs g r N} : P.fns f = some g → g.sig.params.length = vs.length → argsOk (P.sig f).params vs = true →
      RunA P N (.code g H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm) r → RunA P (N + 1) (.call f H vs) r
  | misgiven {f H vs} : argsOk (P.sig f).params vs = false → RunA P 0 (.call f H vs) .confused
  | miscounted {f H vs} : (P.sig f).params.length ≠ vs.length → RunA P 0 (.call f H vs) .confused
  | extern {f H vs H' v} : P.fns f = none → argsOk (P.sig f).params vs = true → (P.sig f).params.length = vs.length → HeldIn H (heldV (P.sig f).params vs) →
      P.extern f H vs H' v → RunA P 0 (.call f H vs) (.ok H' v)
  | goes {g H e i H1 e1 is t r m n} : Onwards P (fun n f H vs r => RunA P n (.call f H vs) r) m H e i H1 e1 → RunA P n (.code g H1 e1 is t) r →
      RunA P (m + n) (.code g H e (i :: is) t) r
  | halts {g H e i is t r n} : Halts P (fun n f H vs r => RunA P n (.call f H vs) r) n H e i r → RunA P n (.code g H e (i :: is) t) r
  | applied {g H e x y ys is t a h ws H' v r m n} {o : IsObj} : e y = .ptr a → H a = some (P.closure h ws) → (P.sig h).params.length = ws.length + ys.length →
      RunA P m (.call h (H.set a none) (ws ++ ys.map (Env.arg e))) (.ok H' v) → (isPtr v = true → o = true) → RunA P n (.code g H' (upd e x v) is t) r →
      RunA P (m + n) (.code g H e (.vdecl x o (.ap y ys) :: is) t) r
  | appliedHalts {g H e x y ys is t a h ws r n} {o : IsObj} : e y = .ptr a → H a = some (P.closure h ws) → (P.sig h).params.length = ws.length + ys.length →
      RunA P n (.call h (H.set a none) (ws ++ ys.map (Env.arg e))) r → (∀ H' v, r ≠ .ok H' v) → RunA P n (.code g H e (.vdecl x o (.ap y ys) :: is) t) r
  | appliedMistyped {g H e x y ys is t a h ws H' v n} : e y = .ptr a → H a = some (P.closure h ws) → (P.sig h).params.length = ws.length + ys.length →
      RunA P n (.call h (H.set a none) (ws ++ ys.map (Env.arg e))) (.ok H' v) → isPtr v = true → RunA P n (.code g H e (.vdecl x false (.ap y ys) :: is) t) .confused
  | ret {g H e a} : (isPtr (Env.arg e a) = true → g.sig.ret = true) → RunA P 0 (.code g H e [] (.ret a)) (.ok H (Env.arg e a))
  | retConfused {g H e a} : isPtr (Env.arg e a) = true → g.sig.ret = false → RunA P 0 (.code g H e [] (.ret a)) .confused
  | unreachable {g H e} : RunA P 0 (.code g H e [] .unreachable) .confused
  | jmp {g H e j ys b r n} : (blocksB g.body).find? (·.j == j) = some b → b.params.length = ys.length →
      RunA P n (.code g H (bindAll e b.params (ys.map (Env.arg e))) b.body.is b.body.tm) r → RunA P (n + 1) (.code g H e [] (.jmp j ys)) r
  | lost {g H e j ys} : (∀ b, (blocksB g.body).find? (·.j == j) = some b → b.params.length ≠ ys.length) → RunA P 0 (.code g H e [] (.jmp j ys)) .confused
  | caseCtor {g H e x as p k b r n} : tagOf H (e x) = some (k, p) → pick k.1 as = some (.ctor k p b) →
      RunA P n (.code g H e b.is b.tm) r → RunA P n (.code g H e [] (.case x as)) r
  | caseDefault {g H e x as t p b r n} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.default b) →
      RunA P n (.code g H e b.is b.tm) r → RunA P n (.code g H e [] (.case x as)) r
  | caseNone {g H e x as t p} : tagOf H (e x) = some (t, p) → pick t.1 as = none → RunA P 0 (.code g H e [] (.case x as)) .confused
  | caseKind {g H e x as t p k q b} : tagOf H (e x) = some (t, p) → pick t.1 as = some (.ctor k q b) → (t, p) ≠ (k, q) →
      RunA P 0 (.code g H e [] (.case x as)) .confused

/-- **What applying a closure does** (`lean_apply_…` of Lean's runtime), of one that nobody else has, to all that it lacks: what its function does, called with what it
held and the arguments, the closure gone. -/
structure Applies (P : Prog) : Prop where
  enters : ∀ {H a h ws vs n H' v}, H a = some (P.closure h ws) → (P.sig h).params.length = ws.length + vs.length →
    Run P n (.call h (H.set a none) (ws ++ vs)) (.ok H' v) → P.apply H (.ptr a :: vs) H' v

/-- Every plain run is one of those. -/
theorem Run.enters {P : Prog} {n c r} (h : Run P n c r) (hb : r ≠ .bad) : RunA P n c r := by
  have goes : ∀ {g H e i H1 e1 is t r n}, Onwards P (fun n f H vs r => RunA P n (.call f H vs) r) 0 H e i H1 e1 → RunA P n (.code g H1 e1 is t) r →
      RunA P n (.code g H e (i :: is) t) r := fun h1 h2 => by have := RunA.goes h1 h2; rwa [Nat.zero_add] at this
  induction h with
  | stop => exact .stop
  | dangling | unheld | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad | caseBad => exact absurd rfl hb
  | fn h1 h2 h3 _ ih => exact .fn h1 h2 h3 (ih hb)
  | misgiven h1 => exact .misgiven h1
  | miscounted h1 => exact .miscounted h1
  | extern h1 h2 h3 h4 h5 => exact .extern h1 h2 h3 h4 h5
  | confused h1 => exact .halts (.confused h1)
  | bind h1 h2 _ ih => exact goes (.bind h1 h2) (ih hb)
  | callConfused _ ih => exact .halts (.callConfused (ih (by simp)))
  | callMore _ ih => exact .halts (.callMore (ih (by simp)))
  | call _ h2 _ ih1 ih2 => exact .goes (.call (ih1 (by simp)) h2) (ih2 hb)
  | callMistyped _ h2 ih => exact .halts (.callMistyped (ih (by simp)) h2)
  | apply h1 h2 _ ih => exact goes (.apply h1 h2) (ih hb)
  | applyMistyped h1 h2 => exact .halts (.applyMistyped h1 h2)
  | mistyped h1 h2 => exact .halts (.mistyped h1 h2)
  | jdecl _ ih => exact goes .jdecl (ih hb)
  | set h1 h2 h3 h4 _ ih => exact goes (.set h1 h2 h3 h4) (ih hb)
  | setConfused h1 => exact .halts (.setConfused h1)
  | setTag h1 h2 h3 _ ih => exact goes (.setTag h1 h2 h3) (ih hb)
  | setTagImm h1 => exact .halts (.setTagImm h1)
  | sset h1 h2 h3 h4 h5 _ ih => exact goes (.sset h1 h2 h3 h4 h5) (ih hb)
  | ssetConfused h1 => exact .halts (.ssetConfused h1)
  | ssetImm h1 => exact .halts (.ssetImm h1)
  | incImm h1 _ ih => exact goes (.incImm h1) (ih hb)
  | incPers h1 h2 h3 _ ih => exact goes (.incPers h1 h2 h3) (ih hb)
  | inc h1 h2 h3 _ ih => exact goes (.inc h1 h2 h3) (ih hb)
  | dec h1 _ ih => exact goes (.dec h1) (ih hb)
  | delImm h1 _ ih => exact goes (.delImm h1) (ih hb)
  | del h1 h2 h3 _ ih => exact goes (.del h1 h2 h3) (ih hb)
  | ret h1 => exact .ret h1
  | retConfused h1 h2 => exact .retConfused h1 h2
  | unreachable => exact .unreachable
  | jmp h1 h2 _ ih => exact .jmp h1 h2 (ih hb)
  | lost h1 => exact .lost h1
  | caseCtor h1 h2 _ ih => exact .caseCtor h1 h2 (ih hb)
  | caseDefault h1 h2 _ ih => exact .caseDefault h1 h2 (ih hb)
  | caseNone h1 h2 => exact .caseNone h1 h2
  | caseKind h1 h2 h3 => exact .caseKind h1 h2 h3

/-- How much code a run has before it: a call none. -/
noncomputable def Conf.size : Conf → Nat
  | .call .. => 0
  | .code _ _ _ is t => 1 + sizeOf is + sizeOf t

theorem RunA.plain' {P : Prog} (hA : Applies P) {n} (hn : ∀ m, m < n → ∀ {c H' v}, RunA P m c (.ok H' v) → ∃ m, Run P m c (.ok H' v)) :
    ∀ {k c H' v}, c.size ≤ k → RunA P n c (.ok H' v) → ∃ m, Run P m c (.ok H' v) := by
  intro k
  induction k with
  | zero =>
    intro c H' v hk h
    cases c with
    | code => simp only [Conf.size] at hk; omega
    | call => cases h with
      | fn h1 h2 h3 h4 => obtain ⟨m, h5⟩ := hn _ (Nat.lt_succ_self _) h4; exact ⟨_, .fn h1 h2 h3 h5⟩
      | extern h1 h2 h3 h4 h5 => exact ⟨_, .extern h1 h2 h3 h4 h5⟩
  | succ k ih =>
    intro c H' v hk h
    have call : ∀ {m f H vs H' v}, m ≤ n → RunA P m (.call f H vs) (.ok H' v) → ∃ m, Run P m (.call f H vs) (.ok H' v) := fun hm h0 => by
      rcases Nat.lt_or_eq_of_le hm with h1 | h1
      · exact hn _ h1 h0
      · subst h1; exact ih (Nat.zero_le _) h0
    have rest : ∀ {m g H e is t H' v}, m ≤ n → 1 + sizeOf is + sizeOf t ≤ k → RunA P m (.code g H e is t) (.ok H' v) → ∃ m, Run P m (.code g H e is t) (.ok H' v) := fun hm hs h0 => by
      rcases Nat.lt_or_eq_of_le hm with h1 | h1
      · exact hn _ h1 h0
      · subst h1; exact ih hs h0
    cases h with
    | fn h1 h2 h3 h4 => obtain ⟨m, h5⟩ := hn _ (Nat.lt_succ_self _) h4; exact ⟨_, .fn h1 h2 h3 h5⟩
    | extern h1 h2 h3 h4 h5 => exact ⟨_, .extern h1 h2 h3 h4 h5⟩
    | goes h1 h2 =>
      simp only [Conf.size, List.cons.sizeOf_spec] at hk
      obtain ⟨m, h3⟩ := rest (Nat.le_add_left ..) (by omega) h2
      cases h1 with
      | call h4 h5 => obtain ⟨k, h6⟩ := call (Nat.le_add_right ..) h4; exact ⟨_, .call h6 h5 h3⟩
      | bind h4 h5 => exact ⟨_, .bind h4 h5 h3⟩
      | apply h4 h5 => exact ⟨_, .apply h4 h5 h3⟩
      | jdecl => exact ⟨_, .jdecl h3⟩
      | set h4 h5 h6 h7 => exact ⟨_, .set h4 h5 h6 h7 h3⟩
      | setTag h4 h5 h6 => exact ⟨_, .setTag h4 h5 h6 h3⟩
      | sset h4 h5 h6 h7 h8 => exact ⟨_, .sset h4 h5 h6 h7 h8 h3⟩
      | incImm h4 => exact ⟨_, .incImm h4 h3⟩
      | incPers h4 h5 h6 => exact ⟨_, .incPers h4 h5 h6 h3⟩
      | inc h4 h5 h6 => exact ⟨_, .inc h4 h5 h6 h3⟩
      | dec h4 => exact ⟨_, .dec h4 h3⟩
      | delImm h4 => exact ⟨_, .delImm h4 h3⟩
      | del h4 h5 h6 => exact ⟨_, .del h4 h5 h6 h3⟩
    | halts h1 => cases h1
    | applied h1 h2 h3 h4 h5 h6 =>
      simp only [Conf.size, List.cons.sizeOf_spec] at hk
      obtain ⟨m, h7⟩ := call (Nat.le_add_right ..) h4
      obtain ⟨k, h8⟩ := rest (Nat.le_add_left ..) (by omega) h6
      refine ⟨_, .apply ?_ h5 h8⟩
      have := hA.enters h2 (by simpa using h3) h7
      simpa only [List.map_cons, Env.arg, h1] using this
    | appliedHalts _ _ _ _ h5 => exact absurd rfl (h5 _ _)
    | ret h1 => exact ⟨_, .ret h1⟩
    | jmp h1 h2 h3 => obtain ⟨m, h4⟩ := hn _ (Nat.lt_succ_self _) h3; exact ⟨_, .jmp h1 h2 h4⟩
    | @caseCtor _ _ _ _ as p k b _ _ h1 h2 h3 =>
      have h5 := Alt.size_ctor (pick_ctor h2).2; have h6 := Body.size b
      simp only [Conf.size, Term.case.sizeOf_spec] at hk
      obtain ⟨m, h4⟩ := rest (Nat.le_refl _) (by omega) h3; exact ⟨_, .caseCtor h1 h2 h4⟩
    | @caseDefault _ _ _ _ as t p b _ _ h1 h2 h3 =>
      have h5 := Alt.size_default (pick_default h2); have h6 := Body.size b
      simp only [Conf.size, Term.case.sizeOf_spec] at hk
      obtain ⟨m, h4⟩ := rest (Nat.le_refl _) (by omega) h3; exact ⟨_, .caseDefault h1 h2 h4⟩

/-- And where one comes to its end, a plain run does, with the same result. -/
theorem RunA.plain {P : Prog} (hA : Applies P) : ∀ {n c H' v}, RunA P n c (.ok H' v) → ∃ m, Run P m c (.ok H' v) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => exact fun h => RunA.plain' hA (fun m hm {c H' v} h => ih m hm h) (Nat.le_refl _) h

/-! ## More objects beside -/

/-- A heap of one object. -/
def one (a : Nat) (c : Cell) : Heap := fun b => if b = a then some c else none

section
variable {P Q : Prog} {H H1 : Heap} {e e' e1 : Env} {i : Instr} {r : Out} {a : Nat} {x : Cell}

theorem one_above {B} (h : B ≤ a) : Above B (one a x) := fun b hb => by simp only [one]; rw [ite_eq_right (by omega)]
theorem one_bounded : Bounded (one a x) := ⟨a + 1, fun b hb => by simp only [one]; rw [ite_eq_right (by omega)]⟩
theorem and_one (h : H a = none) : H.and (one a x) = H.set a (some x) := by
  funext b; by_cases e : b = a
  · subst e; simp [Heap.and, h, one]
  · simp only [Heap.and, Heap.set, one, e, ite_false]; cases H b <;> rfl
theorem and_one_at (h : H a = none) : (H.and (one a x)) a = some x := by rw [and_one h]; simp
theorem and_one_gone (h : H a = none) : (H.and (one a x)).set a none = H := by
  rw [and_one h]; funext b; by_cases e : b = a
  · subst e; simp [h]
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]

theorem Drop.append {vs s} (h : Drop H vs s) : ∀ {H1 ws s'}, s = some H1 → Drop H1 ws s' → Drop H (vs ++ ws) s' := by
  induction h with
  | nil => intro H1 ws s' e h; cases e; exact h
  | imm _ ih => intro H1 ws s' e h; exact .imm (ih e h)
  | dead _ => intro H1 ws s' e; cases e
  | pers h1 h2 _ ih => intro H1 ws s' e h; exact .pers h1 h2 (ih e h)
  | dec h1 h2 _ ih => intro H1 ws s' e h; exact .dec h1 h2 (ih e h)
  | free h1 h2 _ ih => intro H1 ws s' e h; exact .free h1 h2 (by have := ih e h; rwa [List.append_assoc] at this)

/-- An instruction does the same where there are more objects. -/
theorem Onwards.more (hw : Wide P.toWorld) {m} (h : Onwards P (Calls P) m H e i H1 e1) (hB : Bounded H) :
    Bounded H1 ∧ ∃ B, ∀ E, Above B E → Onwards P (Calls P) m (H.and E) e i (H1.and E) e1 := by
  have at0 : ∀ {X : Heap → Prop}, (∀ E, X E) → ∃ B, ∀ E, Above B E → X E := fun h => ⟨0, fun E _ => h E⟩
  cases h with
  | bind h1 h2 => exact ⟨h1.bounded hB rfl, far1 (eval_more h1 (by simp)) fun _ h => .bind h h2⟩
  | call h1 h2 => obtain ⟨h3, h4⟩ := Own.more hw h1 (by simp) hB; exact ⟨h3 _ _ rfl, far1 h4 fun _ h => .call h h2⟩
  | apply h1 h2 => obtain ⟨h3, h4⟩ := hw.apply h1 hB; exact ⟨h3, far1 h4 fun _ h => .apply h h2⟩
  | jdecl => exact ⟨hB, at0 fun _ => .jdecl⟩
  | set h1 h2 h3 h4 => exact ⟨hB.set _ _, at0 fun _ => by rw [Heap.and_set]; exact .set h1 (Heap.and_some h2) h3 h4⟩
  | setTag h1 h2 h3 => exact ⟨hB.set _ _, at0 fun _ => by rw [Heap.and_set]; exact .setTag h1 (Heap.and_some h2) h3⟩
  | sset h1 h2 h3 h4 h5 => exact ⟨hB.set _ _, at0 fun _ => by rw [Heap.and_set]; exact .sset h1 (Heap.and_some h2) h3 h4 h5⟩
  | incImm h1 => exact ⟨hB, at0 fun _ => .incImm h1⟩
  | incPers h1 h2 h3 => exact ⟨hB, at0 fun _ => .incPers h1 (Heap.and_some h2) h3⟩
  | inc h1 h2 h3 => exact ⟨hB.set _ _, at0 fun _ => by rw [Heap.and_set]; exact .inc h1 (Heap.and_some h2) h3⟩
  | dec h1 => exact ⟨hB.of_sub (h1.sub rfl), far1 hB.above fun _ h => .dec (drop_more h1 rfl h)⟩
  | delImm h1 => exact ⟨hB, at0 fun _ => .delImm h1⟩
  | del h1 h2 h3 => exact ⟨hB.set _ _, far1 hB.above fun _ h => by rw [Heap.and_del (h _ _ h2)]; exact .del h1 (Heap.and_some h2) h3⟩

theorem Halts.more (hw : Wide P.toWorld) {n} (h : Halts P (Calls P) n H e i r) (hB : Bounded H) : ∃ B, ∀ E, Above B E → Halts P (Calls P) n (H.and E) e i r := by
  have at0 : ∀ {X : Heap → Prop}, (∀ E, X E) → ∃ B, ∀ E, Above B E → X E := fun h => ⟨0, fun E _ => h E⟩
  cases h with
  | stop => exact at0 fun _ => .stop
  | confused h1 => exact far1 (eval_more h1 (by simp)) fun _ h => .confused h
  | mistyped h1 h2 => exact far1 (eval_more h1 (by simp)) fun _ h => .mistyped h h2
  | callConfused h1 => exact far1 (Own.more hw h1 (by simp) hB).2 fun _ h => .callConfused h
  | callMore h1 => exact far1 (Own.more hw h1 (by simp) hB).2 fun _ h => .callMore h
  | callMistyped h1 h2 => exact far1 (Own.more hw h1 (by simp) hB).2 fun _ h => .callMistyped h h2
  | applyMistyped h1 h2 => exact far1 (hw.apply h1 hB).2 fun _ h => .applyMistyped h h2
  | @setConfused _ _ x i y h1 =>
    cases hx : e x with
    | imm n => exact at0 fun _ => .setConfused fun a c h => by rw [hx] at h; cases h
    | ptr a =>
      refine ⟨a + 1, fun E hE => .setConfused fun b c h2 h3 => ?_⟩
      rw [hx] at h2; cases h2
      cases h4 : H a with
      | some d => rw [Heap.and_some h4] at h3; cases h3; exact h1 a _ hx h4
      | none => rw [Heap.and_none h4, hE a (Nat.lt_succ_self a)] at h3; cases h3
  | setTagImm h1 => exact at0 fun _ => .setTagImm h1
  | ssetConfused h1 => exact at0 fun _ => .ssetConfused h1
  | ssetImm h1 => exact at0 fun _ => .ssetImm h1

end

/-! ## What the check says -/

namespace Unm
variable {c : Unm} {q : Clo} {i j : Instr} {ks js js' : List Instr}

theorem same_ok (h : same i j = true) : i = j ∨ ∃ k ps b b', i = .jdecl k ps b ∧ j = .jdecl k ps b' := by
  cases i <;> cases j <;> simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  case jdecl.jdecl => obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨_, _, _, _, rfl, rfl⟩
  all_goals left
  case vdecl.vdecl => obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  case set.set => obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  case setTag.setTag => obtain ⟨rfl, rfl⟩ := h; rfl
  case sset.sset => obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  case inc.inc => obtain ⟨rfl, rfl⟩ := h; rfl
  case dec.dec => obtain ⟨rfl, rfl⟩ := h; rfl
  case del.del => subst h; rfl

theorem behind_ok : ∀ {ks js}, behind ks js = some js' → (∀ k, k ∈ ks → ∀ l ps b, k ≠ .jdecl l ps b) → js = ks ++ js'
  | [], _, h, _ => by simp only [behind, Option.some.injEq] at h; subst h; rfl
  | k :: ks, j :: js, h, hk => by
    simp only [behind] at h; split at h
    · rename_i h1
      rcases same_ok h1 with h1 | ⟨l, ps, b, _, h1, _⟩
      · subst h1; rw [behind_ok h fun k hk' => hk k (List.mem_cons_of_mem _ hk')]; rfl
      · exact absurd h1 (hk k (List.mem_cons_self ..) l ps b)
    · cases h
  | _ :: _, [], h, _ => by cases h

theorem around_ok {x} : ∀ {ys a b}, around x ys = some (a, b) → ys = a ++ .var x :: b
  | [], _, _, h => by cases h
  | y :: ys, a, b, h => by
    simp only [around] at h; split at h
    · rename_i h1; cases h; subst h1; rfl
    · obtain ⟨⟨a', b'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h
      cases h3; rw [around_ok h2]; rfl

theorem use_ok (h : c.use q i = some ks) : (i = .dec q.c 1 ∧ ks = q.xs.reverse.map (.dec · 1)) ∨
    (∃ y o ys, i = .vdecl y o (.ap q.c ys) ∧ c.quiet (ys.flatMap argVar) = true ∧ c.known q.h = true ∧ c.lens q.h = q.xs.length + ys.length ∧
      ks = [.vdecl y o (.call q.h (q.xs.map .var ++ ys))]) ∨
    ∃ y o a b s, i = .vdecl y o (.call s.g (a ++ .var q.c :: b)) ∧ s ∈ c.specs ∧ s.k = a.length ∧ s.h = q.h ∧ s.m = q.xs.length ∧
      c.quiet ((a ++ b).flatMap argVar) = true ∧ ks = [.vdecl y o (.call s.copy (a ++ q.xs.map .var ++ b))] := by
  unfold use at h; split at h
  · split at h
    · rename_i h1; cases h; subst h1; exact .inl ⟨rfl, rfl⟩
    · cases h
  · split at h
    · rename_i h1; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h1
      exact .inr (.inl ⟨_, _, _, rfl, h2, h3, h4, rfl⟩)
    · cases h
  · split at h
    · rename_i a b h1; split at h
      · rename_i s h2; split at h
        · rename_i h3; cases h
          have h4 := List.find?_some h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h4
          obtain ⟨⟨⟨rfl, h5⟩, h6⟩, h7⟩ := h4
          exact .inr (.inr ⟨_, _, a, b, s, by rw [around_ok h1], List.mem_of_find?_eq_some h2, h5, h6, h7, h3, rfl⟩)
        · cases h
      · cases h
    · cases h
  · cases h

theorem makes_ok (h : c.makes i = some q) : i = .vdecl q.c true (.pap q.h (q.xs.map .var)) ∧ c.out.contains q.c = true ∧ c.quiet q.xs = true := by
  unfold makes at h; split at h
  · simp only at h; split at h
    · rename_i h1; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨by rw [← h1.1.2], h1.1.1, h1.2⟩
    · cases h
  · cases h

theorem blocks_ok {n} (j : Nat) : ∀ {bs bs' : List Block}, c.blocksOk n bs bs' = true → (bs.find? (·.j == j) = none ∧ bs'.find? (·.j == j) = none) ∨
    ∃ b b', bs.find? (·.j == j) = some b ∧ bs'.find? (·.j == j) = some b' ∧ b.params = b'.params ∧ (∀ q, lookup j c.waits = some q → ∀ p, p ∈ b.params → apart q p.x = true) ∧
      c.walk n (lookup j c.waits) b.body.is b.body.tm b'.body.is b'.body.tm = true
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | b :: bs, b' :: bs', h => by
    simp only [blocksOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    by_cases hj : b.j = j
    · refine .inr ⟨b, b', by simp [hj], by simp [← h1, hj], h2, fun q hq p hp => ?_, by rw [← hj]; exact h4⟩
      rw [← hj] at hq
      rw [hq] at h3
      simp only [Option.all_some, List.all_eq_true] at h3
      exact h3 p hp
    · have h6 : b'.j ≠ j := by rw [← h1]; exact hj
      simp only [List.find?_cons_of_neg (p := fun b : Block => b.j == j) (by simpa using hj), List.find?_cons_of_neg (p := fun b : Block => b.j == j) (by simpa using h6)]
      exact blocks_ok j h5
  | [], _ :: _, h => by simp [blocksOk] at h
  | _ :: _, [], h => by simp [blocksOk] at h

end Unm

/-! ## What the new code does, the old does -/

/-- What calls do in such runs. -/
abbrev CallsA (P : Prog) : CallsDo := fun n f H vs r => RunA P n (.call f H vs) r

/-- What the old code's heap has that the new one's hasn't: while a closure waits, that closure, at an address `a` as far up as one likes. -/
def beside (P : Prog) (on : Option Clo) (e : Env) (a : Nat) : Heap := match on with
  | none => fun _ => none
  | some q => one a (P.closure q.h (q.xs.map e))

/-- What the two codes' variables have to do with one another. -/
structure Mates (c : Unm) (on : Option Clo) (e e0 : Env) (a : Nat) : Prop where
  rest : ∀ x, c.out.contains x = false → e0 x = e x
  clo : ∀ q, on = some q → e0 q.c = .ptr a

/-- A call of a function that has its name in both programs does in the old one what it does in the new one, in as many steps. -/
def NamedOk (P Q : Prog) (specs : List Spec) (n : Nat) : Prop := ∀ {f H vs r}, (specs.all fun s => s.copy != f) = true → Run Q n (.call f H vs) r → r ≠ .bad → Bounded H →
  RunA P n (.call f H vs) r

/-- And a call of a copy what the function does that it's a copy of, given the closure. -/
def CopyOk (P Q : Prog) (specs : List Spec) (n : Nat) : Prop := ∀ {s H pre ws post r}, s ∈ specs → Run Q n (.call s.copy H (pre ++ ws ++ post)) r → r ≠ .bad → Bounded H →
  pre.length = s.k → ws.length = s.m → ∃ B, ∀ a, B ≤ a → RunA P n (.call s.g (H.and (one a (P.closure s.h ws))) (pre ++ .ptr a :: post)) r

section
variable {P Q : Prog} {c : Unm} {H H1 : Heap} {e e0 e1 : Env} {a : Nat} {on : Option Clo} {q : Clo} {is js : List Instr} {t u : Term} {r : Out} {n N : Nat} {i : Instr}

theorem beside_above {B} (h : B ≤ a) : Above B (beside P on e a) := by
  cases on with
  | none => exact fun _ _ => rfl
  | some q => exact one_above h

theorem beside_same (h : ∀ q, on = some q → ∀ x, x ∈ q.xs → e1 x = e x) : beside P on e1 a = beside P on e a := by
  cases on with
  | none => rfl
  | some q => simp only [beside]; rw [List.map_congr_left (h q rfl)]

theorem Mates.vars (h : Mates c on e e0 a) {ys : List Nat} (hq : c.quiet ys = true) : ∀ x, x ∈ ys → e0 x = e x := fun x hx =>
  h.rest x (by simpa using List.all_eq_true.1 hq x hx)

theorem Mates.near (h : Mates c on e e0 a) : Near c.out none H e e0 := ⟨h.rest, fun _ h => by cases h⟩

theorem map_var (e : Env) (xs : List Nat) : (xs.map Arg.var).map e.arg = xs.map e := by simp [List.map_map, Function.comp_def, Env.arg]

/-- An instruction that the new code has does the same in the old one, if its call does. -/
theorem Onwards.old (hw : SameWorld P Q) {m} (h : Onwards Q (Calls Q) m H e i H1 e1)
    (hc : ∀ f, Unm.calls i = some f → ∀ vs r, Run Q m (.call f H vs) r → r ≠ .bad → RunA P m (.call f H vs) r) : Onwards P (CallsA P) m H e i H1 e1 := by
  cases h with
  | bind h1 h2 => exact .bind (eval_world hw h1) h2
  | call h1 h2 => exact .call (hc _ rfl _ _ h1 (by simp)) h2
  | apply h1 h2 => exact .apply (by rw [← show Q.apply = P.apply by rw [hw]]; exact h1) h2
  | jdecl => exact .jdecl
  | set h1 h2 h3 h4 => exact .set h1 h2 h3 h4
  | setTag h1 h2 h3 => exact .setTag h1 h2 h3
  | sset h1 h2 h3 h4 h5 => exact .sset h1 h2 h3 h4 h5
  | incImm h1 => exact .incImm h1
  | incPers h1 h2 h3 => exact .incPers h1 h2 h3
  | inc h1 h2 h3 => exact .inc h1 h2 h3
  | dec h1 => exact .dec h1
  | delImm h1 => exact .delImm h1
  | del h1 h2 h3 => exact .del h1 h2 h3

theorem Halts.old (hw : SameWorld P Q) {m} (h : Halts Q (Calls Q) m H e i r)
    (hc : ∀ f, Unm.calls i = some f → ∀ vs r, Run Q m (.call f H vs) r → r ≠ .bad → RunA P m (.call f H vs) r) : Halts P (CallsA P) m H e i r := by
  cases h with
  | stop => exact .stop
  | confused h1 => exact .confused (eval_world hw h1)
  | mistyped h1 h2 => exact .mistyped (eval_world hw h1) h2
  | callConfused h1 => exact .callConfused (hc _ rfl _ _ h1 (by simp))
  | callMore h1 => exact .callMore (hc _ rfl _ _ h1 (by simp))
  | callMistyped h1 h2 => exact .callMistyped (hc _ rfl _ _ h1 (by simp)) h2
  | applyMistyped h1 h2 => exact .applyMistyped (by rw [← show Q.apply = P.apply by rw [hw]]; exact h1) h2
  | setConfused h1 => exact .setConfused h1
  | setTagImm h1 => exact .setTagImm h1
  | ssetConfused h1 => exact .ssetConfused h1
  | ssetImm h1 => exact .ssetImm h1

/-- What the new code releases in the closure's place. -/
theorem decs_run {g : Fn} (hr : r ≠ .bad) : ∀ {xs : List Nat} {H}, Run Q n (.code g H e (xs.map (.dec · 1) ++ js) u) r →
    (n = 0 ∧ r = .more) ∨ ∃ H1, Drop H (xs.map e) (some H1) ∧ Run Q n (.code g H1 e js u) r
  | [], H, h => .inr ⟨H, .nil _, h⟩
  | x :: xs, H, h => by
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | stop => exact .inl ⟨rfl, rfl⟩
    | decBad => exact absurd rfl hr
    | dec h1 h2 =>
      rcases decs_run hr h2 with h3 | ⟨H2, h3, h4⟩
      · exact .inl h3
      · exact .inr ⟨H2, by simpa using Drop.append h1 rfl h3, h4⟩

theorem old_ends (hr : ∀ H1 v, r ≠ .ok H1 v) {E} : r.and E = r := by cases r <;> first | rfl | exact absurd rfl (hr _ _)

/-- A call whose run the old code makes from a heap with more in it, far up. -/
theorem named_more (hW : Wide Q.toWorld) (hN : NamedOk P Q c.specs n) {f vs} (hf : c.known f = true) (h : Run Q n (.call f H vs) r) (hr : r ≠ .bad) (hB : Bounded H) :
    ∃ B, ∀ E, Above B E → Bounded E → RunA P n (.call f (H.and E) vs) (r.and E) := by
  obtain ⟨_, B, h1⟩ := more hW h hr hB
  refine ⟨B, fun E hE hE' => hN hf (h1 E hE) (by cases r <;> simp_all [Out.and]) ?_⟩
  exact hB.and hE'

end

/-! ## Both codes, side by side -/

/-- What's shown of a place in both codes: a run of the new code from there is one of the old one's, where closure `on` is beside the heap, as far up as one likes. -/
def ComesTo (P Q : Prog) (c : Unm) (n : Nat) (on : Option Clo) (is : List Instr) (t : Term) (js : List Instr) (u : Term) : Prop :=
  ∀ {H e r}, Run Q n (.code c.new H e js u) r → r ≠ .bad → Bounded H → ∃ B, ∀ a, B ≤ a → ∀ e0, Mates c on e e0 a →
    RunA P n (.code c.old (H.and (beside P on e a)) e0 is t) r

/-- What's asked of the variables of a closure: all of them are told apart from the others by `out`, or nothing binds them while it waits. -/
structure Callees (P Q : Prog) (c : Unm) (N : Nat) : Prop where
  world : SameWorld P Q
  wide : Wide Q.toWorld
  lens : ∀ f, (P.sig f).params.length = c.lens f
  named : ∀ m, m ≤ N → NamedOk P Q c.specs m
  copy : ∀ m, m ≤ N → CopyOk P Q c.specs m

section
variable {P Q : Prog} {c : Unm} {H H1 : Heap} {e e0 e1 : Env} {a : Nat} {on : Option Clo} {q : Clo} {is js : List Instr} {t u : Term} {r : Out} {n N K : Nat} {i : Instr}

/-- Both go on with the same instruction. -/
theorem goes_same (hA : Callees P Q c N) (hs : c.stays on i = true) {i' : Instr} (hi : i' = i ∨ ∃ k ps b b', i = .jdecl k ps b ∧ i' = .jdecl k ps b')
    (ih : ∀ n, n ≤ N → ComesTo P Q c n on is t js u) (hn : n ≤ N) : ComesTo P Q c n on (i :: is) t (i' :: js) u := by
  intro H e r h hr hB
  simp only [Unm.stays, Bool.and_eq_true] at hs
  obtain ⟨⟨hq, hk⟩, hb⟩ := hs
  -- the code of a join point, which a run only passes
  have h : Run Q n (.code c.new H e (i :: js) u) r := by
    rcases hi with h1 | ⟨k, ps, b, b', h1, h2⟩
    · subst h1; exact h
    · subst h1; subst h2; cases h with
      | stop => exact .stop
      | jdecl h => exact .jdecl h
  have hQ : P.toWorld = Q.toWorld := hA.world.symm
  have calls : ∀ {m E}, m ≤ N → Bounded (H.and E) → ∀ f, Unm.calls i = some f → ∀ vs r, Run Q m (.call f (H.and E) vs) r → r ≠ .bad → RunA P m (.call f (H.and E) vs) r :=
    fun hm hE f hf vs r h1 h2 => hA.named _ hm (by rw [hf] at hk; exact hk) h1 h2 hE
  have bounded : ∀ a, Bounded (H.and (beside P on e a)) := fun a => hB.and (by cases on with | none => exact .empty | some q => exact one_bounded)
  rcases run_first h hr with ⟨m, k, H1, e1, h1, h2, h3⟩ | h1
  · obtain ⟨hB1, B1, h4⟩ := h2.more hA.wide hB
    obtain ⟨B2, h5⟩ := ih k (by omega) h3 hr hB1
    refine ⟨max B1 B2, fun a ha e0 hm => ?_⟩
    have h6 := (h4 _ (beside_above (P := P) (on := on) (e := e) (a := a) (by omega))).old hA.world (calls (by omega) (bounded a))
    obtain ⟨e2, h7, h8⟩ := h6.congr (hm.vars hq) hm.near
    have hx : ∀ q, on = some q → ∀ x, x ∈ q.xs → e1 x = e x := fun q hq' x hx => h2.other fun h9 => by
      subst hq'; rw [h9] at hb; simp only [Option.all_some, Unm.apart, Bool.and_eq_true, Bool.not_eq_true'] at hb
      have := hb.2; simp [hx] at this
    have h9 := h5 a (by omega) e2 ⟨fun x hx => (h8 H1).rest x hx, fun q hq' => by
      rw [h7.other fun h9 => by
        subst hq'; rw [h9] at hb; simp [Unm.apart] at hb]
      exact hm.clo q hq'⟩
    rw [beside_same hx] at h9
    subst h1; exact .goes h7 h9
  · obtain ⟨B1, h4⟩ := h1.more hA.wide hB
    refine ⟨B1, fun a ha e0 hm => .halts ?_⟩
    exact ((h4 _ (beside_above (P := P) (on := on) (e := e) (a := a) ha)).old hA.world (calls hn (bounded a))).congr (hm.vars hq)

/-- The old code makes the closure. -/
theorem goes_make (hm : c.makes i = some q) (ih : ComesTo P Q c n (some q) is t js u) (h0 : c.out.contains q.c = true) :
    ComesTo P Q c n none (i :: is) t js u := by
  intro H e r h hr hB
  obtain ⟨h1, _, h2⟩ := Unm.makes_ok hm
  obtain ⟨B1, h3⟩ := ih h hr hB
  obtain ⟨top, hT⟩ := hB
  refine ⟨max B1 top, fun a ha e0 hm => ?_⟩
  have h4 : H a = none := hT a (by omega)
  have h5 : (q.xs.map Arg.var).map e0.arg = q.xs.map e := by rw [map_var]; exact List.map_congr_left (hm.vars h2)
  have h6 := h3 a (by omega) (upd e0 q.c (.ptr a)) ⟨fun x hx => by
      rw [upd_ne _ _ fun h7 => by rw [h7, h0] at hx; cases hx]; exact hm.rest x hx, fun q' hq' => by cases hq'; simp⟩
  simp only [beside, and_one h4] at h6
  have h7 : Eval P H e0 (.pap q.h (q.xs.map .var)) (.ok (H.set a (some (P.closure q.h (q.xs.map e)))) (.ptr a)) := by rw [← h5]; exact .pap h4
  have h8 := RunA.goes (m := 0) (Onwards.bind (R := fun n f H vs r => RunA P n (.call f H vs) r) (o := true) h7 fun _ => rfl) h6
  rw [Nat.zero_add] at h8
  subst h1
  simp only [beside, Heap.and_empty]; exact h8

theorem Mates.upd (h : Mates c on e e0 a) (y v) (a') : Mates c none (upd e y v) (upd e0 y v) a' :=
  ⟨fun x hx => by
    by_cases h1 : x = y
    · subst h1; simp
    · rw [upd_ne _ _ h1, upd_ne _ _ h1]; exact h.rest x hx, fun _ h => by cases h⟩

theorem Mates.args (h : Mates c on e e0 a) {ys : List Arg} (hq : c.quiet (ys.flatMap argVar) = true) : ys.map e0.arg = ys.map e.arg := args_congr (h.vars hq)

theorem quiet_append {xs ys : List Nat} : c.quiet (xs ++ ys) = true ↔ c.quiet xs = true ∧ c.quiet ys = true := by simp [Unm.quiet, List.all_append]

/-- The closure is used: what stands for that in the new code does the same, and the closure is gone. -/
theorem goes_use {ks : List Instr} (hA : Callees P Q c N) (hu : c.use q i = some ks) (ih : ∀ n, n ≤ N → ComesTo P Q c n none is t js u) (hn : n ≤ N) :
    ComesTo P Q c n (some q) (i :: is) t (ks ++ js) u := by
  intro H e r h hr hB
  obtain ⟨top, hT⟩ := id hB
  have free : ∀ a, top ≤ a → H a = none := hT
  rcases Unm.use_ok hu with ⟨rfl, rfl⟩ | ⟨y, o, ys, rfl, hq, hk, hl, rfl⟩ | ⟨y, o, a1, b1, s, rfl, hs, h1, h2, h3, hq, rfl⟩
  · -- it's released
    rcases decs_run hr h with ⟨rfl, rfl⟩ | ⟨H1, h1, h2⟩
    · exact ⟨0, fun _ _ _ _ => .stop⟩
    · obtain ⟨B, h3⟩ := ih n hn h2 hr (hB.of_sub (h1.sub rfl))
      refine ⟨max B top, fun a ha e0 hm => ?_⟩
      have h4 := h3 a (by omega) e0 ⟨hm.rest, fun _ h => by cases h⟩
      simp only [beside, Heap.and_empty] at h4 ⊢
      have h5 : Drop (H.and (one a (P.closure q.h (q.xs.map e)))) (List.replicate 1 (e0 q.c)) (some H1) := by
        rw [hm.clo q rfl]
        refine .free (and_one_at (free a (by omega))) rfl ?_
        rw [and_one_gone (free a (by omega)), show List.replicate 0 (V.ptr a) = [] from rfl, List.append_nil]
        exact drop_perm top H hT _ _ ((List.reverse_perm q.xs).map e) _ h1
      have h6 := RunA.goes (m := 0) (Onwards.dec (P := P) (R := fun n f H vs r => RunA P n (.call f H vs) r) h5) h4
      rwa [Nat.zero_add] at h6
  · -- it's applied
    have h4 : ∀ a, top ≤ a → ∀ e0, Mates c (some q) e e0 a → ∀ m r, m ≤ N → Run Q m (.call q.h H ((q.xs.map Arg.var ++ ys).map e.arg)) r → r ≠ .bad →
        RunA P m (.call q.h ((H.and (one a (P.closure q.h (q.xs.map e)))).set a none) (q.xs.map e ++ ys.map e0.arg)) r := fun a ha e0 hm m r hm' h1 h2 => by
      rw [and_one_gone (free a ha), hm.args hq, ← map_var e q.xs, ← List.map_append]; exact hA.named m hm' hk h1 h2 hB
    have hl' : (P.sig q.h).params.length = (q.xs.map e).length + ys.length := by rw [hA.lens, hl, List.length_map]
    rw [List.singleton_append] at h
    rcases run_first h hr with ⟨m, k, H1, e1, h5, h6, h7⟩ | h5
    · cases h6 with
      | bind h6 => cases h6
      | call h8 h9 =>
        obtain ⟨B, h10⟩ := ih k (by omega) h7 hr ((more hA.wide h8 (by simp) hB).1 _ _ rfl)
        refine ⟨max B top, fun a ha e0 hm => ?_⟩
        have h11 := h10 a (by omega) _ (hm.upd y _ a)
        simp only [beside, Heap.and_empty] at h11
        subst h5; exact .applied (hm.clo q rfl) (and_one_at (free a (by omega))) hl' (h4 a (by omega) e0 hm m _ (by omega) h8 (by simp)) h9 h11
    · refine ⟨top, fun a ha e0 hm => ?_⟩
      have h6 := h4 a ha e0 hm
      cases h5 with
      | stop => exact .stop
      | confused h7 => cases h7
      | mistyped h7 => cases h7
      | callConfused h7 => exact .appliedHalts (hm.clo q rfl) (and_one_at (free a ha)) hl' (h6 _ _ hn h7 (by simp)) (by simp)
      | callMore h7 => exact .appliedHalts (hm.clo q rfl) (and_one_at (free a ha)) hl' (h6 _ _ hn h7 (by simp)) (by simp)
      | callMistyped h7 h9 => exact .appliedMistyped (hm.clo q rfl) (and_one_at (free a ha)) hl' (h6 _ _ hn h7 (by simp)) h9
  · -- it's given to a function, and the new code calls the copy
    rw [List.flatMap_append, quiet_append] at hq
    have hv : ∀ a e0, Mates c (some q) e e0 a → (a1 ++ .var q.c :: b1).map e0.arg = a1.map e.arg ++ .ptr a :: b1.map e.arg := fun a e0 hm => by
      rw [List.map_append, List.map_cons, hm.args hq.1, hm.args hq.2]; simp only [Env.arg, hm.clo q rfl]
    have h4 : ∀ m r, m ≤ N → Run Q m (.call s.copy H ((a1 ++ q.xs.map Arg.var ++ b1).map e.arg)) r → r ≠ .bad → ∃ B, ∀ a, B ≤ a → ∀ e0, Mates c (some q) e e0 a →
        RunA P m (.call s.g (H.and (one a (P.closure q.h (q.xs.map e)))) ((a1 ++ .var q.c :: b1).map e0.arg)) r := fun m r hm h5 h6 => by
      rw [List.map_append, List.map_append, map_var] at h5
      obtain ⟨B, h7⟩ := hA.copy m hm hs h5 h6 hB (by rw [List.length_map]; exact h1.symm) (by rw [List.length_map]; exact h3.symm)
      exact ⟨B, fun a ha e0 hm => by rw [hv a e0 hm, ← h2]; exact h7 a ha⟩
    rw [List.singleton_append] at h
    rcases run_first h hr with ⟨m, k, H1, e1, h5, h6, h7⟩ | h5
    · cases h6 with
      | bind h6 => cases h6
      | call h8 h9 =>
        obtain ⟨B, h10⟩ := ih k (by omega) h7 hr ((more hA.wide h8 (by simp) hB).1 _ _ rfl)
        obtain ⟨B1, h11⟩ := h4 m _ (by omega) h8 (by simp)
        refine ⟨max B B1, fun a ha e0 hm => ?_⟩
        have h12 := h10 a (by omega) _ (hm.upd y _ a)
        simp only [beside, Heap.and_empty] at h12
        subst h5; exact .goes (.call (h11 a (by omega) e0 hm) h9) h12
    · cases h5 with
      | stop => exact ⟨0, fun _ _ _ _ => .stop⟩
      | confused h7 => cases h7
      | mistyped h7 => cases h7
      | callConfused h7 => obtain ⟨B, h6⟩ := h4 _ _ hn h7 (by simp); exact ⟨B, fun a ha e0 hm => .halts (.callConfused (h6 a ha e0 hm))⟩
      | callMore h7 => obtain ⟨B, h6⟩ := h4 _ _ hn h7 (by simp); exact ⟨B, fun a ha e0 hm => .halts (.callMore (h6 a ha e0 hm))⟩
      | callMistyped h7 h9 => obtain ⟨B, h6⟩ := h4 _ _ hn h7 (by simp); exact ⟨B, fun a ha e0 hm => .halts (.callMistyped (h6 a ha e0 hm) h9)⟩

theorem Mates.bindAll (h : Mates c on e e0 a) {ps : List Param} {vs : List V} (hp : ∀ q, on = some q → ∀ p, p ∈ ps → Unm.apart q p.x = true) :
    Mates c on (Own.bindAll e ps vs) (Own.bindAll e0 ps vs) a ∧ beside P on (Own.bindAll e ps vs) a = beside P on e a := by
  have h1 : ∀ q, on = some q → ∀ p, p ∈ ps → p.x ≠ q.c ∧ p.x ∉ q.xs := fun q hq p hp' => by
    have := hp q hq p hp'; simpa [Unm.apart] using this
  refine ⟨⟨Near.bindAll h.rest, fun q hq => ?_⟩, beside_same fun q hq x hx => ?_⟩
  · rw [bindAll_ne fun p hp' => (h1 q hq p hp').1]; exact h.clo q hq
  · exact bindAll_ne fun p hp' h2 => (h1 q hq p hp').2 (h2 ▸ hx)

/-- **Every run of the new code is one of the old,** with as many steps, where the closure that waits is there, too. -/
theorem walk_ok (hA : Callees P Q c N) (hret : c.new.sig.ret = c.old.sig.ret) {K} (hb : c.blocksOk K (blocksB c.old.body) (blocksB c.new.body) = true) : ∀ n, n ≤ N → ∀ k on is t js u,
    c.walk k on is t js u = true → ComesTo P Q c n on is t js u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro hn k
  induction k with
  | zero => intro on is t js u h; simp [Unm.walk] at h
  | succ k ihk =>
  have rest : ∀ {on is t js u}, c.walk k on is t js u = true → ∀ m, m ≤ n → ComesTo P Q c m on is t js u := fun h m hm => by
    rcases Nat.lt_or_eq_of_le hm with h1 | h1
    · exact ihn m h1 (by omega) k _ _ _ _ _ h
    · subst h1; exact ihk _ _ _ _ _ h
  intro on is t js u h
  have hA' : Callees P Q c n := ⟨hA.world, hA.wide, hA.lens, fun m hm => hA.named m (by omega), fun m hm => hA.copy m (by omega)⟩
  cases is with
  | cons i is =>
    simp only [Unm.walk] at h
    split at h
    · rename_i ks h1
      obtain ⟨q, rfl, h1⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨js', h2, h3⟩ := (Option.any_eq_true _ _).1 h
      have h4 : js = ks ++ js' := Unm.behind_ok h2 fun k hk l ps b hl => by
        subst hl
        rcases Unm.use_ok h1 with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
        · obtain ⟨_, _, h⟩ := List.mem_map.1 hk; cases h
        · simp at hk
        · simp at hk
      subst h4; exact @goes_use _ _ _ _ _ _ _ _ _ _ _ _ hA' h1 (rest h3) (Nat.le_refl _)
    · split at h
      · rename_i q h1
        split at h1
        · rename_i h2
          rw [Option.isNone_iff_eq_none] at h2; subst h2
          exact @goes_make _ _ _ _ _ _ _ _ _ _ h1 (rest h n (Nat.le_refl _)) (Unm.makes_ok h1).2.1
        · cases h1
      · cases js with
        | nil => cases h
        | cons j js =>
          simp only [Bool.and_eq_true] at h
          refine @goes_same _ _ _ _ _ _ _ _ _ _ _ hA' h.1.1 _ ?_ (rest h.2) (Nat.le_refl _)
          rcases Unm.same_ok h.1.2 with h2 | ⟨k, ps, b, b', h2, h3⟩
          · exact .inl h2.symm
          · exact .inr ⟨k, ps, b, b', h2, h3⟩
  | nil =>
    simp only [Unm.walk, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    intro H e r hx hr hB
    cases t <;> cases u <;> simp only [Unm.ends, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    case ret.ret x x' =>
      obtain ⟨⟨h1, rfl⟩, h2⟩ := h
      rw [Option.isNone_iff_eq_none] at h1; subst h1
      refine ⟨0, fun a _ e0 hm => ?_⟩
      have h3 : e0.arg x = e.arg x := arg_congr (hm.vars h2)
      simp only [beside, Heap.and_empty]
      cases hx with
      | stop => exact .stop
      | ret h4 => rw [← h3] at h4 ⊢; exact .ret fun h5 => by rw [← hret]; exact h4 h5
      | retConfused h4 h5 => exact .retConfused (by rw [h3]; exact h4) (by rw [← hret]; exact h5)
    case jmp.jmp j ys j' ys' =>
      obtain ⟨⟨⟨rfl, rfl⟩, h2⟩, h3⟩ := h
      have h4 := Unm.blocks_ok j hb
      cases hx with
      | stop => exact ⟨0, fun _ _ _ _ => .stop⟩
      | @jmp m _ _ _ _ _ b' _ h5 h6 h7 =>
        rcases h4 with ⟨_, h4⟩ | ⟨b, b1, h8, h9, h10, h11, h12⟩
        · rw [h4] at h5; cases h5
        rw [h5] at h9; cases h9
        rw [h3] at h12
        obtain ⟨B, h13⟩ := ihn m (Nat.lt_succ_self _) (by omega) _ _ _ _ _ _ h12 h7 hr hB
        refine ⟨B, fun a ha e0 hm => .jmp h8 (by rw [h10]; exact h6) ?_⟩
        obtain ⟨h14, h15⟩ := hm.bindAll (P := P) (ps := b.params) (vs := ys.map e.arg) fun q hq => h11 q (by rw [h3]; exact hq)
        rw [hm.args h2]
        have h16 := h13 a ha _ (h10 ▸ h14)
        rw [← h10, h15] at h16; exact h16
      | lost h5 =>
        refine ⟨0, fun _ _ _ _ => .lost fun b h6 => ?_⟩
        rcases h4 with ⟨h4, _⟩ | ⟨b2, b1, h8, h9, h10, _⟩
        · rw [h4] at h6; cases h6
        · rw [h6] at h8; cases h8; rw [h10]; exact h5 _ h9
    case case.case x as x' as' =>
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      have hv : ∀ {a e0}, Mates c on e e0 a → e0 x = e x := fun hm => hm.vars h2 x (List.mem_singleton.2 rfl)
      cases hx with
      | stop => exact ⟨0, fun _ _ _ _ => .stop⟩
      | caseBad => exact absurd rfl hr
      | caseCtor h4 h5 h6 =>
        obtain ⟨b, h7, h8⟩ := (pick_tied h3).2.1 _ _ _ h5
        obtain ⟨B, h9⟩ := rest h8 n (Nat.le_refl _) h6 hr hB
        exact ⟨B, fun a ha e0 hm => .caseCtor (tagOf_more (by rw [hv hm]; exact h4)) h7 (h9 a ha e0 hm)⟩
      | caseDefault h4 h5 h6 =>
        obtain ⟨b, h7, h8⟩ := (pick_tied h3).2.2 _ h5
        obtain ⟨B, h9⟩ := rest h8 n (Nat.le_refl _) h6 hr hB
        exact ⟨B, fun a ha e0 hm => .caseDefault (tagOf_more (by rw [hv hm]; exact h4)) h7 (h9 a ha e0 hm)⟩
      | caseNone h4 h5 => exact ⟨0, fun a ha e0 hm => .caseNone (tagOf_more (by rw [hv hm]; exact h4)) ((pick_tied h3).1 h5)⟩
      | caseKind h4 h5 h6 =>
        obtain ⟨b, h7, _⟩ := (pick_tied h3).2.1 _ _ _ h5
        exact ⟨0, fun a ha e0 hm => .caseKind (tagOf_more (by rw [hv hm]; exact h4)) h7 h6⟩
    case unreachable.unreachable => cases hx with
      | stop => exact ⟨0, fun _ _ _ _ => .stop⟩
      | unreachable => exact ⟨0, fun _ _ _ _ => .unreachable⟩

end

/-! ## Programs -/

theorem bindAll_append {e : Env} : ∀ {ps ps' : List Param} {vs vs' : List V}, ps.length = vs.length → Own.bindAll e (ps ++ ps') (vs ++ vs') = Own.bindAll (Own.bindAll e ps vs) ps' vs'
  | [], _, [], _, _ => rfl
  | p :: ps, ps', v :: vs, vs', h => by simp only [List.cons_append, Own.bindAll]; exact bindAll_append (by simpa using h)
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h

theorem argsOk_append : ∀ {ps ps' : List Param} {vs vs' : List V}, ps.length = vs.length → argsOk (ps ++ ps') (vs ++ vs') = (argsOk ps vs && argsOk ps' vs')
  | [], _, [], _, _ => by simp [argsOk]
  | p :: ps, ps', v :: vs, vs', h => by simp only [List.cons_append, argsOk, argsOk_append (by simpa using h : ps.length = vs.length), Bool.and_assoc]
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h

/-- Parameters that are told apart bind each what it's given. -/
theorem bindAll_map {e : Env} : ∀ {ps : List Param} {vs : List V}, (ps.map (·.x)).Nodup → ps.length = vs.length → (ps.map (·.x)).map (Own.bindAll e ps vs) = vs
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hn, hl => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [List.map_cons, Own.bindAll]
    rw [bindAll_ne fun q hq => hn.1 q hq, bindAll_map hn.2 (by simpa using hl)]; simp
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

/-! ### A function that isn't changed -/

mutual
/-- The functions that code calls, its join points' not among them. -/
def calledI : List Instr → Term → List String
  | [], t => calledT t
  | i :: is, t => (Unm.calls i).toList ++ calledI is t
def calledT : Term → List String
  | .case _ as => calledA as
  | .ret _ | .jmp .. | .unreachable => []
def calledA : List Alt → List String
  | [] => []
  | .ctor _ _ b :: as | .default b :: as => calledB b ++ calledA as
def calledB : Body → List String
  | .mk is t => calledI is t
end

theorem calledB_mk (b : Body) : calledB b = calledI b.is b.tm := by cases b; simp [calledB, Body.is, Body.tm]

/-- What compares a function with itself: nothing is left out. -/
def Unm.itself (g : Fn) (specs : List Spec) (lens : String → Nat) : Unm := { old := g, new := g, out := [], waits := [], specs, lens }

section
variable {g : Fn} {specs : List Spec} {lens : String → Nat}

theorem tied_itself {f : Body → Body → Bool} : ∀ {as : List Alt}, (∀ k r b, Alt.ctor k r b ∈ as → f b b = true) → (∀ b, Alt.default b ∈ as → f b b = true) → Inl.tiedA f as as = true
  | [], _, _ => rfl
  | .ctor k r b :: as, h, h' => by
    simp only [Inl.tiedA, decide_true, Bool.true_and, h k r b (List.mem_cons_self ..)]
    exact tied_itself (fun k r b hm => h k r b (List.mem_cons_of_mem _ hm)) fun b hm => h' b (List.mem_cons_of_mem _ hm)
  | .default b :: as, h, h' => by
    simp only [Inl.tiedA, Bool.true_and, h' b (List.mem_cons_self ..)]
    exact tied_itself (fun k r b hm => h k r b (List.mem_cons_of_mem _ hm)) fun b hm => h' b (List.mem_cons_of_mem _ hm)

theorem calledA_mem : ∀ {as : List Alt}, (∀ k r b, Alt.ctor k r b ∈ as → ∀ f, f ∈ calledB b → f ∈ calledA as) ∧ ∀ b, Alt.default b ∈ as → ∀ f, f ∈ calledB b → f ∈ calledA as
  | [] => ⟨fun _ _ _ h => by (cases h), fun _ h => by (cases h)⟩
  | a :: as => by
    have ih := calledA_mem (as := as)
    have on : ∀ b, calledA (a :: as) = calledB b ++ calledA as → ∀ f, f ∈ calledB b → f ∈ calledA (a :: as) := fun b h f hf => by rw [h]; exact List.mem_append_left _ hf
    have to : ∀ f, f ∈ calledA as → f ∈ calledA (a :: as) := fun f hf => by cases a <;> (rw [calledA]; exact List.mem_append_right _ hf)
    refine ⟨fun k r b hm => ?_, fun b hm => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · subst e; exact on b (by rw [calledA])
      · exact fun f hf => to f (ih.1 k r b hm f hf)
    · rcases List.mem_cons.1 hm with e | hm
      · subst e; exact on b (by rw [calledA])
      · exact fun f hf => to f (ih.2 b hm f hf)

theorem walk_itself : ∀ K {is t}, sizeOf is + sizeOf t < K → (∀ f, f ∈ calledI is t → (Unm.itself g specs lens).known f = true) → (Unm.itself g specs lens).walk K none is t is t = true := by
  intro K
  induction K with
  | zero => intro is t h; omega
  | succ K ih =>
    intro is t h hk
    have quiet : ∀ ys, (Unm.itself g specs lens).quiet ys = true := fun ys => by simp [Unm.quiet, Unm.itself]
    cases is with
    | cons i is =>
      have hi : ∀ i, (Unm.itself g specs lens).makes i = none := fun i => by
        unfold Unm.makes; split
        · simp [Unm.itself]
        · rfl
      have hs : Unm.same i i = true := by cases i <;> simp [Unm.same]
      simp only [calledI, List.mem_append] at hk
      have hc : (Unm.calls i).all (Unm.itself g specs lens).known = true := by
        cases h1 : Unm.calls i with
        | none => rfl
        | some f => exact hk f (.inl (by rw [h1]; simp))
      simp only [List.cons.sizeOf_spec] at h
      simp only [Unm.walk, Option.bind_none, Option.isNone_none, ite_true, hi, Unm.stays, quiet, hc, hs, Option.all_none, Bool.true_and]
      exact ih (by omega) fun f hf => hk f (.inr hf)
    | nil =>
      simp only [Unm.walk, List.isEmpty_nil, Bool.true_and]
      cases t with
      | ret a => simp [Unm.ends, quiet]
      | jmp j ys =>
        have h1 : lookup j (Unm.itself g specs lens).waits = none := rfl
        simp [Unm.ends, quiet, h1]
      | unreachable => simp [Unm.ends]
      | case x as =>
        simp only [calledI, calledT] at hk
        simp only [Term.case.sizeOf_spec] at h
        have hm := calledA_mem (as := as)
        simp only [Unm.ends, decide_true, quiet, Bool.true_and]
        refine tied_itself (fun k r b hb => ?_) fun b hb => ?_
        · have := Alt.size_ctor hb; have := Body.size b
          exact ih (by omega) fun f hf => hk f (hm.1 k r b hb f (by rw [calledB_mk]; exact hf))
        · have := Alt.size_default hb; have := Body.size b
          exact ih (by omega) fun f hf => hk f (hm.2 b hb f (by rw [calledB_mk]; exact hf))

theorem blocks_itself {K} : ∀ {bs : List Block}, (∀ b, b ∈ bs → sizeOf b.body < K) → (∀ b, b ∈ bs → ∀ f, f ∈ calledB b.body → (Unm.itself g specs lens).known f = true) →
    (Unm.itself g specs lens).blocksOk K bs bs = true
  | [], _, _ => rfl
  | b :: bs, h, hk => by
    have hb := h b (List.mem_cons_self ..); have := Body.size b.body
    have h1 : lookup b.j (Unm.itself g specs lens).waits = none := rfl
    simp only [Unm.blocksOk, h1, decide_true, Option.all_none, Bool.true_and, Bool.and_eq_true]
    exact ⟨walk_itself K (by omega) fun f hf => hk b (List.mem_cons_self ..) f (by rw [calledB_mk]; exact hf),
      blocks_itself (fun b hm => h b (List.mem_cons_of_mem _ hm)) fun b hm => hk b (List.mem_cons_of_mem _ hm)⟩

theorem below_all : ∀ (bs : List Block), ∃ K, ∀ b, b ∈ bs → sizeOf b.body < K
  | [] => ⟨0, fun _ h => by cases h⟩
  | b :: bs => by
    obtain ⟨K, h⟩ := below_all bs
    refine ⟨K + sizeOf b.body + 1, fun b' hm => ?_⟩
    rcases List.mem_cons.1 hm with e | hm
    · subst e; omega
    · have := h b' hm; omega

/-- **The check says yes to a function that's as it was,** if it calls no copy. -/
theorem Unm.as_it_was (h : ∀ f, f ∈ calledB g.body → (Unm.itself g specs lens).known f = true)
    (hb : ∀ b, b ∈ blocksB g.body → ∀ f, f ∈ calledB b.body → (Unm.itself g specs lens).known f = true) : ∃ K, (Unm.itself g specs lens).ok K = true := by
  obtain ⟨K, hK⟩ := below_all (blocksB g.body)
  refine ⟨K + sizeOf g.body + 1, ?_⟩
  have := Body.size g.body
  have h1 := walk_itself (g := g) (specs := specs) (lens := lens) (K + sizeOf g.body + 1) (is := g.body.is) (t := g.body.tm) (by omega) fun f hf => h f (by rw [calledB_mk]; exact hf)
  have h2 := blocks_itself (g := g) (specs := specs) (lens := lens) (K := K + sizeOf g.body + 1) (fun b hm => by have := hK b hm; omega) hb
  simp only [Unm.ok, Bool.and_eq_true]
  exact ⟨⟨by simp [Unm.itself], h2⟩, h1⟩

end

/-! ### All of them -/

/-- **`Q` is `P`, where some functions don't make a closure,** and where there are copies, by names of their own, of functions that are given one. -/
structure Unmade (P Q : Prog) (specs : List Spec) : Prop where
  world : SameWorld P Q
  sig : ∀ {f g}, P.fns f = some g → P.sig f = g.sig
  /-- A function that has its name in both does what it did (also one that's as it was: `Unm.as_it_was`). -/
  fns : ∀ f, (specs.all fun s => s.copy != f) = true → (P.fns f = none ∧ Q.fns f = none) ∨
    ∃ g g', ∃ c : Unm, ∃ K, P.fns f = some g ∧ Q.fns f = some g' ∧ c.old = g ∧ c.new = g' ∧ c.specs = specs ∧ (∀ f, (P.sig f).params.length = c.lens f) ∧ c.ok K = true
  /-- A copy does what the function does where that's given the closure. -/
  copies : ∀ s, s ∈ specs → ∃ g g', ∃ c : Unm, ∃ K q, P.fns s.g = some g ∧ Q.fns s.copy = some g' ∧ c.old = g ∧ c.new = g' ∧ c.specs = specs ∧
    (∀ f, (P.sig f).params.length = c.lens f) ∧ q.h = s.h ∧ q.xs.length = s.m ∧ P.sig s.copy = g'.sig ∧ c.okCopy K s.k q = true

section
variable {P Q : Prog} {specs : List Spec} {n : Nat}

/-- Calls in `n` steps, if all in fewer steps do. -/
theorem named_step (h : Unmade P Q specs) (hW : Wide Q.toWorld) (hN : ∀ m, m < n → NamedOk P Q specs m) (hC : ∀ m, m < n → CopyOk P Q specs m) : NamedOk P Q specs n := by
  intro f H vs r hf hr hb hB
  have hsig : Q.sig = P.sig := by rw [h.world]
  rcases h.fns f hf with ⟨h1, h2⟩ | ⟨g, g', c, K, h1, h2, rfl, rfl, rfl, hl, hc⟩
  · cases hr with
    | stop => exact .stop
    | fn h3 => rw [h2] at h3; cases h3
    | dangling | unheld => exact absurd rfl hb
    | misgiven h3 => exact .misgiven (by rw [← hsig]; exact h3)
    | miscounted h3 => exact .miscounted (by rw [← hsig]; exact h3)
    | extern _ h3 h4 h5 h6 =>
      rw [hsig] at h3 h4 h5
      exact .extern h1 h3 h4 h5 (by rw [← show Q.extern = P.extern by rw [h.world]]; exact h6)
  · simp only [Unm.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h3, h4⟩, h5⟩ := hc
    cases hr with
    | stop => exact .stop
    | dangling | unheld => exact absurd rfl hb
    | misgiven h6 => exact .misgiven (by rw [← hsig]; exact h6)
    | miscounted h6 => exact .miscounted (by rw [← hsig]; exact h6)
    | extern h6 => rw [h2] at h6; cases h6
    | @fn m _ _ _ _ _ h6 h7 h8 h9 =>
      rw [h2] at h6; cases h6
      have hA : Callees P Q c m := ⟨h.world, hW, hl, fun k hk => hN k (by omega), fun k hk => hC k (by omega)⟩
      obtain ⟨B, h10⟩ := walk_ok hA (by rw [h3]) h4 m (Nat.le_refl _) _ _ _ _ _ _ h5 h9 hb hB
      have h11 := h10 B (Nat.le_refl _) _ ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      simp only [beside, Heap.and_empty] at h11
      rw [hsig] at h8; rw [h3] at h7 h11
      exact .fn h1 h7 h8 h11

theorem copy_step (h : Unmade P Q specs) (hW : Wide Q.toWorld) (hN : ∀ m, m < n → NamedOk P Q specs m) (hC : ∀ m, m < n → CopyOk P Q specs m) : CopyOk P Q specs n := by
  intro s H pre ws post r hs hr hb hB h1 h2
  have hsig : Q.sig = P.sig := by rw [h.world]
  obtain ⟨g, g', c, K, q, h3, h4, rfl, rfl, rfl, hl, h5, h6, h7, hc⟩ := h.copies s hs
  simp only [Unm.okCopy] at hc
  cases hd : c.old.sig.params.drop s.k with
  | nil => rw [hd] at hc; cases hc
  | cons p post' =>
  rw [hd] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h8, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := hc
  generalize (c.new.sig.params.drop s.k).take q.xs.length = mid at h8 h10 h12
  have hp : c.old.sig.params = c.old.sig.params.take s.k ++ p :: post' := by rw [← hd, List.take_append_drop]
  have hk : (c.old.sig.params.take s.k).length = pre.length := by
    have := congrArg List.length hd
    rw [List.length_drop, List.length_cons] at this
    rw [List.length_take, h1]; omega
  generalize c.old.sig.params.take s.k = pre' at h8 h16 hp hk
  have hw : mid.length = ws.length := by rw [h2, ← h6, ← h10, List.length_map]
  -- what the types say of what's given, in both
  have mids : ∀ {ps : List Param} {vs : List V}, ps.all (·.obj) = true → argsOk ps vs = true := fun {ps} => by
    induction ps with
    | nil => intro vs _; cases vs <;> rfl
    | cons p ps ih => intro vs h; cases vs with
      | nil => rfl
      | cons v vs => simp only [List.all_cons, Bool.and_eq_true] at h; simp only [argsOk, h.1, Bool.or_true, Bool.true_and]; exact ih h.2
  have hargs : ∀ a, argsOk (P.sig s.g).params (pre ++ .ptr a :: post) = argsOk (Q.sig s.copy).params (pre ++ ws ++ post) := fun a => by
    have h20 : (pre' ++ mid).length = (pre ++ ws).length := by rw [List.length_append, List.length_append, hk, hw]
    rw [hsig, h7, h8, h.sig h3, hp, argsOk_append h20, argsOk_append hk, argsOk_append hk, mids h12]
    simp only [argsOk, h14, Bool.or_true, Bool.true_and, Bool.and_true]
  have hlen : ∀ a, (P.sig s.g).params.length = (pre ++ V.ptr a :: post).length ↔ (Q.sig s.copy).params.length = (pre ++ ws ++ post).length := fun a => by
    rw [hsig, h7, h8, h.sig h3, hp]; simp only [List.length_append, List.length_cons]; omega
  cases hr with
  | stop => exact ⟨0, fun _ _ => .stop⟩
  | dangling | unheld => exact absurd rfl hb
  | misgiven h => exact ⟨0, fun a _ => .misgiven (by rw [hargs]; exact h)⟩
  | miscounted h => exact ⟨0, fun a _ => .miscounted fun h' => h ((hlen a).1 h')⟩
  | extern h => rw [h4] at h; cases h
  | @fn m _ _ _ _ _ hf hl' ha hrun =>
    rw [h4] at hf; cases hf
    have hA : Callees P Q c m := ⟨h.world, hW, hl, fun k hk => hN k (by omega), fun k hk => hC k (by omega)⟩
    obtain ⟨B, h19⟩ := walk_ok hA h9 h17 m (Nat.le_refl _) _ _ _ _ _ _ h18 hrun hb hB
    refine ⟨B, fun a ha' => ?_⟩
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at h15
    have hpost : ∀ r, r ∈ post' → r.x ≠ q.c ∧ r.x ∉ q.xs := fun r hr => by
      have := List.all_eq_true.1 h16 r (List.mem_append_right _ hr); simpa [Unm.apart] using this
    have hmid : ∀ r, r ∈ mid → r.x ∈ q.xs := fun r hr => by rw [← h10]; exact List.mem_map_of_mem hr
    have hnew : c.new.sig.params.length = (pre ++ ws ++ post).length := hl'
    rw [h8] at h19
    rw [bindAll_append (by rw [List.length_append, List.length_append, hk, hw]), bindAll_append hk] at h19
    have h20 := h19 a ha' (bindAll (fun _ => .imm 0) c.old.sig.params (pre ++ .ptr a :: post)) ?_
    · have h21 : q.xs.map (bindAll (bindAll (bindAll (fun _ => .imm 0) pre' pre) mid ws) post' post) = ws := by
        have h22 : ∀ x, x ∈ q.xs → bindAll (bindAll (bindAll (fun _ => .imm 0) pre' pre) mid ws) post' post x = bindAll (bindAll (fun _ => .imm 0) pre' pre) mid ws x :=
          fun x hx => bindAll_ne fun r hr h' => (hpost r hr).2 (h' ▸ hx)
        rw [List.map_congr_left h22, ← h10]; exact bindAll_map (by rw [h10]; exact h11) hw
      simp only [beside, h21, h5] at h20
      refine .fn h3 ?_ (by rw [hargs]; exact ha) h20
      rw [← h.sig h3]; exact (hlen a).2 (by rw [hsig, h7]; exact hl')
    · rw [hp, bindAll_append hk]
      have h22 : ∀ x, c.out.contains x = false → upd (bindAll (fun _ => .imm 0) pre' pre) p.x (.ptr a) x = bindAll (bindAll (fun _ => .imm 0) pre' pre) mid ws x := fun x hx => by
        have hx' : ∀ y, y ∈ q.c :: q.xs → x ≠ y := fun y hy h' => by
          subst h'
          rcases List.mem_cons.1 hy with h' | h'
          · rw [h', h15.1] at hx; cases hx
          · rw [h15.2 x h'] at hx; cases hx
        rw [upd_ne _ _ (by rw [h13]; exact hx' _ (List.mem_cons_self ..)), bindAll_ne fun r hr h' => hx' _ (List.mem_cons_of_mem _ (hmid r hr)) h'.symm]
      refine ⟨fun x hx => ?_, fun q' hq' => ?_⟩
      · simp only [bindAll]; exact Near.bindAll (Z := c.out) h22 x hx
      · cases hq'
        simp only [bindAll]; rw [bindAll_ne fun r hr => (hpost r hr).1, ← h13]; simp

/-- **Closures that aren't made change nothing a program does,** whatever it's given: each run of a function that has its name in both is one of the old program's, in as many steps, that
enters what it applies. -/
theorem unmade_ok (h : Unmade P Q specs) (hW : Wide Q.toWorld) (n : Nat) : NamedOk P Q specs n ∧ CopyOk P Q specs n := by
  induction n using Nat.strongRecOn with
  | _ n ih => exact ⟨named_step h hW (fun m hm => (ih m hm).1) fun m hm => (ih m hm).2, copy_step h hW (fun m hm => (ih m hm).1) fun m hm => (ih m hm).2⟩

/-- So whatever a call comes to, the old program's comes to as well. -/
theorem unmade_same (h : Unmade P Q specs) (hW : Wide Q.toWorld) (hA : Applies P) {f H vs H' v} (hf : (specs.all fun s => s.copy != f) = true) (hB : Bounded H)
    (hr : Run Q n (.call f H vs) (.ok H' v)) : ∃ m, Run P m (.call f H vs) (.ok H' v) := ((unmade_ok h hW n).1 hf hr (by simp) hB).plain hA

/-- And it ends where the old program's does, if what that applies counts as its own. -/
theorem unmade_ends (h : Unmade P Q specs) (hW : Wide Q.toWorld) {f H vs} (hf : (specs.all fun s => s.copy != f) = true) (hB : Bounded H)
    (he : Ends (RunA P) (.call f H vs)) : Ends (Run Q) (.call f H vs) := by
  obtain ⟨N, hN⟩ := he
  exact ⟨N, fun n hr => hN n ((unmade_ok h hW n).1 hf hr (by simp) hB)⟩

end

end Own

#print axioms Own.unmade_ok
#print axioms Own.unmade_same
#print axioms Own.unmade_ends
