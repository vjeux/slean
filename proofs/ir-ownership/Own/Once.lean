import Own.LoopProg

/-! # What is held once needs not be asked about

A C function that writes into an array asks first whether anything else holds it. `Q` is `P`, where some calls of such a function go to a second form
of it, which takes its array held once and does not ask. Where the first check accepts `Q`'s code, each of these calls gives what the second form
asks for (`safe`), and a run of `Q` is one of `P`, step by step (`once_ok`). -/

namespace Own

section
variable (second : String → Option String) (xs : List Nat)

/-- A call whose result has one of the numbers `xs` goes to the second form of what it calls, if that has one. -/
def onceE (x : Nat) : Expr → Expr
  | .call f ys => .call (if xs.contains x then (second f).getD f else f) ys
  | e => e

mutual
/-- The same in all of a function's code. -/
def onceB : Body → Body
  | .mk is t => .mk (onceI is) (onceT t)
def onceI : List Instr → List Instr
  | [] => []
  | i :: is => once1 i :: onceI is
def once1 : Instr → Instr
  | .vdecl x o e => .vdecl x o (onceE second xs x e)
  | .jdecl j ps b => .jdecl j ps (onceB b)
  | .set x i y => .set x i y
  | .setTag x k => .setTag x k
  | .sset x k y => .sset x k y
  | .inc x n => .inc x n
  | .dec x n => .dec x n
  | .del x => .del x
def onceT : Term → Term
  | .case x as => .case x (onceAs as)
  | .ret a => .ret a
  | .jmp j ys => .jmp j ys
  | .unreachable => .unreachable
def onceAs : List Alt → List Alt
  | [] => []
  | a :: as => onceA a :: onceAs as
def onceA : Alt → Alt
  | .ctor k r b => .ctor k r (onceB b)
  | .default b => .default (onceB b)
end

def onceBlock (b : Block) : Block := ⟨b.j, b.params, onceB second xs b.body⟩

theorem once_is (b : Body) : (onceB second xs b).is = onceI second xs b.is := by cases b; simp [onceB, Body.is]
theorem once_tm (b : Body) : (onceB second xs b).tm = onceT second xs b.tm := by cases b; simp [onceB, Body.tm]

mutual
theorem once_blocksB : ∀ b : Body, blocksB (onceB second xs b) = (blocksB b).map (onceBlock second xs)
  | .mk is t => by simp only [onceB, blocksB, List.map_append, once_blocksI is, once_blocksT t]
theorem once_blocksI : ∀ is : List Instr, blocksI (onceI second xs is) = (blocksI is).map (onceBlock second xs)
  | [] => by simp [onceI, blocksI]
  | .jdecl j ps b :: is => by
    simp only [onceI, once1, blocksI, List.map_cons, List.map_append, once_blocksI is, once_blocksB b, onceBlock]
  | .vdecl .. :: is | .set .. :: is | .setTag .. :: is | .sset .. :: is | .inc .. :: is | .dec .. :: is | .del .. :: is => by
    simp only [onceI, once1, blocksI, once_blocksI is]
theorem once_blocksT : ∀ t : Term, blocksT (onceT second xs t) = (blocksT t).map (onceBlock second xs)
  | .case x as => by simp only [onceT, blocksT, once_blocksAs as]
  | .ret _ | .jmp .. | .unreachable => by simp [onceT, blocksT]
theorem once_blocksAs : ∀ as : List Alt, blocksA (onceAs second xs as) = (blocksA as).map (onceBlock second xs)
  | [] => by simp [onceAs, blocksA]
  | .ctor _ _ b :: as => by simp only [onceAs, onceA, blocksA, List.map_append, once_blocksB b, once_blocksAs as]
  | .default b :: as => by simp only [onceAs, onceA, blocksA, List.map_append, once_blocksB b, once_blocksAs as]
end

theorem once_find {b : Body} {j b'} (h : (blocksB (onceB second xs b)).find? (·.j == j) = some b') :
    ∃ b1, (blocksB b).find? (·.j == j) = some b1 ∧ b' = onceBlock second xs b1 := by
  rw [once_blocksB, List.find?_map] at h
  have e : ((fun b : Block => b.j == j) ∘ onceBlock second xs) = fun b => b.j == j := by funext b; rfl
  rw [e, Option.map_eq_some_iff] at h
  obtain ⟨b1, h1, h2⟩ := h; exact ⟨b1, h1, h2.symm⟩

theorem once_pick {k} : ∀ {as : List Alt}, pick k (onceAs second xs as) = (pick k as).map (onceA second xs)
  | [] => by simp [onceAs, pick]
  | .ctor k' r b :: as => by
    simp only [onceAs, onceA, pick]; split
    · simp [onceA]
    · exact once_pick
  | .default b :: as => by
    simp only [onceAs, onceA, pick, once_pick (as := as)]
    cases pick k as <;> simp [onceA]
end

/-- `f'` is `f` for what is held once: it takes as many, of the same sorts, and whatever it does, given that, `f` does as well, which asks for
nothing held once. (Of one that only reads an array it's the function itself, which promises to leave the array untouched.) -/
structure Second (w : World) (f f' : String) : Prop where
  length : (w.sig f').params.length = (w.sig f).params.length
  args : ∀ vs, argsOk (w.sig f').params vs = argsOk (w.sig f).params vs
  any : ∀ vs, heldV (w.sig f).params vs = []
  does : ∀ {H vs H' v}, HeldIn H (heldV (w.sig f').params vs) → w.extern f' H vs H' v → w.extern f H vs H' v

/-- `Q` is `P`, where in each function some calls go to second forms. -/
structure Asked (second : String → Option String) (P Q : Prog) : Prop where
  world : SameWorld P Q
  forms : ∀ f f', second f = some f' → P.fns f = none ∧ P.fns f' = none ∧ Second P.toWorld f f'
  fns : ∀ f, (P.fns f = none ∧ Q.fns f = none) ∨
    ∃ g g' xs, P.fns f = some g ∧ Q.fns f = some g' ∧ g'.sig = g.sig ∧ g'.body = onceB second xs g.body

section
variable {second : String → Option String} {P Q : Prog}

/-- **A run of the new code that doesn't go bad is one of the old:** as long, with the same result and the same objects in memory. -/
theorem in_old_code (h : Asked second P Q) {C D : CallsDo}
    (hC : ∀ {n f0 f H vs r}, (f = f0 ∨ second f0 = some f) → C n f H vs r → r ≠ .bad → D n f0 H vs r)
    {g' : Fn} {n H e is' t' r} (hr : Code Q C g' n H e is' t' r) :
    ∀ g xs is t, g'.sig = g.sig → g'.body = onceB second xs g.body → is' = onceI second xs is → t' = onceT second xs t →
      r ≠ .bad → Code P D g n H e is t r := by
  have happ : Q.apply = P.apply := by rw [h.world]
  -- the first instruction, and what comes after it
  have cons : ∀ {xs j js is}, j :: js = onceI second xs is → ∃ i is0, is = i :: is0 ∧ j = once1 second xs i ∧ js = onceI second xs is0 := by
    intro xs j js is e
    cases is with
    | nil => simp [onceI] at e
    | cons i is0 => simp only [onceI, List.cons.injEq] at e; exact ⟨i, is0, rfl, e.1, e.2⟩
  have nil : ∀ {xs is}, [] = onceI second xs is → is = [] := by
    intro xs is e; cases is with
    | nil => rfl
    | cons => simp [onceI] at e
  -- a `let` that isn't a call is the old one
  have lets : ∀ {xs x o ex i}, Instr.vdecl x o ex = once1 second xs i → (∀ f ys, ex ≠ .call f ys) → i = .vdecl x o ex := by
    intro xs x o ex i e hn
    cases i <;> simp only [once1, Instr.vdecl.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    rename_i ex'
    cases ex' <;> simp only [onceE] at e <;> first | exact absurd e (hn _ _) | rw [e]
  -- one that is a call is a call of the same function, or of what it stands for
  have calls : ∀ {xs x o f ys i}, Instr.vdecl x o (.call f ys) = once1 second xs i →
      ∃ f0, i = .vdecl x o (.call f0 ys) ∧ (f = f0 ∨ second f0 = some f) := by
    intro xs x o f ys i e
    cases i <;> simp only [once1, Instr.vdecl.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    rename_i ex'
    cases ex' <;> simp only [onceE, reduceCtorEq, Expr.call.injEq] at e
    rename_i f0 ys0
    obtain ⟨e, rfl⟩ := e
    refine ⟨f0, rfl, ?_⟩
    split at e
    · cases h1 : second f0 with
      | none => rw [h1] at e; exact .inl e
      | some f1 => rw [h1] at e; exact .inr (by rw [e]; rfl)
    · exact .inl e
  induction hr with
  | stop => intro _ _ _ _ _ _ _ _ _; exact .stop
  | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad | caseBad =>
    intro _ _ _ _ _ _ _ _ hb; exact absurd rfl hb
  | confused hx =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    rw [lets e (fun f ys e => by subst e; cases hx)]; exact .confused (eval_world h.world hx)
  | mistyped hx hv =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    rw [lets e (fun f ys e => by subst e; cases hx)]; exact .mistyped (eval_world h.world hx) hv
  | bind hx ho _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    rw [lets e (fun f ys e => by subst e; cases hx)]; exact .bind (eval_world h.world hx) ho (ih g xs is0 t h1 h2 hj ht hb)
  | callConfused hc =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    obtain ⟨f0, rfl, hf⟩ := calls e
    exact .callConfused (hC hf hc (by simp))
  | callMore hc =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    obtain ⟨f0, rfl, hf⟩ := calls e
    exact .callMore (hC hf hc (by simp))
  | call hc ho _ ih2 =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    obtain ⟨f0, rfl, hf⟩ := calls e
    exact .call (hC hf hc (by simp)) ho (ih2 g xs is0 t h1 h2 hj ht hb)
  | callMistyped hc hv =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    obtain ⟨f0, rfl, hf⟩ := calls e
    exact .callMistyped (hC hf hc (by simp)) hv
  | apply hx ho _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    rw [lets e (fun f ys e => by cases e)]; exact .apply (by rw [← happ]; exact hx) ho (ih g xs is0 t h1 h2 hj ht hb)
  | applyMistyped hx hv =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    rw [lets e (fun f ys e => by cases e)]; exact .applyMistyped (by rw [← happ]; exact hx) hv
  | jdecl _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.jdecl.injEq] at e
    exact .jdecl (ih g xs is0 t h1 h2 hj ht hb)
  | set hx hc h0 hn _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.set.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact .set hx hc h0 hn (ih g xs is0 t h1 h2 hj ht hb)
  | setConfused hx =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.set.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact .setConfused hx
  | setTag hx hc h0 _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.setTag.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .setTag hx hc h0 (ih g xs is0 t h1 h2 hj ht hb)
  | setTagImm hx =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.setTag.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .setTagImm hx
  | sset hx hc h0 hy hw _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.sset.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact .sset hx hc h0 hy hw (ih g xs is0 t h1 h2 hj ht hb)
  | ssetConfused hy =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.sset.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact .ssetConfused hy
  | ssetImm hx =>
    intro g xs is t _ _ hi _ _
    obtain ⟨i, is0, rfl, e, _⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.sset.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact .ssetImm hx
  | incImm hx _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.inc.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .incImm hx (ih g xs is0 t h1 h2 hj ht hb)
  | incPers hx hc h0 _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.inc.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .incPers hx hc h0 (ih g xs is0 t h1 h2 hj ht hb)
  | inc hx hc h0 _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.inc.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .inc hx hc h0 (ih g xs is0 t h1 h2 hj ht hb)
  | dec hd _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.dec.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .dec hd (ih g xs is0 t h1 h2 hj ht hb)
  | delImm hx _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.del.injEq] at e
    subst e
    exact .delImm hx (ih g xs is0 t h1 h2 hj ht hb)
  | del hx hc h0 _ ih =>
    intro g xs is t h1 h2 hi ht hb
    obtain ⟨i, is0, rfl, e, hj⟩ := cons hi
    cases i <;> simp only [once1, reduceCtorEq, Instr.del.injEq] at e
    subst e
    exact .del hx hc h0 (ih g xs is0 t h1 h2 hj ht hb)
  | ret hv =>
    intro g xs is t h1 _ hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.ret.injEq] at ht
    subst ht
    exact .ret (by rw [← h1]; exact hv)
  | retConfused hv h0 =>
    intro g xs is t h1 _ hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.ret.injEq] at ht
    subst ht
    exact .retConfused hv (by rw [← h1]; exact h0)
  | unreachable =>
    intro g xs is t _ _ hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq] at ht
    exact .unreachable
  | @jmp N H e j ys b r hj hl _ ih =>
    intro g xs is t h1 h2 hi ht hb
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.jmp.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [h2] at hj
    obtain ⟨b1, h3, rfl⟩ := once_find _ _ hj
    exact .jmp h3 hl (ih g xs _ _ h1 h2 (by simp only [onceBlock, once_is]) (by simp only [onceBlock, once_tm]) hb)
  | @lost H e j ys hj =>
    intro g xs is t _ h2 hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.jmp.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    refine .lost fun b hb => ?_
    refine hj (onceBlock second xs b) ?_
    rw [h2, once_blocksB, List.find?_map]
    have e : ((fun b : Block => b.j == j) ∘ onceBlock second xs) = fun b => b.j == j := by funext b; rfl
    rw [e, hb]; rfl
  | caseCtor ht' hp _ ih =>
    intro g xs is t h1 h2 hi ht hb
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.case.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [once_pick, Option.map_eq_some_iff] at hp
    obtain ⟨a, h3, h4⟩ := hp
    cases a <;> simp only [onceA, reduceCtorEq, Alt.ctor.injEq] at h4
    obtain ⟨rfl, rfl, rfl⟩ := h4
    exact .caseCtor ht' h3 (ih g xs _ _ h1 h2 (once_is ..) (once_tm ..) hb)
  | caseDefault ht' hp _ ih =>
    intro g xs is t h1 h2 hi ht hb
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.case.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [once_pick, Option.map_eq_some_iff] at hp
    obtain ⟨a, h3, h4⟩ := hp
    cases a <;> simp only [onceA, reduceCtorEq, Alt.default.injEq] at h4
    subst h4
    exact .caseDefault ht' h3 (ih g xs _ _ h1 h2 (once_is ..) (once_tm ..) hb)
  | caseNone ht' hp =>
    intro g xs is t _ _ hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.case.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [once_pick, Option.map_eq_none_iff] at hp
    exact .caseNone ht' hp
  | caseKind ht' hp hne =>
    intro g xs is t _ _ hi ht _
    cases nil hi
    cases t <;> simp only [onceT, reduceCtorEq, Term.case.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [once_pick, Option.map_eq_some_iff] at hp
    obtain ⟨a, h3, h4⟩ := hp
    cases a <;> simp only [onceA, reduceCtorEq, Alt.ctor.injEq] at h4
    obtain ⟨rfl, rfl, rfl⟩ := h4
    exact .caseKind ht' h3 hne

/-- A call of a function without code that's made of a second form is one of the first. -/
theorem in_first (h : Asked second P Q) {n f0 f H vs r} (hf : second f0 = some f) (hr : Run P n (.call f H vs) r) (hb : r ≠ .bad) : Run P n (.call f0 H vs) r := by
  obtain ⟨h1, h2, h3⟩ := h.forms f0 f hf
  cases hr with
  | stop => exact .stop
  | fn hg => rw [h2] at hg; cases hg
  | dangling | unheld => exact absurd rfl hb
  | misgiven ha => exact .misgiven (by rw [← h3.args]; exact ha)
  | miscounted hl => exact .miscounted (by rw [← h3.length]; exact hl)
  | extern _ ha hl hh hx =>
    exact .extern h1 (by rw [← h3.args]; exact ha) (by rw [← h3.length]; exact hl) (by rw [h3.any]; intro a hm; cases hm) (h3.does hh hx)

/-- **A call in the new program that doesn't go bad is one in the old:** as long, with the same result and the same objects in memory. -/
theorem in_old (h : Asked second P Q) {f H vs r} (n) (hr : Run Q n (.call f H vs) r) (hb : r ≠ .bad) : Run P n (.call f H vs) r := by
  have hsig : Q.sig = P.sig := by rw [h.world]
  have hext : Q.extern = P.extern := by rw [h.world]
  induction n using Nat.strongRecOn generalizing f H vs r with
  | _ n ih =>
    cases hr with
    | stop => exact .stop
    | @fn N _ _ _ g' _ hf hl ha hr =>
      rcases h.fns f with ⟨_, h1⟩ | ⟨g, g1, xs, h1, h2, h3, h4⟩
      · rw [h1] at hf; cases hf
      · rw [h2] at hf; cases hf
        have key := in_old_code (C := fun k f H vs r => k ≤ N ∧ Run Q k (.call f H vs) r) (D := Calls P) h (fun {k f0 f H vs r} hf hc hb => by
          have := ih k (by omega) hc.2 hb
          rcases hf with e | hf
          · subst e; exact this
          · exact in_first h hf this hb) (hr.within (Nat.le_refl _)) g xs _ _ h3 h4 (by rw [h4, once_is]) (by rw [h4, once_tm]) hb
        rw [h3] at hl key
        exact .fn h1 hl (by rw [← hsig]; exact ha) key.run
    | dangling | unheld => exact absurd rfl hb
    | misgiven ha => exact .misgiven (by rw [← hsig]; exact ha)
    | miscounted hl => exact .miscounted (by rw [← hsig]; exact hl)
    | extern hf ha hl hh hx =>
      have h1 : P.fns f = none := by
        rcases h.fns f with ⟨h1, _⟩ | ⟨_, _, _, _, h2, _⟩
        · exact h1
        · rw [h2] at hf; cases hf
      exact .extern h1 (by rw [← hsig]; exact ha) (by rw [← hsig]; exact hl) (by rw [← hsig]; exact hh) (by rw [← hext]; exact hx)

end

/-! ## A whole program -/

section
variable {second : String → Option String} {P Q R : Prog}

theorem Consts.world {H W} (hw : SameWorld P Q) (h : Consts P H W) : Consts Q H W := by
  refine ⟨fun f a hf => h.pers f a (by rw [← hf, hw]), fun f a hf => h.held f a (by rw [← hf, hw])⟩

theorem Pre.world {H F top W ps vs} (hw : SameWorld P Q) (h : Pre P H F top W ps vs) : Pre Q H F top W ps vs :=
  { h with const := h.const.world hw }

/-- **What is held once needs not be asked about.** `P`: certified code; `Q`: the same with functions changed, each as the third check allows; `R`:
the same as `Q`, where some calls of C functions go to their second forms, which don't ask, and the first check has accepted each function with such
a call. Whatever a call does in `R`, given what its signature asks for, it does in `P`: the same result, the same objects in memory, and an end where
`P` ends. And it never goes bad: no second form is given anything that something else holds. -/
theorem once_ok (hP : ProgOk P) (hw : SameWorld P Q) (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ gr old new pl, Changed P Q f gr old new pl)
    (ha : Asked second Q R) (hR : ∀ f, R.fns f = Q.fns f ∨ ∀ g, R.fns f = some g → ∃ cert, FnOk R g cert)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run R n (.call f H vs) r) : (∃ m, n ≤ many * m ∧ Run P m (.call f H vs) r) ∧ r ≠ .bad ∧
      ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  have hw' : SameWorld P R := ha.world.trans hw
  have hsig : R.sig = P.sig := by rw [hw']
  -- what has no code in one has none in the others
  have noneQ : ∀ {f}, Q.fns f = none → R.fns f = none := fun {f} h => by
    rcases ha.fns f with ⟨_, h1⟩ | ⟨_, _, _, h1, _⟩
    · exact h1
    · rw [h] at h1; cases h1
  have noneR : ∀ {f}, R.fns f = none → P.fns f = none := fun {f} h => by
    have hQ : Q.fns f = none := by
      rcases ha.fns f with ⟨h1, _⟩ | ⟨_, _, _, _, h1, _⟩
      · exact h1
      · rw [h] at h1; cases h1
    rcases hc f with h1 | ⟨_, _, _, _, h1⟩
    · rw [← h1]; exact hQ
    · have := h1.now; rw [hQ] at this; cases this
  have hWR : WorldOk R := by
    refine ⟨fun hf hl hx hpre => ?_, fun hx hpre => ?_⟩
    · rw [hsig] at hl hpre ⊢
      exact hP.world.extern (noneR hf) hl (by rw [← show R.extern = P.extern by rw [hw']]; exact hx) (hpre.world hw'.symm)
    · exact hP.world.apply (by rw [← show R.apply = P.apply by rw [hw']]; exact hx) (hpre.world hw'.symm)
  -- a call that doesn't go bad is one of `Q`'s, and so one of `P`'s
  have old : ∀ {k f H vs r F top W}, (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs →
      Run R k (.call f H vs) r → r ≠ .bad → ∃ m, k ≤ many * m ∧ Run P m (.call f H vs) r :=
    fun hl hpre hr hb => code_ok hP hw hc hpre hl (in_old ha _ hr hb)
  have calls : ∀ n f H vs r, Run R n (.call f H vs) r → Safe R (.call f H vs) r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
    intro f H vs r hr
    -- one that the first check has said yes to, or without code
    have sig : ∀ g, R.fns f = some g → R.sig f = g.sig := fun g hg => by
      rcases ha.fns f with ⟨_, h1⟩ | ⟨g0, g1, _, h1, h2, h3, _⟩
      · rw [h1] at hg; cases hg
      · rw [h2] at hg; cases hg
        rw [h3, hsig]
        rcases hc f with h4 | ⟨_, _, _, _, h4⟩
        · exact hP.sig f g0 (by rw [← h4]; exact h1)
        · have := h4.now; rw [h1] at this; cases this
          rw [h4.parts.1.1]; exact hP.sig f _ h4.was
    have ok := fun (hf : ∀ g, R.fns f = some g → ∃ cert, FnOk R g cert) => safe_call hWR (fun g hg => ⟨sig g hg, hf g hg⟩) ih hr
    rcases hR f with e | h
    case inr => exact ok h
    rcases hc f with e1 | ⟨gr, old1, new, pl, h⟩
    · refine ok fun g hg => ?_
      obtain ⟨cert, h1, h2⟩ := hP.fns f g (by rw [← e1, ← e]; exact hg)
      exact ⟨cert, h1, by rw [hsig]; exact h2⟩
    · -- one that the third check has said yes to
      have h' : Changed P R f gr old1 new pl :=
        ⟨h.was, e.trans h.now, fun f hf => ⟨(h.alone f hf).1, noneQ (h.alone f hf).2.1, (h.alone f hf).2.2⟩,
          fun f hf => ⟨(h.unseeing f hf).1, noneQ (h.unseeing f hf).2.1, (h.unseeing f hf).2.2⟩, h.checked⟩
      intro F top W hl hpre
      rw [hsig] at hl hpre ⊢
      have hpre := hpre.world hw'.symm
      have hs := hP.sig f old1 h.was
      obtain ⟨m, _, h1⟩ := call_same hP hw' h' (has hP hw' h' n <| .of fun k hk f H vs r F top W hl hpre hr => by
        obtain ⟨m, h1, h2⟩ := old hl hpre hr (ih k hk f H vs r hr F top W (by rw [hsig]; exact hl) (by rw [hsig]; exact hpre.world hw')).1
        exact ⟨m, h1, h2⟩) (by rw [← hs]; exact hpre) (by rw [← hs]; exact hl) hr
      exact safe hP h1 F top W hl hpre
  have h1 := calls n f H vs r hrun F top W (by rw [hsig]; exact hl) (by rw [hsig]; exact hpre.world hw')
  rw [hsig] at h1
  exact ⟨old hl hpre hrun h1.1, h1⟩

end

/-! ## There is such a program

`f` makes an object and gives it to `set`, which gives back what it's given; in the new program to its second form. -/

namespace Example

def one : Param := ⟨0, false, true, false, false⟩
def sigs : List (String × Sig) := [("set", ⟨[one], true, false⟩), ("set once", ⟨[{ one with held := true }], true, true⟩)]
def body (g : String) : Body := .mk [.vdecl 1 true (.ctor (0, 1) true []), .vdecl 2 true (.call g [.var 1])] (.ret (.var 2))
def f (g : String) : Fn := ⟨⟨[], true, false⟩, sigs, body g⟩

/-- Every function without code gives back the one thing that it is given, and leaves everything as it was. -/
def world : World where
  extern _ H vs H' v := H' = H ∧ vs = [v]
  apply _ _ _ _ := False
  const _ := .imm 0
  interp _ := .imm 0
  lit _ _ := 0
  sig g := if g = "f" then (f "set").sig else if g = "set once" then ⟨[{ one with held := true }], true, true⟩ else ⟨[one], true, false⟩

def program (g : String) : Prog := { world with fns := fun h => if h = "f" then some (f g) else none }

theorem world_ok (g) : WorldOk (program g) := by
  refine ⟨fun {h H vs H' v F top W} hf _ hx hpre => ?_, fun h => h.elim⟩
  obtain ⟨rfl, rfl⟩ := hx
  have hne : h ≠ "f" := fun e => by simp [program, e] at hf
  have hp : ∃ q, (program g).sig h = ⟨[{ one with held := q }], true, q⟩ := by
    simp only [program, world, hne, ↓reduceIte]; split
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨q, hq⟩ := hp
  rw [hq] at hpre ⊢
  refine ⟨⟨F, top, fun _ => 0, hpre.inv.congr fun a => ?_, fun a c hc hne => (hpre.full a c hc hne).1, .refl _ _ _, fun a ha => ?_⟩, fun h1 a ha => ?_⟩
  · simp [ownedV, one]
  · obtain ⟨h1, _, _, h2, _⟩ := hpre.priv a ha
    exact ⟨h1, fun e => h2 (by simp [ownedV, one, e])⟩
  · subst h1; exact hpre.held a (by simp [heldV, one, ha])

theorem checked (g) (hg : g = "set" ∨ g = "set once") : FnOk (program g) (f g) [] := by
  have yes : ∀ {e : Except String Unit}, (match e with | .ok _ => true | _ => false) = true → e = .ok () := by
    intro e h; cases e <;> simp_all
  refine ⟨by rcases hg with rfl | rfl <;> exact yes (by decide +kernel), fun h σ hm => ?_⟩
  simp only [f, sigs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [program, world]

theorem asked : Asked (fun g => if g = "set" then some "set once" else none) (program "set") (program "set once") := by
  refine ⟨rfl, fun g g' h => ?_, fun g => ?_⟩
  · split at h
    · rename_i e; subst e; cases h
      exact ⟨by simp [program], by simp [program], by simp [program, world], fun vs => by cases vs <;> simp [program, world, argsOk, one],
        fun vs => by cases vs <;> simp [program, world, heldV, one], fun _ h => h⟩
    · cases h
  · by_cases e : g = "f"
    · exact .inr ⟨f "set", f "set once", [2], by simp [program, e], by simp [program, e], rfl, rfl⟩
    · exact .inl ⟨by simp [program, e], by simp [program, e]⟩

/-- All that `once_ok` asks for holds of it, and the new program runs to its end. -/
theorem runs : ∃ H v, Run (program "set once") 1 (.call "f" (fun _ => none) []) (.ok H v) ∧ ∃ m, 1 ≤ many * m ∧
    Run (program "set") m (.call "f" (fun _ => none) []) (.ok H v) := by
  have ok : ∀ g (hg : g = "set" ∨ g = "set once"), ProgOk (program g) := fun g hg =>
    ⟨world_ok g, fun h k hk => by simp only [program] at hk; split at hk <;> cases hk; rename_i e; simp [program, world, e, f],
      fun h k hk => by simp only [program] at hk; split at hk <;> cases hk; exact ⟨[], checked g hg⟩⟩
  have run : Run (program "set once") 1 (.call "f" (fun _ => none) []) (.ok (Heap.set (fun _ => none) 0 (some ⟨1, (0, 1), [], fun _ => 0⟩)) (.ptr 0)) := by
    refine .fn (g := f "set once") (by simp [program]) rfl rfl ?_
    refine .bind (.ctor (a := 0) (w := fun _ => 0) rfl) (fun _ => rfl) ?_
    refine .call (M := 0) (N := 0) (v := .ptr 0) (.extern (by simp [program]) (by simp [program, world, argsOk, one]) (by simp [program, world]) ?_ ⟨rfl, by simp [Env.arg]⟩)
      (fun _ => rfl) (.ret (fun _ => rfl))
    intro a ha
    simp [program, world, heldV, one, Env.arg] at ha
    subst ha; exact ⟨_, by simp; rfl, rfl⟩
  obtain ⟨⟨m, h1, h2⟩, _⟩ := once_ok (ok "set" (.inl rfl)) rfl (fun _ => .inl rfl) asked (fun g => .inr fun k hk => by
      simp only [program] at hk; split at hk <;> cases hk; exact ⟨[], checked _ (.inr rfl)⟩)
    (F := fun _ => []) (top := 0) (W := ⟨fun _ => 0, fun _ => False⟩) (by
      refine ⟨⟨fun a _ => rfl, fun a _ => rfl, fun a c h => (by cases h), fun a c h => (by cases h), fun a h => ?_, fun a c h => (by cases h)⟩,
        fun a c h => (by cases h), fun a h => ?_, ⟨fun g a h => (by cases h), fun g a h => (by cases h)⟩, fun a h => h.elim, fun a h => ?_⟩
      · simp [refs, sumTo, program, world, f, ownedV] at h
      · simp [program, world, f, borrowedV] at h
      · simp [program, world, f, heldV] at h) rfl run
  exact ⟨_, _, run, m, h1, h2⟩

end Example
end Own

#print axioms Own.once_ok
#print axioms Own.Example.runs
