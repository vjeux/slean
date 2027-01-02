import Own.Two

/-! # Functions under other names

An object can have a copy of another module's function, under a name of its own, which calls copies in turn. `P` is the program without them: a function of `Q`'s is the one
that `of` says, and calls by these names what that one calls. So whatever a call does in `Q` it does in `P`, in as many steps: it's the same code. -/

namespace Own

section
variable (of : String → String)

def callingE : Expr → Expr
  | .call f ys => .call (of f) ys
  | .pap f ys => .pap (of f) ys
  | e => e

mutual
def callingI : List Instr → List Instr
  | [] => []
  | .vdecl x o e :: is => .vdecl x o (callingE of e) :: callingI is
  | .jdecl j ps b :: is => .jdecl j ps (callingB b) :: callingI is
  | .set x i y :: is => .set x i y :: callingI is
  | .setTag x c :: is => .setTag x c :: callingI is
  | .sset x k y :: is => .sset x k y :: callingI is
  | .inc x n :: is => .inc x n :: callingI is
  | .dec x n :: is => .dec x n :: callingI is
  | .del x :: is => .del x :: callingI is
def callingA : List Alt → List Alt
  | [] => []
  | .ctor k r b :: as => .ctor k r (callingB b) :: callingA as
  | .default b :: as => .default (callingB b) :: callingA as
def callingT : Term → Term
  | .case x as => .case x (callingA as)
  | .ret a => .ret a
  | .jmp j ys => .jmp j ys
  | .unreachable => .unreachable
/-- `b`, with each function that it calls, or makes a closure of, by the name that `of` gives. -/
def callingB : Body → Body
  | .mk is t => .mk (callingI is) (callingT t)
end

def Fn.calling (g : Fn) : Fn := ⟨g.sig, g.callees.map fun (f, σ) => (of f, σ), callingB of g.body⟩

def Block.calling (b : Block) : Block := ⟨b.j, b.params, callingB of b.body⟩

theorem is_calling (b : Body) : (callingB of b).is = callingI of b.is := by cases b; rw [callingB]; rfl
theorem tm_calling (b : Body) : (callingB of b).tm = callingT of b.tm := by cases b; rw [callingB]; rfl

mutual
theorem blocksI_calling : ∀ is, blocksI (callingI of is) = (blocksI is).map (Block.calling of)
  | [] => by simp [callingI, blocksI]
  | .jdecl j ps b :: is => by simp [callingI, blocksI, blocksB_calling b, blocksI_calling is, Block.calling]
  | .vdecl .. :: is | .set .. :: is | .setTag .. :: is | .sset .. :: is | .inc .. :: is | .dec .. :: is | .del .. :: is => by
    simp [callingI, blocksI, blocksI_calling is]
theorem blocksA_calling : ∀ as, blocksA (callingA of as) = (blocksA as).map (Block.calling of)
  | [] => by simp [callingA, blocksA]
  | .ctor _ _ b :: as => by simp [callingA, blocksA, blocksB_calling b, blocksA_calling as]
  | .default b :: as => by simp [callingA, blocksA, blocksB_calling b, blocksA_calling as]
theorem blocksT_calling : ∀ t, blocksT (callingT of t) = (blocksT t).map (Block.calling of)
  | .case _ as => by simp [callingT, blocksT, blocksA_calling as]
  | .ret _ => by simp [callingT, blocksT]
  | .jmp .. => by simp [callingT, blocksT]
  | .unreachable => by simp [callingT, blocksT]
theorem blocksB_calling : ∀ b, blocksB (callingB of b) = (blocksB b).map (Block.calling of)
  | .mk is t => by simp [callingB, blocksB, blocksI_calling is, blocksT_calling t]
end

theorem block_calling {g : Fn} {j} : (blocksB (g.calling of).body).find? (·.j == j) = ((blocksB g.body).find? (·.j == j)).map (Block.calling of) := by
  simp only [Fn.calling, blocksB_calling, List.find?_map]
  rfl

def callingAlt : Alt → Alt
  | .ctor k r b => .ctor k r (callingB of b)
  | .default b => .default (callingB of b)

theorem pick_calling {k} : ∀ as, pick k (callingA of as) = (pick k as).map (callingAlt of)
  | [] => by simp [callingA, pick]
  | .ctor k' r b :: as => by
    simp only [callingA, pick]; split
    · rfl
    · exact pick_calling as
  | .default b :: as => by
    simp only [callingA, pick, pick_calling as]
    cases pick k as <;> rfl

end

/-- `Q` is `P` with functions beside it that are others' copies, by names of their own, and with calls that go to these. `of`: which function of `P` one of `Q` is. -/
structure Copies (P Q : Prog) (of : String → String) : Prop where
  world : SameWorld P Q
  /-- A copy's code is the function's, and what it calls are copies or the functions themselves. What has no code has no copy. -/
  fns : ∀ f, P.fns (of f) = (Q.fns f).map (Fn.calling of)
  none : ∀ f, Q.fns f = none → of f = f
  sig : ∀ f, P.sig (of f) = P.sig f
  /-- A closure of a copy does what one of the function does: to whoever looks at it the two are one. -/
  lit : ∀ f, P.lit (of f) = P.lit f
  closure : ∀ f, P.const ("closure " ++ of f) = P.const ("closure " ++ f)

section
variable {P Q : Prog} {of : String → String}

theorem eval_calling (h : Copies P Q of) {H e ex r} (hx : Eval Q H e ex r) : Eval P H e (callingE of ex) r := by
  have hx := eval_world h.world hx
  cases hx with
  | pap h1 => simp only [callingE]; rw [← h.lit]; exact .pap h1
  | papHeld h1 => simp only [callingE]; rw [← h.sig] at h1; exact .papHeld h1
  | papOnce => simp only [callingE]; rw [← h.closure]; exact .papOnce
  | imm => exact .imm
  | ctor h1 => exact .ctor h1
  | frame h1 => exact .frame h1
  | reuseNew h1 h2 h3 => exact .reuseNew h1 h2 h3
  | reuse h1 h2 h3 h4 h5 => exact .reuse h1 h2 h3 h4 h5
  | reuseBad h1 h2 => exact .reuseBad h1 h2
  | reuseNone h1 h2 => exact .reuseNone h1 h2
  | reuseOther h1 h2 h3 => exact .reuseOther h1 h2 h3
  | proj h1 h2 h3 => exact .proj h1 h2 h3
  | projDead h1 h2 => exact .projDead h1 h2
  | projNone h1 h2 h3 => exact .projNone h1 h2 h3
  | projImm h1 => exact .projImm h1
  | elem h1 h2 h3 h4 => exact .elem h1 h2 h3 h4
  | elemElse h1 h2 h3 h4 => exact .elemElse h1 h2 h3 h4
  | elemElseDead h1 h2 h3 h4 => exact .elemElseDead h1 h2 h3 h4
  | elemDead h1 h2 => exact .elemDead h1 h2
  | elemImm h1 => exact .elemImm h1
  | scalar h1 h2 => exact .scalar h1 h2
  | scalarImm h1 => exact .scalarImm h1
  | scalarNone h1 => exact .scalarNone h1
  | scalarDead h1 h2 => exact .scalarDead h1 h2
  | const => exact .const
  | interp => exact .interp
  | leaf h1 => exact .leaf h1
  | leafOnce => exact .leafOnce
  | boxed h1 h2 h3 => exact .boxed h1 h2 h3
  | boxedPtr h1 => exact .boxedPtr h1
  | unbox h1 h2 h3 => exact .unbox h1 h2 h3
  | unboxDead h1 h2 => exact .unboxDead h1 h2
  | unboxOther h1 h2 h3 => exact .unboxOther h1 h2 h3
  | unboxImm h1 => exact .unboxImm h1
  | num => exact .num
  | small h1 => exact .small h1
  | smallPtr h1 => exact .smallPtr h1
  | isShared h1 h2 => exact .isShared h1 h2
  | isSharedDead h1 h2 => exact .isSharedDead h1 h2
  | isSharedImm h1 => exact .isSharedImm h1

def Conf.calling (of : String → String) : Conf → Conf
  | .code g H e is t => .code (g.calling of) H e (callingI of is) (callingT of t)
  | .call f H vs => .call (of f) H vs

/-- **A program with copies does what it did without them:** each run is one of the program's whose functions they're copies of, in as many steps. -/
theorem copies_ok (h : Copies P Q of) {n c r} (hrun : Run Q n c r) : Run P n (c.calling of) r := by
  have hsig : Q.sig = P.sig := by rw [h.world]
  have hext : Q.extern = P.extern := by rw [h.world]
  have happ : Q.apply = P.apply := by rw [h.world]
  induction hrun with
  | stop => exact .stop
  | @fn N f H vs g r hf hl ha _ ih =>
    rw [hsig, ← h.sig] at ha
    have h1 := h.fns f; rw [hf] at h1
    refine .fn h1 hl ha ?_
    simp only [Conf.calling] at ih
    rw [show (g.calling of).body = callingB of g.body from rfl, is_calling, tm_calling]; exact ih
  | dangling ha hl hf hn => rw [hsig, ← h.sig] at ha hl; exact .dangling ha hl hf hn
  | misgiven ha => rw [hsig, ← h.sig] at ha; exact .misgiven ha
  | miscounted hl => rw [hsig, ← h.sig] at hl; exact .miscounted hl
  | @extern f H vs H' v hf ha hl hh hx =>
    have h1 := h.fns f; rw [hf] at h1
    rw [hsig, ← h.sig] at ha hl hh
    rw [hext, ← h.none f hf] at hx
    exact .extern h1 ha hl hh hx
  | @unheld f H vs hf ha hl hh =>
    have h1 := h.fns f; rw [hf] at h1
    rw [hsig, ← h.sig] at ha hl hh
    exact .unheld h1 ha hl hh
  | bad hx => exact .bad (eval_calling h hx)
  | confused hx => exact .confused (eval_calling h hx)
  | bind hx ho _ ih => exact .bind (eval_calling h hx) ho ih
  | callBad _ ih => exact .callBad ih
  | callConfused _ ih => exact .callConfused ih
  | callMore _ ih => exact .callMore ih
  | call _ ho _ ih1 ih2 => exact .call ih1 ho ih2
  | callMistyped _ hv ih => exact .callMistyped ih hv
  | apply hx ho _ ih => rw [happ] at hx; exact .apply hx ho ih
  | applyDangling hf hn => exact .applyDangling hf hn
  | applyMistyped hx hv => rw [happ] at hx; exact .applyMistyped hx hv
  | mistyped hx hv => exact .mistyped (eval_calling h hx) hv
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
  | @jmp N fn H e j ys b r hb hl _ ih =>
    refine .jmp (b := b.calling of) (by rw [block_calling, hb]; rfl) hl ?_
    simp only [Conf.calling] at ih
    rw [show (b.calling of).body = callingB of b.body from rfl, is_calling, tm_calling]; exact ih
  | @lost fn H e j ys hb =>
    refine .lost fun b h1 => ?_
    rw [block_calling, Option.map_eq_some_iff] at h1
    obtain ⟨b', h2, h3⟩ := h1
    rw [← h3]; exact hb b' h2
  | caseBad h1 h2 => exact .caseBad h1 h2
  | @caseCtor N fn H e x as p k b r ht hp _ ih =>
    refine .caseCtor ht (b := callingB of b) (by rw [pick_calling, hp]; rfl) ?_
    rw [is_calling, tm_calling]; exact ih
  | @caseDefault N fn H e x as t p b r ht hp _ ih =>
    refine .caseDefault ht (b := callingB of b) (by rw [pick_calling, hp]; rfl) ?_
    rw [is_calling, tm_calling]; exact ih
  | caseNone ht hp => exact .caseNone ht (by rw [pick_calling, hp]; rfl)
  | caseKind ht hp hn => exact .caseKind ht (by rw [pick_calling, hp]; rfl) hn

end
end Own

#print axioms Own.copies_ok
