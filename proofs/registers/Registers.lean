/-!
# Registers and slots, checked

The compiler's code generator writes a function for a machine with any number of registers: each instruction says which of these
*variables* it reads and writes. The register allocator then gives each of them a *place*, a register of the machine or slots of the
stack frame, and puts moves between the instructions. This file says when that's right, by a check of the result alone, and proves
that whatever the checked code does on the machine is what the function meant (`Registers.runs_as_meant`).

`check` needs to be told what each block can rely on where it begins (`Facts`). Who finds that out isn't trusted: any list will do that
the check accepts.
-/

namespace Registers

/-- Where a value can be: a register of the machine, or `size` slots of the frame from the slot `n` on. -/
inductive Place where
  | reg (n : Nat)
  | slot (n size : Nat)
  deriving DecidableEq, Repr

/-- Whether two places have something in common, so that who writes to one spoils the other. -/
def Place.meets : Place → Place → Bool
  | .reg a, .reg b => a == b
  | .slot a m, .slot b n => (a == b && m == n) || (a < b + n && b < a + m)
  | _, _ => false

theorem Place.meets_self (p : Place) : p.meets p = true := by cases p <;> simp [Place.meets]

/-- What an instruction asks of the place of a variable. A register's number is 64 times its kind's (integers, floats) and its own.
`under n`: one of the first `n` of its kind; `like k`: where the instruction's `k`th read is, whose register it works in. -/
inductive Ask where
  | any | reg | slot
  | fixed (n : Nat)
  | under (n : Nat)
  | like (k : Nat)
  deriving DecidableEq, Repr

/-- What an instruction reads: a variable, and the place that it was given. `late`: maybe only once the instruction has written. -/
structure Use where
  var : Nat
  place : Place
  late : Bool
  kind : Nat
  asks : Ask
  deriving DecidableEq, Repr

/-- What an instruction writes. `early`: maybe before it has read all that it reads. -/
structure Def where
  var : Nat
  place : Place
  early : Bool
  kind : Nat
  asks : Ask
  deriving DecidableEq, Repr

/-- An instruction: `id` says which one, `spoiled` are the places that it leaves with anything. -/
structure Inst where
  id : Nat
  uses : List Use
  defs : List Def
  spoiled : List Place
  deriving Repr

inductive Step where
  | move (src dst : Place)
  | inst (i : Inst)
  deriving Repr

/-- A way from a block to the block `to`, each of whose own variables gets the value of another as it's gone: `(its, other)`. -/
structure Edge where
  to : Nat
  gives : List (Nat × Nat)
  deriving Repr

structure Block where
  steps : List Step
  next : List Edge
  deriving Repr

/-- A function begins with its block 0. `regs`: the registers that may hold variables; `slots`: how many the frame has. -/
structure Func where
  regs : List Nat
  slots : Nat
  blocks : List Block
  deriving Repr

/-! ## What the function means, and what the machine does

`act id xs w` is what the instruction `id` does once it has read `xs`, in the world `w` (memory, whatever a call sees): what it writes,
the world after it, and which way it goes if its block ends with it. Both machines are given the same. -/

abbrev Act (Val World : Type) := Nat → List Val → World → (Nat → Val) × World × Nat

variable {Val World : Type}

/-- The values of the variables after the definitions `ds`, whose `k`th gets `ys k`. -/
def define (vs : Nat → Val) : List Def → (Nat → Val) → Nat → Val
  | [], _ => vs
  | d :: ds, ys => fun v => if v = d.var then ys 0 else define vs ds (fun k => ys (k + 1)) v

/-- The variable whose value `v` has after the way `e`. -/
def Edge.source (e : Edge) (v : Nat) : Nat := (e.gives.lookup v).getD v

/-- What was read by which instruction, in order. -/
abbrev Trace (Val : Type) := List (Nat × List Val)

/-- The function as it's meant: a run of `n` steps from the steps `ss` of a block with the ways `next`, with the variables' values `vs`,
the world `w` and the way `k` chosen last. `end_`: there's no such way, so the function has returned. -/
inductive Means (f : Func) (act : Act Val World) :
    Nat → List Step → List Edge → (Nat → Val) → World → Nat → Trace Val → World → Prop
  | stop : Means f act 0 ss next vs w k [] w
  | end_ : next[k]? = none → Means f act n [] next vs w k [] w
  | move : Means f act n ss next vs w k t w' → Means f act (n + 1) (.move a b :: ss) next vs w k t w'
  | inst : Means f act n ss next (define vs i.defs (act i.id (i.uses.map (vs ·.var)) w).1) (act i.id (i.uses.map (vs ·.var)) w).2.1
        (act i.id (i.uses.map (vs ·.var)) w).2.2 t w' →
      Means f act (n + 1) (.inst i :: ss) next vs w k ((i.id, i.uses.map (vs ·.var)) :: t) w'
  | goes : next[k]? = some e → f.blocks[e.to]? = some b → Means f act n b.steps b.next (fun v => vs (e.source v)) w 0 t w' →
      Means f act (n + 1) [] next vs w k t w'

/-- `m'` is `m` but for what meets one of the places `ps`: there it's anything. -/
def Spoiled (ps : List Place) (m m' : Place → Val) : Prop := ∀ q, (∀ p ∈ ps, p.meets q = false) → m' q = m q

/-- The places that may have been written when `i` reads `u`: by what it writes early, and for a late one by all of it. -/
def Inst.before (i : Inst) (u : Use) : List Place :=
  if u.late then i.defs.map (·.place) ++ i.spoiled else (i.defs.filter (·.early)).map (·.place)

/-- `i` reads the values `xs`, each at some time: what's written before may be there already. -/
def Reads (i : Inst) (m : Place → Val) (xs : List Val) : Prop :=
  xs.length = i.uses.length ∧
  ∀ (k : Nat) u x, i.uses[k]? = some u → xs[k]? = some x → ∃ m', Spoiled (i.before u) m m' ∧ x = m' u.place

/-- The memory `m'` after `i` has written `ys`: what was written to a place is there, unless something else was written over it. -/
def Writes (i : Inst) (m : Place → Val) (ys : Nat → Val) (m' : Place → Val) : Prop :=
  Spoiled (i.defs.map (·.place) ++ i.spoiled) m m' ∧
  ∀ k d, i.defs[k]? = some d → (∀ p ∈ i.spoiled, p.meets d.place = false) →
    (∀ l d', i.defs[l]? = some d' → l ≠ k → d'.place.meets d.place = false) → m' d.place = ys k

/-- The code on the machine: the same with what's at the places, and with the moves. -/
inductive Runs (f : Func) (act : Act Val World) :
    Nat → List Step → List Edge → (Place → Val) → World → Nat → Trace Val → World → Prop
  | stop : Runs f act 0 ss next m w k [] w
  | end_ : next[k]? = none → Runs f act n [] next m w k [] w
  | move : m' b = m a → Spoiled [b] m m' → Runs f act n ss next m' w k t w' → Runs f act (n + 1) (.move a b :: ss) next m w k t w'
  | inst : Reads i m xs → Writes i m (act i.id xs w).1 m' →
      Runs f act n ss next m' (act i.id xs w).2.1 (act i.id xs w).2.2 t w' →
      Runs f act (n + 1) (.inst i :: ss) next m w k ((i.id, xs) :: t) w'
  | goes : next[k]? = some e → f.blocks[e.to]? = some b → Runs f act n b.steps b.next m w 0 t w' → Runs f act (n + 1) [] next m w k t w'

/-! ## Where a variable can be

An instruction has a form for its operands' places only where it asks for them, and the machine has no move between two slots or
between registers of two kinds. -/

def Place.isReg : Place → Bool
  | .reg _ => true
  | .slot _ _ => false

/-- Whether a variable of the kind `kind` may be at `p`: in a register of its kind that may hold variables, or in the frame. -/
def Func.has (f : Func) (kind : Nat) : Place → Bool
  | .reg n => f.regs.contains n && n / 64 == kind
  | .slot n size => 0 < size && n + size ≤ f.slots

/-- Whether an instruction that reads at the places `reads` can have a variable of the kind `kind` at `p`. -/
def Func.allows (f : Func) (reads : List Place) (kind : Nat) (p : Place) : Ask → Bool
  | .any => f.has kind p
  | .reg => p.isReg && f.has kind p
  | .slot => !p.isReg && f.has kind p
  | .fixed n => p == .reg n && n / 64 == kind
  | .under n => f.has kind p && match p with | .reg r => r % 64 < n | .slot _ _ => false
  | .like k => p.isReg && f.has kind p && reads[k]? == some p

/-- Whether the machine has the step at all. -/
def Func.forms (f : Func) : Step → Bool
  | .move (.reg a) b => f.has (a / 64) (.reg a) && f.has (a / 64) b
  | .move a (.reg b) => f.has (b / 64) a && f.has (b / 64) (.reg b)
  | .move (.slot _ _) (.slot _ _) => false
  | .inst i =>
    i.uses.all (fun u => f.allows (i.uses.map (·.place)) u.kind u.place u.asks) &&
    i.defs.all (fun d => f.allows (i.uses.map (·.place)) d.kind d.place d.asks)

/-! ## The check

It goes from the end of a block to its beginning and asks what has to be known there, so that each instruction reads what it should:
so many facts as there are live variables. -/

/-- Where the values of variables are: `(p, v)` says that `v`'s is at `p`. -/
abbrev Facts := List (Place × Nat)

/-- Whether nothing that `ps` names meets `q`. -/
def spares (ps : List Place) (q : Place) : Bool := ps.all fun p => !p.meets q

/-- Whether no two of the definitions `ds` write one variable, or places that meet. -/
def apart : List Def → Bool
  | [] => true
  | d :: ds => ds.all (fun e => e.var != d.var && !e.place.meets d.place && !d.place.meets e.place) && apart ds

/-- Whether `i` can be run with its places, whatever is there: it doesn't write over what it still reads, nor twice to one place. -/
def Inst.fits (i : Inst) : Bool :=
  i.uses.all (fun u => spares (i.before u) u.place) && apart i.defs && i.defs.all (fun d => spares i.spoiled d.place)

/-- Whether the fact `x` is so after `i` because `i` wrote it. -/
def Inst.makes (i : Inst) (x : Place × Nat) : Bool := i.defs.any fun d => d.place == x.1 && d.var == x.2

/-- Whether `i` leaves the fact `x` alone. -/
def Inst.leaves (i : Inst) (x : Place × Nat) : Bool :=
  spares i.spoiled x.1 && i.defs.all fun d => !d.place.meets x.1 && d.var != x.2

/-- What has to be so before a step for `need` to be so after it, and for it to read what it should. `none`: nothing would do. -/
def before (need : Facts) : Step → Option Facts
  | .move a b =>
    if need.all fun x => x.1 == b || !b.meets x.1 then some (need.map fun x => if x.1 == b then (a, x.2) else x) else none
  | .inst i =>
    if i.fits && need.all fun x => i.makes x || i.leaves x then
      some (i.uses.map (fun u => (u.place, u.var)) ++ need.filter fun x => !i.makes x)
    else none

/-- The same for the steps `ss`. -/
def beforeAll (need : Facts) : List Step → Option Facts
  | [] => some need
  | s :: ss => (beforeAll need ss).bind (before · s)

/-- What has to be so at the end of a block with the ways `next` for each block to have what it relies on. -/
def ends (known : List Facts) (next : List Edge) : Facts :=
  next.flatMap fun e => ((known[e.to]?).getD []).map fun x => (x.1, e.source x.2)

/-- Whether the places of `f`'s variables are right, `known` being what each block relies on; the first one on nothing. -/
def check (f : Func) (known : List Facts) : Bool :=
  (known[0]?).getD [] == [] && f.blocks.length == known.length &&
  (f.blocks.zip known).all fun (b, fs) =>
    b.steps.all f.forms &&
    match beforeAll (ends known b.next) b.steps with
    | none => false
    | some need => need.all fs.contains

/-! ## The proof -/

/-- What `fs` says is so. -/
def Holds (fs : Facts) (vs : Nat → Val) (m : Place → Val) : Prop := ∀ p v, (p, v) ∈ fs → m p = vs v

theorem spares_iff {ps : List Place} {q} : spares ps q = true ↔ ∀ p ∈ ps, p.meets q = false := by
  simp [spares, List.all_eq_true]

theorem before_move {need fs : Facts} {vs : Nat → Val} {m m' : Place → Val} (hn : before need (.move a b) = some fs)
    (h : Holds fs vs m) (hb : m' b = m a) (hs : Spoiled [b] m m') : Holds need vs m' := by
  simp only [before] at hn
  split at hn
  case isFalse => simp at hn
  case isTrue hc =>
  simp only [Option.some.injEq] at hn
  subst hn
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  intro p v hp
  by_cases e : p = b
  · subst e
    rw [hb]
    exact h _ _ (List.mem_map.mpr ⟨(p, v), hp, by simp⟩)
  · rw [hs p (by simpa using (hc _ hp).resolve_left e)]
    exact h _ _ (List.mem_map.mpr ⟨(p, v), hp, by simp [e]⟩)

/-- A variable that none of the definitions is of keeps its value. -/
theorem define_other {vs : Nat → Val} : ∀ {ds : List Def} {ys : Nat → Val}, (∀ d ∈ ds, d.var ≠ v) → define vs ds ys v = vs v
  | [], _, _ => rfl
  | d :: ds, ys, h => by
    have h1 : v ≠ d.var := fun e => h d (by simp) e.symm
    simp only [define, h1, ite_false]
    exact define_other fun d' hd' => h d' (by simp [hd'])

theorem apart_cons {d : Def} {ds} (h : apart (d :: ds) = true) :
    (∀ e ∈ ds, e.var ≠ d.var ∧ e.place.meets d.place = false ∧ d.place.meets e.place = false) ∧ apart ds = true := by
  simp only [apart, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  exact ⟨fun e he => ⟨(h.1 e he).1.1, (h.1 e he).1.2, (h.1 e he).2⟩, h.2⟩

/-- The `k`th definition's variable gets the `k`th value. -/
theorem define_at {vs : Nat → Val} : ∀ {ds : List Def} {ys : Nat → Val} {k d}, apart ds = true → ds[k]? = some d → define vs ds ys d.var = ys k
  | [], _, _, _, _, h => by simp at h
  | e :: ds, ys, 0, d, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [define, h]
  | e :: ds, ys, k + 1, d, ha, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := apart_cons ha
    have hd : d ∈ ds := List.mem_of_getElem? h
    simp only [define, (h1 d hd).1, ite_false]
    exact define_at (ys := fun k => ys (k + 1)) h2 h

/-- No other definition writes where the `k`th does. -/
theorem apart_at : ∀ {ds : List Def} {k l : Nat} {d d' : Def}, apart ds = true → ds[k]? = some d → ds[l]? = some d' → l ≠ k →
    d'.place.meets d.place = false
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | e :: ds, 0, 0, _, _, _, _, _, h => absurd rfl h
  | e :: ds, 0, l + 1, d, d', ha, hk, hl, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hk hl
    subst hk
    exact ((apart_cons ha).1 d' (List.mem_of_getElem? hl)).2.1
  | e :: ds, k + 1, 0, d, d', ha, hk, hl, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hk hl
    subst hl
    exact ((apart_cons ha).1 d (List.mem_of_getElem? hk)).2.2
  | e :: ds, k + 1, l + 1, d, d', ha, hk, hl, h => by
    simp only [List.getElem?_cons_succ] at hk hl
    exact apart_at (apart_cons ha).2 hk hl (by omega)

theorem before_inst {need fs : Facts} {vs : Nat → Val} {m m' : Place → Val} {xs ys} (hn : before need (.inst i) = some fs)
    (h : Holds fs vs m) (hr : Reads i m xs) :
    xs = i.uses.map (vs ·.var) ∧ (Writes i m ys m' → Holds need (define vs i.defs ys) m') := by
  simp only [before] at hn
  split at hn
  case isFalse => simp at hn
  case isTrue hc =>
  simp only [Option.some.injEq] at hn
  subst hn
  simp only [Inst.fits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hu, hap⟩, hsp⟩, hneed⟩ := hc
  refine ⟨?_, fun ⟨hs, hw⟩ => ?_⟩
  · apply List.ext_getElem? fun k => ?_
    obtain ⟨hl, hr⟩ := hr
    simp only [List.getElem?_map]
    cases hk : i.uses[k]? with
    | none =>
      have : i.uses.length ≤ k := by simpa using hk
      simp [hl, this]
    | some u =>
      have hlt : k < xs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hk).1
      have hx : xs[k]? = some xs[k] := List.getElem?_eq_getElem hlt
      obtain ⟨m1, hm1, hx1⟩ := hr k u _ hk hx
      have hm := List.mem_of_getElem? hk
      rw [hx, hx1, hm1 _ (spares_iff.mp (hu u hm)), h u.place u.var (List.mem_append_left _ (List.mem_map.mpr ⟨u, hm, rfl⟩))]
      rfl
  · intro p v hp
    by_cases hmk : i.makes (p, v) = true
    · simp only [Inst.makes, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmk
      obtain ⟨d, hd, rfl, rfl⟩ := hmk
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hd
      rw [define_at hap hk]
      exact hw k d hk (spares_iff.mp (hsp d hd)) fun l d' hl hne => apart_at hap hk hl hne
    · have hlv := (hneed _ hp).resolve_left hmk
      simp only [Inst.leaves, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hlv
      have hfree : ∀ q ∈ i.defs.map (·.place) ++ i.spoiled, q.meets p = false := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
          exact (hlv.2 d hd).1
        · exact spares_iff.mp hlv.1 q hq
      rw [define_other fun d hd => (hlv.2 d hd).2, hs p hfree]
      exact h _ _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using hmk⟩))

/-- What a block needs at its beginning, if it relies on no more than `known` says. -/
def Right (known : List Facts) (fs : Facts) (ss : List Step) (next : List Edge) : Prop :=
  ∃ need, beforeAll (ends known next) ss = some need ∧ ∀ x ∈ need, x ∈ fs

/-- Every block is right where it relies on what `known` says. -/
def AllRight (f : Func) (known : List Facts) : Prop :=
  ∀ (j : Nat) b, f.blocks[j]? = some b → (∀ s ∈ b.steps, f.forms s = true) ∧ Right known ((known[j]?).getD []) b.steps b.next

theorem check_all {f : Func} {known} (h : check f known = true) : (known[0]?).getD [] = [] ∧ AllRight f known := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h0, hl⟩, h⟩ := h
  refine ⟨h0, fun j b hj => ?_⟩
  have hlt : j < f.blocks.length := (List.getElem?_eq_some_iff.mp hj).1
  have hk : known[j]? = some known[j] := List.getElem?_eq_getElem (by omega)
  have hz : (f.blocks.zip known)[j]? = some (b, known[j]) := by rw [List.getElem?_zip_eq_some]; exact ⟨hj, hk⟩
  obtain ⟨hf, hb⟩ := h _ (List.mem_of_getElem? hz)
  refine ⟨hf, ?_⟩
  rw [hk]
  simp only [Option.getD_some]
  cases hn : beforeAll (ends known b.next) b.steps with
  | none => simp [hn] at hb
  | some need => exact ⟨need, hn, by simpa [hn, List.contains_iff_mem] using hb⟩

theorem runs_mean {f : Func} {act : Act Val World} {known} (hf : AllRight f known) {n ss next m w k t w'}
    (hr : Runs f act n ss next m w k t w') : ∀ {fs : Facts} {vs : Nat → Val}, Holds fs vs m → Right known fs ss next →
      Means f act n ss next vs w k t w' := by
  induction hr with
  | stop => exact fun _ _ => .stop
  | end_ h => exact fun _ _ => .end_ h
  | move hb hs _ ih =>
    intro fs vs h ⟨need, hn, hsub⟩
    simp only [beforeAll, Option.bind_eq_some_iff] at hn
    obtain ⟨gs, hg, hn⟩ := hn
    exact .move (ih (before_move hn (fun p v hp => h p v (hsub _ hp)) hb hs) ⟨gs, hg, fun _ hx => hx⟩)
  | inst hr hw _ ih =>
    intro fs vs h ⟨need, hn, hsub⟩
    simp only [beforeAll, Option.bind_eq_some_iff] at hn
    obtain ⟨gs, hg, hn⟩ := hn
    obtain ⟨rfl, ha⟩ := before_inst hn (fun p v hp => h p v (hsub _ hp)) hr
    exact .inst (ih (ha hw) ⟨gs, hg, fun _ hx => hx⟩)
  | goes hn hb _ ih =>
    intro fs vs h ⟨need, he, hsub⟩
    simp only [beforeAll, Option.some.injEq] at he
    subst he
    refine .goes hn hb (ih (fun p v hp => ?_) (hf _ _ hb).2)
    exact h _ _ (hsub _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hn, List.mem_map.mpr ⟨_, hp, rfl⟩⟩))

/-- **Whatever the checked code does on the machine is what the function meant.** From the function's beginning, whatever is in the
registers and in the frame: in as many steps, each instruction reads the values that it should, in the same order and in the same
world, and what comes of it is the same. -/
theorem runs_as_meant {f : Func} {known} (h : check f known = true) (hb : f.blocks[0]? = some b) {act : Act Val World} {n m w t w'}
    (hr : Runs f act n b.steps b.next m w 0 t w') (vs : Nat → Val) : Means f act n b.steps b.next vs w 0 t w' := by
  obtain ⟨h0, hf⟩ := check_all h
  exact runs_mean hf hr (fs := (known[0]?).getD []) (fun p v hp => by simp [h0] at hp) (hf 0 b hb).2

/-- **And the machine has every step of it:** no operand is where its instruction has no form for it, and no move is one that there
isn't. -/
theorem all_have_forms {f : Func} {known} (h : check f known = true) (hb : b ∈ f.blocks) (hs : s ∈ b.steps) : f.forms s = true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  exact ((check_all h).2 j b hj).1 s hs

end Registers

#print axioms Registers.runs_as_meant
#print axioms Registers.all_have_forms
