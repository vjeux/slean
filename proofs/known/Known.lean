import Facts
/-!
# A function with tests of numbers left out, checked

The code generator asks of a natural number whether it's small wherever it works with one, by a test of the number's tag, and at each
`n - 1` whether that falls below 0. Of a loop it makes a copy for small numbers, asks once before the loop, and leaves out in the copy what is
decided there (slean-ir's `jit/known_words.rs`). This file has a check of the result beside the function as it was, and proves that the two do
the same (`Known.same_as_before`): every instruction that does more than compute words reads the same words, in the same order and in the same
world; and that a call of the one with some words is left where a call of the other with these words is, with the same results, or by neither
(`Known.called_alike`).

Each block of the new function says which one of the old it stands for, whose variables' values its own have, and what is known of these
where it begins. Who finds that out isn't trusted: only what follows from the instructions is accepted.
-/

namespace Known

/-- What an instruction computes, as far as the check goes by it (`Op.gives`). `other`: it may do anything. -/
inductive Op where
  | iconst (k : Nat) | add | sub | subOver | addOver | and | or | shr | eq | ne | lt | le | gt | ge | extend | reduce | select | other
  deriving DecidableEq, Repr

structure Inst where
  id : Nat
  op : Op
  /-- The bits of its operands (the most that one has), and of each of its results. -/
  w : Nat
  r : List Nat
  reads : List Nat
  writes : List Nat
  deriving DecidableEq, Repr

structure Edge where
  to : Nat
  gives : List Nat
  deriving DecidableEq, Repr

inductive Last where
  | jump (e : Edge)
  | branch (c : Nat) (yes no : Edge)
  | ret (gives : List Nat)
  | other (i : Inst) (next : List Edge)
  deriving DecidableEq, Repr

structure Block where
  params : List Nat
  insts : List Inst
  last : Last
  deriving DecidableEq, Repr

abbrev Func := List (Option Block)
def Func.block (f : Func) (j : Nat) : Option Block := (f[j]?).join

/-! ## What a function does

A variable has a number; which one a word is depends on nothing else. `act id xs w`: what an instruction does that has read `xs` in the world `w`. -/

structure Machine (World : Type) where
  act : Nat → List Nat → World → (Nat → Nat) × World × Nat

/-- What the instruction gives by its name, for the operands that a machine has: numbers below `2 ^ w`. -/
def Op.gives (w r : Nat) : Op → List Nat → Nat → Option Nat
  | .iconst k, [], 0 => some (k % 2 ^ r)
  | .add, [a, b], 0 => some ((a + b) % 2 ^ w)
  | .sub, [a, b], 0 => some ((2 ^ w - b + a) % 2 ^ w)
  | .subOver, [a, b], 0 => some ((2 ^ w - b + a) % 2 ^ w)
  | .subOver, [a, b], 1 => some (decide (a < b)).toNat
  | .addOver, [a, b], 0 => some ((a + b) % 2 ^ w)
  | .addOver, [a, b], 1 => some (decide (2 ^ w ≤ a + b)).toNat
  | .and, [a, b], 0 => some (a &&& b)
  | .or, [a, b], 0 => some (a ||| b)
  | .shr, [a, b], 0 => some (a / 2 ^ (b % w))
  | .eq, [a, b], 0 => some (decide (a = b)).toNat
  | .ne, [a, b], 0 => some (!decide (a = b)).toNat
  | .lt, [a, b], 0 => some (decide (a < b)).toNat
  | .le, [a, b], 0 => some (!decide (b < a)).toNat
  | .gt, [a, b], 0 => some (decide (b < a)).toNat
  | .ge, [a, b], 0 => some (!decide (a < b)).toNat
  | .extend, [a], 0 => some a
  | .reduce, [a], 0 => some (a % 2 ^ r)
  | .select, [c, a, b], 0 => some (if c = 0 then b else a)
  | _, _, _ => none

variable {World : Type}

/-- That `i` does what its name says: its results have as many bits as they have; it computes words alone, unless it's another one, and those by
`Op.gives`. -/
def Machine.Does (M : Machine World) (i : Inst) : Prop :=
  (∀ xs v k n, i.r[k]? = some n → (M.act i.id xs v).1 k < 2 ^ n) ∧
  (i.op ≠ .other → (∀ xs v v', (M.act i.id xs v).2.1 = v ∧ (M.act i.id xs v).1 = (M.act i.id xs v').1) ∧
    ∀ xs v k n, (∀ x ∈ xs, x < 2 ^ i.w) → i.op.gives i.w (i.r.headD 0) xs k = some n → (M.act i.id xs v).1 k = n)

structure State (World : Type) where
  vars : Nat → Nat
  world : World
  /-- What the instructions that may do anything have read, the latest first. -/
  seen : List (Nat × List Nat)

def define (vs : Nat → Nat) : List Nat → (Nat → Nat) → Nat → Nat
  | [], _ => vs
  | x :: xs, ys => fun v => if v = x then ys 0 else define vs xs (fun k => ys (k + 1)) v

def enter (vs : Nat → Nat) (ps gives : List Nat) : Nat → Nat := fun v => vs (((ps.zip gives).lookup v).getD v)

def Machine.step (M : Machine World) (i : Inst) (s : State World) : State World × Nat :=
  let xs := i.reads.map s.vars
  let r := M.act i.id xs s.world
  ({ vars := define s.vars i.writes r.1, world := r.2.1, seen := if i.op = .other then (i.id, xs) :: s.seen else s.seen }, r.2.2)

def Machine.steps (M : Machine World) : List Inst → State World → State World
  | [], s => s
  | i :: is, s => M.steps is (M.step i s).1

inductive Place where
  | before (j : Nat)
  | left (gives : List Nat)

def Machine.run (M : Machine World) (f : Func) : Nat → Nat → State World → State World × Place
  | 0, j, s => (s, .before j)
  | n + 1, j, s =>
    match f.block j with
    | none => (s, .before j)
    | some b =>
      let s := M.steps b.insts s
      let go (e : Edge) (s : State World) := M.run f n e.to { s with vars := enter s.vars ((f.block e.to).elim [] (·.params)) e.gives }
      match b.last with
      | .jump e => go e s
      | .branch c yes no => go (if s.vars c = 0 then no else yes) s
      | .ret gives => (s, .left (gives.map s.vars))
      | .other i next =>
        let r := M.step i s
        match next[r.2]? with
        | some e => go e r.1
        | none => (r.1, .left [])

/-! ## The check

Most variables are the same in both functions. `extra` are the others: those of the blocks that have a copy, and those of the copies. `names` says of
some of these, where a block begins, that the new function's has the value of the old one's. `facts`: what is known of variables of the old one.
`T`: how many bits each variable has. -/

abbrev Names := List (Nat × Nat)
abbrev Facts := List (Nat × Fact)

def Facts.of (s : Facts) (w v : Nat) : Fact := (s.lookup v).getD (any w)

/-- What is known of a word that gets a value of which `f` is known. -/
def Facts.put (s : Facts) (v : Nat) (f : Fact) : Facts := (v, f) :: s.filter (·.1 != v)
def Facts.drop (s : Facts) (vs : List Nat) : Facts := s.filter fun x => !vs.contains x.1

/-- What is known of the results of `i`, each by its number. -/
def results (s : Facts) (i : Inst) : List Fact :=
  match i.op, i.reads.map (s.of i.w) with
  | .iconst k, [] => [exact (k % 2 ^ i.r.headD 0)]
  | .add, [f, g] => [(sum i.w f g).1]
  | .sub, [f, g] => [(less i.w f g).1]
  | .subOver, [f, g] => [(less i.w f g).1, bit (less i.w f g).2]
  | .addOver, [f, g] => [(sum i.w f g).1, bit (sum i.w f g).2]
  | .and, [f, g] => [and f g]
  | .shr, [f, g] => if g.lo = g.hi then [shr f (g.lo % i.w)] else []
  | .eq, [f, g] => [bit (eq f g)]
  | .ne, [f, g] => [bit ((eq f g).map (!·))]
  | .lt, [f, g] => [bit (lt f g)]
  | .le, [f, g] => [bit ((lt g f).map (!·))]
  | .gt, [f, g] => [bit (lt g f)]
  | .ge, [f, g] => [bit ((lt f g).map (!·))]
  | .extend, [f] => [f]
  | .reduce, [f] => [reduce (i.r.headD 0) f]
  | .select, [c, f, g] => [if 0 < c.lo then f else if c.hi = 0 then g else f.either g]
  | _, _ => []

def Facts.putAll (s : Facts) : List Nat → List Fact → Facts
  | v :: vs, f :: fs => Facts.putAll (s.put v f.tidy) vs fs
  | _, _ => s

/-- What is known behind `i`. -/
def after (s : Facts) (i : Inst) : Facts := (s.drop i.writes).putAll i.writes (results s i)

/-- What is known of `v` once `v` is as `f` says, too; `none`: no number is. -/
def Facts.learn (s : Facts) (w v : Nat) (f : Fact) : Option Facts :=
  let g := (s.of w v).both f
  if g.none then none else some (s.put v g)

/-- The instruction that gives `c`, if the block has it, and nothing behind it writes what it reads or gives. -/
def maker (c : Nat) : List Inst → Option Inst
  | [] => none
  | i :: is => match maker c is with
    | some j => some j
    | none => if i.writes = [c] ∧ is.all (fun j => j.writes.all fun x => x != c && !i.reads.contains x) ∧ !i.reads.contains c then some i else none

/-- What is known where `v`, which `insts` give, is as `f` says; `none`: it never is. `n`: how far back that goes. -/
def Facts.told (insts : List Inst) : Nat → Facts → Nat → Nat → Fact → Option Facts
  | 0, s, w, v, f => s.learn w v f
  | n + 1, s, w, v, f =>
    (s.learn w v f).bind fun s =>
    let g := s.of w v
    let two (w a b : Nat) (h : Fact × Fact) := (s.learn w a h.1).bind (·.learn w b h.2)
    match maker v insts with
    | some ⟨_, .extend, w', _, [a], _⟩ => told insts n s w' a g
    | some ⟨_, .and, w', _, [a, b], _⟩ =>
      match g.odd with
      | some true => (told insts n s w' a { any w' with odd := some true }).bind fun s => told insts n s w' b { any w' with odd := some true }
      | some false =>
        if (s.of w' b).odd = some true then told insts n s w' a { any w' with odd := some false }
        else if (s.of w' a).odd = some true then told insts n s w' b { any w' with odd := some false } else some s
      | none => some s
    | some ⟨_, op, w', _, [a, b], _⟩ =>
      if g.hi ≠ 0 ∧ g.lo = 0 then some s else
      let yes := decide (g.hi ≠ 0)
      match op with
      | .eq => two w' a b (whenEq (s.of w' a) (s.of w' b) yes)
      | .ne => two w' a b (whenEq (s.of w' a) (s.of w' b) !yes)
      | .lt => two w' a b (whenLt (s.of w' a) (s.of w' b) yes)
      | .ge => two w' a b (whenLt (s.of w' a) (s.of w' b) !yes)
      | .gt => two w' b a (whenLt (s.of w' b) (s.of w' a) yes)
      | .le => two w' b a (whenLt (s.of w' b) (s.of w' a) !yes)
      | _ => some s
    | _ => some s

/-- What is known on the way of a branch on `c` that's gone where `c` isn't 0 (`yes`), or where it is. -/
def Facts.on (s : Facts) (insts : List Inst) (w c : Nat) (yes : Bool) : Option Facts :=
  s.told insts 6 w c (if yes then { any w with lo := 1 } else exact 0)

/-! ### Two blocks side by side -/

/-- Whether `v'` of the new function has the value that `v` has in the old one. -/
def same (X : Nat → Bool) (n : Names) (v' v : Nat) : Bool := (v' == v && !X v) || n.contains (v', v)

def alike (X : Nat → Bool) (n : Names) : List Nat → List Nat → Bool
  | [], [] => true
  | v' :: vs', v :: vs => same X n v' v && alike X n vs' vs
  | _, _ => false

/-- Whether an instruction reads and writes words of as many bits as its variables have, each result its own. -/
def Inst.fits (T : Nat → Nat) (i : Inst) : Bool := i.reads.all (fun x => T x ≤ i.w) && i.r == i.writes.map T && decide i.writes.Nodup

/-- The names behind two instructions that gave the same words to `ws'` and to the first ones of `ws`. -/
def wrote (n : Names) (ws' ws : List Nat) : Names := ws'.zip ws ++ n.filter fun x => !ws'.contains x.1 && !ws.contains x.2

/-- Whether these may be written side by side: a variable of both functions by both. -/
def pairs (X : Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | v' :: vs', v :: vs => ((v' == v && !X v) || (X v' && X v)) && pairs X vs' vs
  | _, _ => false

/-- Whether `i'` is `i` with the operands of the new function. -/
def twin (X : Nat → Bool) (n : Names) (i i' : Inst) : Bool :=
  i.id == i'.id && i.op == i'.op && alike X n i'.reads i.reads && pairs X i'.writes i.writes

/-- Whether `i` is a choice that the facts decide, and `i'` gives the word chosen (as `u ||| u`). -/
def decided (X : Nat → Bool) (T : Nat → Nat) (n : Names) (s : Facts) (i i' : Inst) : Bool :=
  match i, i' with
  | ⟨_, .select, w, _, [c, a, b], [v]⟩, ⟨_, .or, w', _, [u, u'], [v']⟩ =>
    u == u' && T u ≤ w' && pairs X [v'] [v] &&
      (if 0 < (s.of w c).lo then same X n u a else (s.of w c).hi = 0 && same X n u b)
  | _, _ => false

/-- Whether `i` is a difference that says whether it's below 0, or a sum that says whether it had room, and `i'` the same one that doesn't. (What says
so in the old function is a variable of its own: the new one can't read it.) -/
def plain (X : Nat → Bool) (n : Names) (i i' : Inst) : Bool :=
  match i, i' with
  | ⟨_, .subOver, w, _, [a, b], [d, o]⟩, ⟨_, .sub, w', _, [a', b'], [d']⟩ | ⟨_, .addOver, w, _, [a, b], [d, o]⟩, ⟨_, .add, w', _, [a', b'], [d']⟩ =>
    w == w' && alike X n [a', b'] [a, b] && pairs X [d'] [d] && X o
  | _, _ => false

/-- The names and the facts behind the instructions of two blocks that do the same. -/
def follow (X : Nat → Bool) (T : Nat → Nat) : Names → Facts → List Inst → List Inst → Option (Names × Facts)
  | n, s, [], [] => some (n, s)
  | n, s, i :: is, i' :: is' =>
    if i.fits T && i'.fits T && (twin X n i i' || decided X T n s i i' || plain X n i i') then follow X T (wrote n i'.writes i.writes) (after s i) is is' else none
  | _, _, _, _ => none

/-- A block of the new function: which one of the old it stands for, the names and the facts where it begins. Or it's an entrance (`asks`): it
computes words of its own and goes on, either way, to a block that stands for `old`. -/
structure Stands where
  old : Nat
  names : Names
  facts : Facts
  asks : Bool := false
  deriving Repr

/-- Whose value `v` gets where the parameters `ps` get those of `gs`. -/
def given (ps gs : List Nat) (v : Nat) : Nat := ((ps.zip gs).lookup v).getD v

structure Ctx where
  old : Func
  new : Func
  X : Nat → Bool
  T : Nat → Nat
  stands : List (Option Stands)

def Ctx.stand (C : Ctx) (j : Nat) : Option Stands := (C.stands[j]?).join
def Func.params (f : Func) (j : Nat) : List Nat := (f.block j).elim [] (·.params)

/-- Whether the new function, which goes the way `e'` where the old one goes `e`, stands where the block `e'.to` says. -/
def Ctx.edge (C : Ctx) (n : Names) (s : Facts) (e e' : Edge) : Bool :=
  match C.stand e'.to with
  | none => false
  | some t =>
    let g := given (C.old.params e.to) e.gives
    let g' := given (C.new.params e'.to) e'.gives
    t.old == e.to &&
      t.names.all (fun x => same C.X n (g' x.1) (g x.2)) &&
      (C.old.params e.to ++ C.new.params e'.to).all (fun v => C.X v || same C.X n (g' v) (g v)) &&
      t.facts.all (fun x => (s.of (C.T (g x.1)) (g x.1)).says x.2) &&
      (C.old.params e.to).all (fun v => C.T (g v) == C.T v) && (C.new.params e'.to).all (fun v => C.T (g' v) == C.T v)

def Ctx.edges (C : Ctx) (n : Names) (s : Facts) : List Edge → List Edge → Bool
  | [], [] => true
  | e :: es, e' :: es' => C.edge n s e e' && C.edges n s es es'
  | _, _ => false

/-- One way of the old function's branch, where the new one goes on by `e'`: both go on alike, or it's never gone, if that's allowed. -/
def Ctx.way (C : Ctx) (n : Names) (never : Bool) (s : Option Facts) (e e' : Edge) : Bool :=
  match s with
  | none => never
  | some s => C.edge n s e e'

/-- Whether two blocks end alike. A branch that the facts decide is a jump; of one that's left, both ways are ways of the old one. -/
def Ctx.ends (C : Ctx) (n : Names) (s : Facts) (insts : List Inst) : Last → Last → Bool
  | .jump e, .jump e' => C.edge n s e e'
  | .ret gs, .ret gs' => alike C.X n gs' gs
  | .other i es, .other i' es' => i.fits C.T && i'.fits C.T && twin C.X n i i' && C.edges (wrote n i'.writes i.writes) (after s i) es es'
  | .branch c y z, .branch c' y' z' =>
    same C.X n c' c && C.way n false (s.on insts (C.T c) c true) y y' && C.way n false (s.on insts (C.T c) c false) z z'
  | .branch c y z, .jump e' => C.way n true (s.on insts (C.T c) c true) y e' && C.way n true (s.on insts (C.T c) c false) z e'
  | _, _ => false

/-- The names, and what is known of the new function's variables, behind instructions of an entrance. -/
def ask (X : Nat → Bool) (T : Nat → Nat) : Names → Facts → List Inst → Option (Names × Facts)
  | n, s, [] => some (n, s)
  | n, s, i :: is =>
    if i.fits T && i.op != .other && i.writes.all X then ask X T (n.filter fun x => !i.writes.contains x.1) (after s i) is else none

/-- Whether an entrance goes on, by `e'`, to a block that stands for the same one as itself. `f`: what is known of the old function's variables;
`s`: of the new one's. -/
def Ctx.goesIn (C : Ctx) (old : Nat) (f : Facts) (n : Names) (s : Option Facts) (e' : Edge) : Bool :=
  match s, C.stand e'.to with
  | some s, some t =>
    let g' := given (C.new.params e'.to) e'.gives
    let of (v u : Nat) := (f.of (C.T v) v).both (s.of (C.T u) u)
    !t.asks && t.old == old && (C.new.params e'.to).all C.X &&
      t.names.all (fun x => same C.X n (g' x.1) x.2) &&
      t.facts.all (fun x => (f.of (C.T x.1) x.1).says x.2 || (!C.X x.1 && (of x.1 x.1).says x.2) || n.any fun u => u.2 == x.1 && (of x.1 u.1).says x.2) &&
      (C.new.params e'.to).all (fun v => C.T (g' v) == C.T v)
  | _, _ => false

def Ctx.block (C : Ctx) (t : Stands) (b' : Block) : Bool :=
  if t.asks then
    match ask C.X C.T t.names [] b'.insts, b'.last with
    | some (n, s), .jump e => C.goesIn t.old t.facts n (some s) e
    | some (n, s), .branch c y z => C.goesIn t.old t.facts n (s.on b'.insts (C.T c) c true) y && C.goesIn t.old t.facts n (s.on b'.insts (C.T c) c false) z
    | _, _ => false
  else
    match C.old.block t.old with
    | none => false
    | some b => match follow C.X C.T t.names t.facts b.insts b'.insts with
      | none => false
      | some (n, s) => C.ends n s b.insts b.last b'.last

/-- Whether some number of `w` bits may be as `f` says, by its bounds, and these are such numbers. (slean's check has them in words of 128 bits, and
no sum of two that pass goes past these.) -/
def Fact.within (w : Nat) (f : Fact) : Bool := f.lo ≤ f.hi && f.hi < 2 ^ w

/-- Whether the new function does what the old one does, both from the block `entry` on, whose parameters get the words that they're called with. -/
def Ctx.check (C : Ctx) (entry : Nat) : Bool :=
  C.old.params entry == C.new.params entry &&
  (match C.stand entry with
    | some t => t.old == entry && t.names.isEmpty && t.facts.isEmpty && !t.asks
    | none => false) &&
  (List.range C.stands.length).all fun j =>
    match C.stand j with
    | none => true
    | some t => match C.new.block j with
      | none => false
      | some b' => t.facts.all (fun x => x.2.within (C.T x.1)) && C.block t b'

/-! ## That the facts are so -/

/-- What `s` says is so of the variables `vs`. -/
def Holds (s : Facts) (vs : Nat → Nat) : Prop := ∀ v f, (v, f) ∈ s → f.Of (vs v)

theorem lookup_mem {α : Type} : ∀ {l : List (Nat × α)} {v : Nat} {u : α}, l.lookup v = some u → (v, u) ∈ l
  | (a, b) :: l, v, u, h => by
    simp only [List.lookup] at h
    split at h
    · next e => simp only [beq_iff_eq] at e; simp only [Option.some.injEq] at h; subst e; subst h; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem of_right {s : Facts} {vs : Nat → Nat} (h : Holds s vs) (hv : vs v < 2 ^ w) : (s.of w v).Of (vs v) := by
  unfold Facts.of
  cases e : s.lookup v with
  | none => exact any_right hv
  | some f => exact h v f (lookup_mem e)

theorem holds_put {s : Facts} {f : Fact} {vs : Nat → Nat} (h : Holds s vs) (hf : f.Of (vs v)) : Holds (s.put v f) vs := by
  intro u g hm
  simp only [Facts.put, List.mem_cons, Prod.mk.injEq, List.mem_filter] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨hm, _⟩
  · exact hf
  · exact h u g hm

theorem holds_learn {s t : Facts} {f : Fact} {vs : Nat → Nat} (h : Holds s vs) (hv : vs v < 2 ^ w) (hf : f.Of (vs v)) (e : s.learn w v f = some t) : Holds t vs := by
  simp only [Facts.learn] at e; split at e
  · cases e
  · simp only [Option.some.injEq] at e; subst e; exact holds_put h (both_right (of_right h hv) hf)

theorem learn_some {s : Facts} {f : Fact} {vs : Nat → Nat} (h : Holds s vs) (hv : vs v < 2 ^ w) (hf : f.Of (vs v)) : s.learn w v f ≠ none := by
  simp only [Facts.learn, ne_eq]
  split
  · next hn => exact (none_right hn (both_right (of_right h hv) hf)).elim
  · simp

theorem define_other {vs : Nat → Nat} : ∀ {xs : List Nat} {ys : Nat → Nat}, v ∉ xs → define vs xs ys v = vs v
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [define, h.1, ite_false]
    exact define_other h.2

theorem define_at {vs : Nat → Nat} : ∀ {xs : List Nat} {ys : Nat → Nat} {k : Nat}, xs.Nodup → xs[k]? = some v → define vs xs ys v = ys k
  | [], _, _, _, h => by simp at h
  | x :: xs, ys, 0, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [define]
  | x :: xs, ys, k + 1, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    have hne : v ≠ x := fun e => by subst e; exact (List.nodup_cons.1 hn).1 (List.mem_of_getElem? h)
    simp only [define, hne, ite_false]
    exact define_at (List.nodup_cons.1 hn).2 h

theorem holds_putAll {vs : Nat → Nat} : ∀ {ws : List Nat} {fs : List Fact} {s : Facts}, Holds s vs →
    (∀ (k v : Nat) (f : Fact), ws[k]? = some v → fs[k]? = some f → f.Of (vs v)) → Holds (s.putAll ws fs) vs
  | [], _, _, h, _ => by simpa [Facts.putAll] using h
  | _ :: _, [], _, h, _ => by simpa [Facts.putAll] using h
  | v :: ws, f :: fs, s, h, hf => by
    simp only [Facts.putAll]
    exact holds_putAll (holds_put h (tidy_right (hf 0 v f rfl rfl))) fun k u g hu hg => hf (k + 1) u g (by simpa using hu) (by simpa using hg)

/-- What `results` says of each result is so of what the instruction gives, by its name. -/
theorem results_right {s : Facts} {i : Inst} {vs : Nat → Nat} (h : Holds s vs) (hv : ∀ x ∈ i.reads, vs x < 2 ^ i.w) (hk : (results s i)[k]? = some f) :
    ∃ n, i.op.gives i.w (i.r.headD 0) (i.reads.map vs) k = some n ∧ f.Of n := by
  have hof : ∀ x ∈ i.reads, (s.of i.w x).Of (vs x) := fun x hx => of_right h (hv x hx)
  obtain ⟨id, op, w, r, reads, writes⟩ := i
  simp only at hv hof hk ⊢
  by_cases hr : results s ⟨id, op, w, r, reads, writes⟩ = []
  · rw [hr] at hk; simp at hk
  match op, reads with
  | .iconst n, [] =>
    match k with
    | 0 => simp [results] at hk; subst hk; exact ⟨_, rfl, by simpa using exact_right (k := n % 2 ^ r.headD 0)⟩
    | k + 1 => simp [results] at hk
  | .extend, [a] =>
    match k with
    | 0 => simp [results] at hk; subst hk; exact ⟨_, rfl, hof a (by simp)⟩
    | k + 1 => simp [results] at hk
  | .reduce, [a] =>
    match k with
    | 0 => simp [results] at hk; subst hk; exact ⟨_, rfl, by simpa using reduce_right (r := r.headD 0) (hof a (by simp))⟩
    | k + 1 => simp [results] at hk
  | .select, [c, a, b] =>
    match k with
    | k + 1 => simp [results] at hk
    | 0 =>
      simp only [results, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      refine ⟨_, rfl, ?_⟩
      have hc := hof c (by simp); have ha := hof a (by simp); have hb := hof b (by simp)
      split
      · next h0 => have : vs c ≠ 0 := by have := hc.1; omega
                   simp only [this, ite_false]; exact ha
      · split
        · next h0 => have : vs c = 0 := by have := hc.2.1; omega
                     simp only [this, ite_true]; exact hb
        · split
          · exact either_right hb
          · exact either_left ha
  | .add, [a, b] | .sub, [a, b] | .subOver, [a, b] | .addOver, [a, b] | .and, [a, b] | .shr, [a, b] | .eq, [a, b] | .ne, [a, b] | .lt, [a, b]
  | .le, [a, b] | .gt, [a, b] | .ge, [a, b] =>
    have ha := hof a (by simp); have hb := hof b (by simp)
    have hwa := hv a (by simp); have hwb := hv b (by simp)
    have hs := sum_right ha hb hwa hwb; have hl := less_right ha hb hwa hwb
    match k with
    | 0 =>
      simp only [results, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hk
      first
        | (subst hk; refine ⟨_, rfl, ?_⟩; first
            | exact hs.1 | exact hl.1 | exact and_right ha hb
            | exact bit_right fun d hd => eq_right ha hb hd
            | exact bit_right fun d hd => lt_right ha hb hd
            | exact bit_right fun d hd => lt_right hb ha hd
            | exact bit_right fun d hd => by obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd; rw [eq_right ha hb he]
            | exact bit_right fun d hd => by obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd; rw [lt_right ha hb he]
            | exact bit_right fun d hd => by obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd; rw [lt_right hb ha he])
        | -- a shift, by a number that's known
          (split at hk
           · next e =>
             simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
             have he : vs b = (s.of w b).lo := by have h1 := hb.1; have h2 := hb.2.1; omega
             exact ⟨_, rfl, by rw [he]; exact shr_right ha⟩
           · simp at hk)
    | 1 =>
      simp only [results, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq,
        reduceCtorEq] at hk
      all_goals first
        | (subst hk; exact ⟨_, rfl, bit_right fun d hd => hl.2 d hd⟩)
        | (subst hk; exact ⟨_, rfl, bit_right fun d hd => hs.2 d hd⟩)
        | (split at hk <;> simp at hk)
    | k + 2 => first | (simp [results] at hk; done) | (simp only [results, List.map_cons, List.map_nil] at hk; split at hk <;> simp at hk)
  | .iconst _, _ :: _ | .other, _ | .or, _ | .extend, [] | .extend, _ :: _ :: _ | .reduce, [] | .reduce, _ :: _ :: _ | .select, [] | .select, [_] | .select, [_, _]
  | .select, _ :: _ :: _ :: _ :: _ => exact absurd (by simp [results]) hr
  | .add, [] | .sub, [] | .subOver, [] | .addOver, [] | .and, [] | .shr, [] | .eq, [] | .ne, [] | .lt, [] | .le, [] | .gt, [] | .ge, []
  | .add, [_] | .sub, [_] | .subOver, [_] | .addOver, [_] | .and, [_] | .shr, [_] | .eq, [_] | .ne, [_] | .lt, [_] | .le, [_] | .gt, [_] | .ge, [_]
  | .add, _ :: _ :: _ :: _ | .sub, _ :: _ :: _ :: _ | .subOver, _ :: _ :: _ :: _ | .addOver, _ :: _ :: _ :: _ | .and, _ :: _ :: _ :: _
  | .shr, _ :: _ :: _ :: _ | .eq, _ :: _ :: _ :: _ | .ne, _ :: _ :: _ :: _ | .lt, _ :: _ :: _ :: _ | .le, _ :: _ :: _ :: _
  | .gt, _ :: _ :: _ :: _ | .ge, _ :: _ :: _ :: _ => exact absurd (by simp [results]) hr

/-- What is known behind an instruction is so. -/
theorem after_right {M : Machine World} {i : Inst} {s : Facts} {st : State World} (hd : M.Does i) (hn : i.writes.Nodup) (h : Holds s st.vars)
    (hv : ∀ x ∈ i.reads, st.vars x < 2 ^ i.w) (ho : i.op ≠ .other) : Holds (after s i) (M.step i st).1.vars := by
  refine holds_putAll (fun v f hm => ?_) fun k v f hv' hf => ?_
  · simp only [Facts.drop, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm
    show f.Of (define _ _ _ v); rw [define_other hm.2]; exact h v f hm.1
  · obtain ⟨n, hn', hf'⟩ := results_right h hv hf
    show f.Of (define _ _ _ v); rw [define_at hn hv']
    rw [((hd.2 ho).2 _ st.world k n (by simpa using hv) hn')]; exact hf'

theorem results_other {s : Facts} {i : Inst} (ho : i.op = .other) : results s i = [] := by
  obtain ⟨id, op, w, r, reads, writes⟩ := i; simp only at ho; subst ho; simp [results]

theorem after_other {M : Machine World} {i : Inst} {s : Facts} {st : State World} (h : Holds s st.vars) (ho : i.op = .other) :
    Holds (after s i) (M.step i st).1.vars := by
  refine holds_putAll (fun v f hm => ?_) fun k v f _ hf => by rw [results_other ho] at hf; simp at hf
  simp only [Facts.drop, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm
  show f.Of (define _ _ _ v); rw [define_other hm.2]; exact h v f hm.1

/-! ## What is told of a branch's condition is so -/

theorem steps_other {M : Machine World} : ∀ {is : List Inst} {st : State World} {x : Nat}, (∀ i ∈ is, x ∉ i.writes) → (M.steps is st).vars x = st.vars x
  | [], _, _, _ => rfl
  | i :: is, st, x, h => by
    simp only [Machine.steps]
    rw [steps_other fun j hj => h j (List.mem_cons_of_mem _ hj)]
    exact define_other (h i (List.mem_cons_self ..))

/-- At a block's end its instruction that gives `v` still says what `v` is. -/
theorem maker_right {M : Machine World} {v : Nat} : ∀ {is : List Inst} {i : Inst} {st : State World}, (∀ i ∈ is, M.Does i) → maker v is = some i →
    i.op ≠ .other → (∀ x ∈ i.reads, (M.steps is st).vars x < 2 ^ i.w) → ∀ n, i.op.gives i.w (i.r.headD 0) (i.reads.map (M.steps is st).vars) 0 = some n →
    (M.steps is st).vars v = n
  | [], _, _, _, h, _, _, _, _ => by simp [maker] at h
  | j :: is, i, st, hd, h, ho, hv, n, hn => by
    simp only [maker] at h
    split at h
    · next k hk =>
      simp only [Option.some.injEq] at h; subst h
      exact maker_right (is := is) (st := (M.step j st).1) (fun i hi => hd i (List.mem_cons_of_mem _ hi)) hk ho hv n hn
    · next hk =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hw, hall, hself⟩ := hc
        simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hall hself
        have hkeep : ∀ x, (x = v ∨ x ∈ j.reads) → (M.steps is (M.step j st).1).vars x = (M.step j st).1.vars x := fun x hx =>
          steps_other fun k hk' hm => by
            obtain ⟨h1, h2⟩ := hall k hk' x hm
            rcases hx with rfl | hx
            · exact h1 rfl
            · exact h2 hx
        have hreads : ∀ x ∈ j.reads, (M.steps is (M.step j st).1).vars x = st.vars x := fun x hx => by
          rw [hkeep x (.inr hx)]
          exact define_other (by rw [hw]; simp only [List.mem_singleton]; rintro rfl; simp [hx] at hself)
        have hmap : j.reads.map (M.steps is (M.step j st).1).vars = j.reads.map st.vars := List.map_congr_left hreads
        simp only [Machine.steps] at hv hn ⊢
        rw [hmap] at hn
        rw [hkeep v (.inl rfl)]
        show define st.vars j.writes _ v = n
        rw [hw]; simp only [define, ite_true]
        exact ((hd j (List.mem_cons_self ..)).2 ho).2 _ st.world 0 n (by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; intro x hx; rw [← hreads x hx]; exact hv x hx) hn
      · cases h

/-- That each word is one of its bits: what an instruction reads as a word of `w` bits is below `2 ^ w`. (A machine has nothing else.) -/
def Fits (vs : Nat → Nat) (is : List Inst) : Prop := ∀ i ∈ is, ∀ x ∈ i.reads, vs x < 2 ^ i.w

theorem maker_mem {v : Nat} : ∀ {is : List Inst} {i : Inst}, maker v is = some i → i ∈ is
  | [], _, h => by simp [maker] at h
  | j :: is, i, h => by
    simp only [maker] at h
    split at h
    · next k hk => simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_of_mem _ (maker_mem hk)
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
      · cases h

theorem odd_and_right {a b : Nat} (h : (a &&& b) % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have h' : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod]; ac_nf
  rw [h'] at h
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp_all

theorem even_and_right {a b : Nat} (h : (a &&& b) % 2 = 0) (hb : b % 2 = 1) : a % 2 = 0 := by
  have h' : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod]; ac_nf
  rw [h', hb] at h
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> simp_all

theorem two_right {s t : Facts} {vs : Nat → Nat} {h : Fact × Fact} (hs : Holds s vs) (ha : vs a < 2 ^ w) (hb : vs b < 2 ^ w)
    (hh : h.1.Of (vs a) ∧ h.2.Of (vs b)) (e : (s.learn w a h.1).bind (·.learn w b h.2) = some t) : Holds t vs := by
  obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.1 e
  exact holds_learn (holds_learn hs ha hh.1 hu) hb hh.2 ht

theorem two_some {s : Facts} {vs : Nat → Nat} {h : Fact × Fact} (hs : Holds s vs) (ha : vs a < 2 ^ w) (hb : vs b < 2 ^ w)
    (hh : h.1.Of (vs a) ∧ h.2.Of (vs b)) : (s.learn w a h.1).bind (·.learn w b h.2) ≠ none := by
  cases e : s.learn w a h.1 with
  | none => exact absurd e (learn_some hs ha hh.1)
  | some u => simpa using learn_some (holds_learn hs ha hh.1 e) hb hh.2

/-- Where `v` is as `f` says, all that's told is so, and something is told. -/
theorem told_right {insts : List Inst} {vs : Nat → Nat} (hfit : Fits vs insts)
    (hm : ∀ v i, maker v insts = some i → i.op ≠ .other → ∀ n, i.op.gives i.w (i.r.headD 0) (i.reads.map vs) 0 = some n → vs v = n) :
    ∀ (n : Nat) {s : Facts} {w v : Nat} {f : Fact}, Holds s vs → vs v < 2 ^ w → f.Of (vs v) →
      (s.told insts n w v f ≠ none) ∧ ∀ t, s.told insts n w v f = some t → Holds t vs
  | 0, s, w, v, f, hs, hv, hf => ⟨learn_some hs hv hf, fun _ e => holds_learn hs hv hf e⟩
  | n + 1, s0, w, v, f, hs0, hv, hf => by
    have ih := fun {s : Facts} {w v : Nat} {f : Fact} => told_right hfit hm n (s := s) (w := w) (v := v) (f := f)
    unfold Facts.told
    cases e : s0.learn w v f with
    | none => exact absurd e (learn_some hs0 hv hf)
    | some s =>
      have hs := holds_learn hs0 hv hf e
      have hg := of_right hs hv
      simp only [Option.bind_some]
      split
      · -- extend
        next id w' r a ws hmk =>
        have hin := maker_mem hmk
        have ha : vs a < 2 ^ w' := hfit _ hin a (by simp)
        have hva : vs v = vs a := hm v _ hmk (by simp) _ rfl
        exact ih hs ha (hva ▸ hg)
      · -- and
        next id w' r a b ws hmk =>
        have hin := maker_mem hmk
        have ha : vs a < 2 ^ w' := hfit _ hin a (by simp)
        have hb : vs b < 2 ^ w' := hfit _ hin b (by simp)
        have hva : vs v = vs a &&& vs b := hm v _ hmk (by simp) _ rfl
        have hodd : ∀ (x : Nat) (c : Bool), vs x < 2 ^ w' → vs x % 2 = c.toNat → ({ any w' with odd := some c } : Fact).Of (vs x) := fun x c hx h =>
          ⟨(any_right hx).1, (any_right hx).2.1, fun d hd => by simp only [Option.some.injEq] at hd; subst hd; exact h⟩
        split
        · next ho =>
          have h1 := odd_and_right (a := vs a) (b := vs b) (by rw [← hva]; simpa using hg.2.2 true ho)
          obtain ⟨i1, i2⟩ := ih (s := s) hs ha (hodd a true ha (by simpa using h1.1))
          cases e1 : s.told insts n w' a { any w' with odd := some true } with
          | none => exact absurd e1 i1
          | some s1 => simp only [Option.bind_some]; exact ih (i2 s1 e1) hb (hodd b true hb (by simpa using h1.2))
        · next ho =>
          have h0 : (vs a &&& vs b) % 2 = 0 := by rw [← hva]; simpa using hg.2.2 false ho
          split
          · next hc => exact ih hs ha (hodd a false ha (by simpa using even_and_right h0 (by simpa using (of_right hs hb).2.2 true hc)))
          · split
            · next hc =>
              exact ih hs hb (hodd b false hb (by
                simpa using even_and_right (a := vs b) (b := vs a) (by rw [Nat.and_comm]; exact h0) (by simpa using (of_right hs ha).2.2 true hc)))
            · exact ⟨by simp, fun t ht => by simp only [Option.some.injEq] at ht; exact ht ▸ hs⟩
        · exact ⟨by simp, fun t ht => by simp only [Option.some.injEq] at ht; exact ht ▸ hs⟩
      · -- a comparison
        next id op w' r a b ws hand hmk =>
        have hin := maker_mem hmk
        have ha : vs a < 2 ^ w' := hfit _ hin a (by simp)
        have hb : vs b < 2 ^ w' := hfit _ hin b (by simp)
        have fa := of_right hs ha; have fb := of_right hs hb
        split
        · exact ⟨by simp, fun t ht => by simp only [Option.some.injEq] at ht; exact ht ▸ hs⟩
        · next hy =>
          have hyes : ∀ c : Bool, vs v = c.toNat → decide ((s.of w v).hi ≠ 0) = c := fun c hc => by
            have h1 := hg.1; have h2 := hg.2.1; rw [hc] at h1 h2
            cases c <;> simp_all <;> omega
          have fin : ∀ {x y : Nat} {h : Fact × Fact}, vs x < 2 ^ w' → vs y < 2 ^ w' → h.1.Of (vs x) ∧ h.2.Of (vs y) →
              ((s.learn w' x h.1).bind (·.learn w' y h.2) ≠ none) ∧ ∀ t, (s.learn w' x h.1).bind (·.learn w' y h.2) = some t → Holds t vs :=
            fun hx hy hh => ⟨two_some hs hx hy hh, fun t => two_right hs hx hy hh⟩
          split
          · exact fin ha hb (whenEq_right fa fb (hyes _ (hm v _ hmk (by simp) _ rfl)))
          · refine fin ha hb (whenEq_right fa fb ?_); rw [hyes _ (hm v _ hmk (by simp) _ rfl)]; simp
          · exact fin ha hb (whenLt_right fa fb (hyes _ (hm v _ hmk (by simp) _ rfl)))
          · refine fin ha hb (whenLt_right fa fb ?_); rw [hyes _ (hm v _ hmk (by simp) _ rfl)]; simp
          · exact fin hb ha (whenLt_right fb fa (hyes _ (hm v _ hmk (by simp) _ rfl)))
          · refine fin hb ha (whenLt_right fb fa ?_); rw [hyes _ (hm v _ hmk (by simp) _ rfl)]; simp
          · exact ⟨by simp, fun t ht => by simp only [Option.some.injEq] at ht; exact ht ▸ hs⟩
      · exact ⟨by simp, fun t ht => by simp only [Option.some.injEq] at ht; exact ht ▸ hs⟩

/-! ## The proof

Both functions stand at blocks of which one stands for the other. What isn't extra has the same value in both; the names are right; the facts are
so of the old function's variables; and each variable's value has as many bits as it has. -/

structure Agree (X : Nat → Bool) (T : Nat → Nat) (n : Names) (s : State World) (s' : State World) : Prop where
  vars : ∀ v, X v = false → s'.vars v = s.vars v
  names : ∀ v' v, (v', v) ∈ n → s'.vars v' = s.vars v
  bits : ∀ v, s.vars v < 2 ^ T v
  bits' : ∀ v, s'.vars v < 2 ^ T v
  world : s'.world = s.world
  seen : s'.seen = s.seen

theorem same_right {X : Nat → Bool} {T : Nat → Nat} {n : Names} {s s' : State World} (h : Agree X T n s s') (e : same X n v' v = true) : s'.vars v' = s.vars v := by
  simp only [same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at e
  rcases e with ⟨rfl, hx⟩ | hm
  · exact h.vars _ (by simpa using hx)
  · exact h.names _ _ hm

theorem alike_right {X : Nat → Bool} {T : Nat → Nat} {n : Names} {s s' : State World} (h : Agree X T n s s') :
    ∀ {vs' vs : List Nat}, alike X n vs' vs = true → vs'.map s'.vars = vs.map s.vars
  | [], [], _ => rfl
  | [], _ :: _, e => by simp [alike] at e
  | _ :: _, [], e => by simp [alike] at e
  | v' :: vs', v :: vs, e => by
    simp only [alike, Bool.and_eq_true] at e
    simp only [List.map_cons, same_right h e.1, alike_right h e.2]

theorem fits_reads {T : Nat → Nat} {i : Inst} (h : i.fits T = true) {vs : Nat → Nat} (hb : ∀ v, vs v < 2 ^ T v) : ∀ x ∈ i.reads, vs x < 2 ^ i.w := by
  intro x hx
  simp only [Inst.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact Nat.lt_of_lt_of_le (hb x) (Nat.pow_le_pow_right (by decide) (h.1.1 x hx))

theorem fits_nodup {T : Nat → Nat} {i : Inst} (h : i.fits T = true) : i.writes.Nodup := by
  simp only [Inst.fits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- The variables keep their bits. -/
theorem define_bits {T : Nat → Nat} {vs : Nat → Nat} (hb : ∀ v, vs v < 2 ^ T v) : ∀ {ws : List Nat} {ys : Nat → Nat},
    (∀ k n, (ws.map T)[k]? = some n → ys k < 2 ^ n) → ∀ v, define vs ws ys v < 2 ^ T v
  | [], _, _, v => hb v
  | w :: ws, ys, h, v => by
    simp only [define]
    split
    · next e => subst e; exact h 0 _ (by simp)
    · exact define_bits hb (fun k n hk => h (k + 1) n (by simpa using hk)) v

theorem step_bits {M : Machine World} {T : Nat → Nat} {i : Inst} {s : State World} (hd : M.Does i) (hf : i.fits T = true) (hb : ∀ v, s.vars v < 2 ^ T v) :
    ∀ v, (M.step i s).1.vars v < 2 ^ T v := by
  simp only [Inst.fits, Bool.and_eq_true, beq_iff_eq] at hf
  exact define_bits hb fun k n hk => hd.1 _ _ k n (by rw [hf.1.2]; exact hk)

theorem pairs_length {X : Nat → Bool} : ∀ {vs' vs : List Nat}, pairs X vs' vs = true → vs'.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, e => by simp [pairs] at e
  | _ :: _, [], e => by simp [pairs] at e
  | v' :: vs', v :: vs, e => by simp only [pairs, Bool.and_eq_true] at e; simp [pairs_length e.2]

theorem pairs_at {X : Nat → Bool} : ∀ {vs' vs : List Nat} {k v' v : Nat}, pairs X vs' vs = true → vs'[k]? = some v' → vs[k]? = some v →
    (v' = v ∧ X v = false) ∨ (X v' = true ∧ X v = true)
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | w' :: vs', w :: vs, 0, v', v, e, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2
    simp only [pairs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at e
    exact e.1
  | w' :: vs', w :: vs, k + 1, v', v, e, h1, h2 => by
    simp only [pairs, Bool.and_eq_true] at e
    exact pairs_at e.2 (by simpa using h1) (by simpa using h2)

/-- Once both have written the same words side by side, they agree by the new names. -/
theorem wrote_right {X : Nat → Bool} {T : Nat → Nat} {n : Names} {s s' t t' : State World} {ws' ws own : List Nat} {ys ys' : Nat → Nat} (h : Agree X T n s s')
    (hp : pairs X ws' ws = true) (hown : ∀ v ∈ own, X v = true) (hn' : ws'.Nodup) (hn : (ws ++ own).Nodup) (hy : ∀ k, k < ws.length → ys' k = ys k)
    (ht : t.vars = define s.vars (ws ++ own) ys) (ht' : t'.vars = define s'.vars ws' ys') (hb : ∀ v, t.vars v < 2 ^ T v) (hb' : ∀ v, t'.vars v < 2 ^ T v)
    (hw : t'.world = t.world) (hs : t'.seen = t.seen) : Agree X T (wrote n ws' (ws ++ own)) t t' := by
  have hl := pairs_length hp
  have at_ : ∀ {k v' v : Nat}, ws'[k]? = some v' → ws[k]? = some v → t'.vars v' = t.vars v := fun {k v' v} h1 h2 => by
    have hk := (List.getElem?_eq_some_iff.1 h2).1
    rw [ht, ht', define_at hn' h1, define_at hn (by rw [List.getElem?_append_left hk]; exact h2)]; exact hy k hk
  refine ⟨fun v hv => ?_, fun v' v hm => ?_, hb, hb', hw, hs⟩
  · -- a variable of both
    by_cases hm : v ∈ ws
    · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 hm
      have h2 : ws[k]? = some v := by rw [List.getElem?_eq_getElem hk, he]
      have h1 : ws'[k]? = some ws'[k] := List.getElem?_eq_getElem (by omega)
      rcases pairs_at hp h1 h2 with ⟨e, _⟩ | ⟨_, hx⟩
      · exact at_ (by rw [h1, e]) h2
      · rw [hv] at hx; cases hx
    · have hm' : v ∉ ws' := fun hm' => by
        obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 hm'
        have h1 : ws'[k]? = some v := by rw [List.getElem?_eq_getElem hk, he]
        have h2 : ws[k]? = some ws[k] := List.getElem?_eq_getElem (by omega)
        rcases pairs_at hp h1 h2 with ⟨e, _⟩ | ⟨hx, _⟩
        · exact hm (e ▸ List.getElem_mem _)
        · rw [hv] at hx; cases hx
      have ho : v ∉ ws ++ own := by
        simp only [List.mem_append, not_or]; exact ⟨hm, fun h => by rw [hown v h] at hv; cases hv⟩
      rw [ht, ht', define_other ho, define_other hm']; exact h.vars v hv
  · simp only [wrote, List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm
    rcases hm with hm | ⟨hm, h1, h2⟩
    · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 hm
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      have hk1 : k < ws'.length := by simp only [List.length_zip] at hk; omega
      have hk2 : k < ws.length := by omega
      rw [List.getElem_append_left hk2] at he
      exact at_ (k := k) (by rw [List.getElem?_eq_getElem hk1, he.1]) (by rw [List.getElem?_eq_getElem hk2, he.2])
    · rw [ht, ht', define_other (xs := ws ++ own) (by simpa using h2), define_other h1]; exact h.names v' v hm

/-- What an instruction writes, does and reads, where both read the same in the same world. -/
theorem twin_right {M : Machine World} {X : Nat → Bool} {T : Nat → Nat} {n : Names} {s s' : State World} {i i' : Inst} (h : Agree X T n s s')
    (hd : M.Does i) (hd' : M.Does i') (hf : i.fits T = true) (hf' : i'.fits T = true) (e : twin X n i i' = true) :
    Agree X T (wrote n i'.writes i.writes) (M.step i s).1 (M.step i' s').1 ∧ (M.step i' s').2 = (M.step i s).2 := by
  simp only [twin, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨hid, hop⟩, hr⟩, hp⟩ := e
  have hx := alike_right h hr
  have ha : M.act i'.id (i'.reads.map s'.vars) s'.world = M.act i.id (i.reads.map s.vars) s.world := by rw [hx, h.world, hid]
  refine ⟨List.append_nil i.writes ▸ wrote_right (own := []) (ys := (M.act i.id (i.reads.map s.vars) s.world).1) (ys' := (M.act i'.id (i'.reads.map s'.vars) s'.world).1) h hp
    (by simp) (fits_nodup hf') (by simpa using fits_nodup hf) (fun k _ => by rw [ha]) (by simp [Machine.step]) rfl (step_bits hd hf h.bits) (step_bits hd' hf' h.bits') (congrArg (·.2.1) ha) ?_, congrArg (·.2.2) ha⟩
  simp only [Machine.step, hx, hid, hop, h.seen]

theorem step_total {M : Machine World} {i : Inst} (hd : M.Does i) (ho : i.op ≠ .other) (s : State World) :
    (M.step i s).1.world = s.world ∧ (M.step i s).1.seen = s.seen := by
  simp [Machine.step, ho, ((hd.2 ho).1 _ s.world s.world).1]

theorem decided_right {M : Machine World} {X : Nat → Bool} {T : Nat → Nat} {n : Names} {f : Facts} {s s' : State World} {i i' : Inst} (h : Agree X T n s s')
    (hh : Holds f s.vars) (hd : M.Does i) (hd' : M.Does i') (hf : i.fits T = true) (hf' : i'.fits T = true) (e : decided X T n f i i' = true) :
    Agree X T (wrote n i'.writes i.writes) (M.step i s).1 (M.step i' s').1 := by
  unfold decided at e
  split at e
  case h_2 => cases e
  case h_1 id w r c a b v id' w' r' u u' v' =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  obtain ⟨⟨⟨rfl, hu⟩, hp⟩, hc⟩ := e
  have hr := fits_reads hf h.bits
  have hr' := fits_reads hf' h.bits'
  have hs := step_total hd (by simp) s
  have hs' := step_total hd' (by simp) s'
  refine wrote_right (ws := [v]) (own := []) (ys := (M.act id ([c, a, b].map s.vars) s.world).1) (ys' := (M.act id' ([u, u].map s'.vars) s'.world).1) h hp
    (by simp) (fits_nodup hf') (fits_nodup hf) (fun k hk => ?_) rfl rfl (step_bits hd hf h.bits) (step_bits hd' hf' h.bits') (by rw [hs.1, hs'.1, h.world]) (by rw [hs.2, hs'.2, h.seen])
  obtain rfl : k = 0 := by simp at hk; exact hk
  rw [(hd.2 (by simp)).2 _ s.world 0 (if s.vars c = 0 then s.vars b else s.vars a) (by simpa using hr) rfl,
    (hd'.2 (by simp)).2 _ s'.world 0 (s'.vars u ||| s'.vars u) (by simpa using hr') rfl, Nat.or_self]
  have hcf : (f.of w c).Of (s.vars c) := of_right hh (hr c (by simp))
  split at hc
  · next h0 => have : s.vars c ≠ 0 := by have := hcf.1; omega
               simp only [this, ite_false]; exact same_right h hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have : s.vars c = 0 := by have := hcf.2.1; omega
    simp only [this, ite_true]; exact same_right h hc.2

theorem plain_right {M : Machine World} {X : Nat → Bool} {T : Nat → Nat} {n : Names} {s s' : State World} {i i' : Inst} (h : Agree X T n s s')
    (hd : M.Does i) (hd' : M.Does i') (hf : i.fits T = true) (hf' : i'.fits T = true) (e : plain X n i i' = true) :
    Agree X T (wrote n i'.writes i.writes) (M.step i s).1 (M.step i' s').1 := by
  unfold plain at e
  -- the first result is what both compute
  have go : ∀ {id id' : Nat} {op op' : Op} {w : Nat} {r r' : List Nat} {a b d o a' b' d' : Nat} (g : Nat → Nat → Nat), op ≠ .other → op' ≠ .other →
      (∀ x y, op.gives w (r.headD 0) [x, y] 0 = some (g x y)) → (∀ x y, op'.gives w (r'.headD 0) [x, y] 0 = some (g x y)) →
      M.Does ⟨id, op, w, r, [a, b], [d, o]⟩ → M.Does ⟨id', op', w, r', [a', b'], [d']⟩ →
      (⟨id, op, w, r, [a, b], [d, o]⟩ : Inst).fits T = true → (⟨id', op', w, r', [a', b'], [d']⟩ : Inst).fits T = true →
      alike X n [a', b'] [a, b] = true → pairs X [d'] [d] = true → X o = true →
      Agree X T (wrote n [d'] [d, o]) (M.step ⟨id, op, w, r, [a, b], [d, o]⟩ s).1 (M.step ⟨id', op', w, r', [a', b'], [d']⟩ s').1 := by
    intro id id' op op' w r r' a b d o a' b' d' g ho ho' hg hg' hd hd' hf hf' hr0 hp hx0
    have hr := fits_reads hf h.bits
    have hr' := fits_reads hf' h.bits'
    have hx := alike_right h hr0
    have hs := step_total hd ho s
    have hs' := step_total hd' ho' s'
    refine wrote_right (ws := [d]) (own := [o]) (ys := (M.act id ([a, b].map s.vars) s.world).1) (ys' := (M.act id' ([a', b'].map s'.vars) s'.world).1) h hp
      (by simpa using hx0) (fits_nodup hf') (fits_nodup hf) (fun k hk => ?_) rfl rfl (step_bits hd hf h.bits) (step_bits hd' hf' h.bits') (by rw [hs.1, hs'.1, h.world])
      (by rw [hs.2, hs'.2, h.seen])
    obtain rfl : k = 0 := by simp at hk; exact hk
    have h1 := (hd.2 ho).2 _ s.world 0 (g (s.vars a) (s.vars b)) (by simpa using hr) (hg _ _)
    have h2 := (hd'.2 ho').2 _ s'.world 0 (g (s'.vars a') (s'.vars b')) (by simpa using hr') (hg' _ _)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx h1 h2 ⊢
    rw [h1, h2, hx.1, hx.2]
  split at e
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl, hr0⟩, hp⟩, ho⟩ := e
    exact go _ (by simp) (by simp) (fun _ _ => rfl) (fun _ _ => rfl) hd hd' hf hf' hr0 hp ho
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl, hr0⟩, hp⟩, ho⟩ := e
    exact go _ (by simp) (by simp) (fun _ _ => rfl) (fun _ _ => rfl) hd hd' hf hf' hr0 hp ho
  · cases e

/-- What `follow` finds is so behind the instructions of two blocks. -/
theorem follow_right {M : Machine World} {X : Nat → Bool} {T : Nat → Nat} : ∀ {is is' : List Inst} {n n' : Names} {f f' : Facts} {s s' : State World},
    (∀ i ∈ is, M.Does i) → (∀ i ∈ is', M.Does i) → Agree X T n s s' → Holds f s.vars → follow X T n f is is' = some (n', f') →
    Agree X T n' (M.steps is s) (M.steps is' s') ∧ Holds f' (M.steps is s).vars ∧ ∀ i ∈ is, i.fits T = true
  | [], [], _, _, _, _, _, _, _, _, h, hh, e => by
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨h, hh, by simp⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, e => by simp [follow] at e
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, e => by simp [follow] at e
  | i :: is, i' :: is', n, n', f, f', s, s', hd, hd', h, hh, e => by
    simp only [follow] at e
    split at e
    case isFalse => cases e
    case isTrue hc =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨hf, hf'⟩, hc⟩ := hc
    have h1 := hd i (List.mem_cons_self ..); have h1' := hd' i' (List.mem_cons_self ..)
    have ha : Agree X T (wrote n i'.writes i.writes) (M.step i s).1 (M.step i' s').1 := by
      rcases hc with (hc | hc) | hc
      · exact (twin_right h h1 h1' hf hf' hc).1
      · exact decided_right h hh h1 h1' hf hf' hc
      · exact plain_right h h1 h1' hf hf' hc
    have hh' : Holds (after f i) (M.step i s).1.vars := by
      by_cases ho : i.op = .other
      · exact after_other hh ho
      · exact after_right h1 (fits_nodup hf) hh (fits_reads hf h.bits) ho
    obtain ⟨r1, r2, r3⟩ := follow_right (fun i hi => hd i (List.mem_cons_of_mem _ hi)) (fun i hi => hd' i (List.mem_cons_of_mem _ hi)) ha hh' e
    exact ⟨r1, r2, fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ hf) (r3 j)⟩

/-! ### Going on -/

theorem given_other {ps gs : List Nat} {v : Nat} (hm : v ∉ ps) : given ps gs v = v := by
  unfold given
  cases e : (ps.zip gs).lookup v with
  | none => rfl
  | some u => exact absurd (List.of_mem_zip (lookup_mem e)).1 hm

/-- Two blocks begin alike where an edge is right. -/
theorem edge_right {C : Ctx} {n : Names} {f : Facts} {s s' : State World} {e e' : Edge} (h : Agree C.X C.T n s s') (hh : Holds f s.vars)
    (he : C.edge n f e e' = true) : ∃ t, C.stand e'.to = some t ∧ t.old = e.to ∧
      Agree C.X C.T t.names { s with vars := enter s.vars (C.old.params e.to) e.gives } { s' with vars := enter s'.vars (C.new.params e'.to) e'.gives } ∧
      Holds t.facts (enter s.vars (C.old.params e.to) e.gives) := by
  unfold Ctx.edge at he
  split at he
  case h_1 => cases he
  case h_2 t ht =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at he
  obtain ⟨⟨⟨⟨⟨ho, hn⟩, hv⟩, hf⟩, hb⟩, hb'⟩ := he
  refine ⟨t, ht, ho, ⟨fun v hx => ?_, fun v' v hm => (same_right h (hn (v', v) hm) : s'.vars _ = s.vars _), fun v => ?_, fun v => ?_, h.world, h.seen⟩, fun v g hm => ?_⟩
  · show s'.vars (given _ _ v) = s.vars (given _ _ v)
    by_cases hm : v ∈ C.old.params e.to ++ C.new.params e'.to
    · rcases hv v hm with hx' | hs
      · rw [hx] at hx'; cases hx'
      · exact same_right h hs
    · simp only [List.mem_append, not_or] at hm
      rw [given_other hm.1, given_other hm.2]; exact h.vars v hx
  · show s.vars (given _ _ v) < _
    by_cases hm : v ∈ C.old.params e.to
    · exact hb v hm ▸ h.bits _
    · rw [given_other hm]; exact h.bits v
  · show s'.vars (given _ _ v) < _
    by_cases hm : v ∈ C.new.params e'.to
    · exact hb' v hm ▸ h.bits' _
    · rw [given_other hm]; exact h.bits' v
  · exact says_right (hf (v, g) hm) (of_right hh (h.bits _))

/-- What is known on the way that a branch goes is so, and it's not a way that is never gone. -/
theorem on_right {M : Machine World} {T : Nat → Nat} {insts : List Inst} {f : Facts} {s : State World} {c : Nat} (hd : ∀ i ∈ insts, M.Does i)
    (hf : ∀ i ∈ insts, i.fits T = true) (hh : Holds f (M.steps insts s).vars) (hb : ∀ v, (M.steps insts s).vars v < 2 ^ T v) :
    ∃ g, f.on insts (T c) c (decide ((M.steps insts s).vars c ≠ 0)) = some g ∧ Holds g (M.steps insts s).vars := by
  have hfit : Fits (M.steps insts s).vars insts := fun i hi => fits_reads (hf i hi) hb
  have hc : (if decide ((M.steps insts s).vars c ≠ 0) = true then ({ any (T c) with lo := 1 } : Fact) else exact 0).Of ((M.steps insts s).vars c) := by
    by_cases e : (M.steps insts s).vars c = 0
    · simp only [e, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]; exact exact_right
    · simp only [e, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact ⟨by simp only; omega, (any_right (hb c)).2.1, fun b hb => by simp [any] at hb⟩
  obtain ⟨h1, h2⟩ := told_right hfit (fun v i hm ho n hn => maker_right hd hm ho (hfit i (maker_mem hm)) n hn) 6 hh (hb c) hc
  cases e : f.on insts (T c) c (decide ((M.steps insts s).vars c ≠ 0)) with
  | none => exact absurd e h1
  | some g => exact ⟨g, rfl, h2 g e⟩

/-! ### An entrance

It computes words alone, which only the new function's own variables get, and goes on to a block that stands for the same one as itself: the old
function stands still meanwhile. -/

theorem ask_right {M : Machine World} {X : Nat → Bool} {T : Nat → Nat} : ∀ {is : List Inst} {n n' : Names} {f f' : Facts} {s s' : State World},
    (∀ i ∈ is, M.Does i) → Agree X T n s s' → Holds f s'.vars → ask X T n f is = some (n', f') →
    Agree X T n' s (M.steps is s') ∧ Holds f' (M.steps is s').vars ∧ ∀ i ∈ is, i.fits T = true
  | [], _, _, _, _, _, _, _, h, hh, e => by
    simp only [ask, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨h, hh, by simp⟩
  | i :: is, n, n', f, f', s, s', hd, h, hh, e => by
    simp only [ask] at e
    split at e
    case isFalse => cases e
    case isTrue hc =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hc
    obtain ⟨⟨hf, ho⟩, hx⟩ := hc
    have h1 := hd i (List.mem_cons_self ..)
    obtain ⟨hw, hs⟩ := step_total h1 ho s'
    have ha : Agree X T (n.filter fun x => !i.writes.contains x.1) s (M.step i s').1 := by
      refine ⟨fun v hv => ?_, fun v' v hm => ?_, h.bits, step_bits h1 hf h.bits', hw.trans h.world, hs.trans h.seen⟩
      · exact (define_other fun hm => by rw [hx v hm] at hv; cases hv).trans (h.vars v hv)
      · simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm
        exact (define_other hm.2).trans (h.names v' v hm.1)
    obtain ⟨r1, r2, r3⟩ := ask_right (fun i hi => hd i (List.mem_cons_of_mem _ hi)) ha
      (after_right h1 (fits_nodup hf) hh (fits_reads hf h.bits') ho) e
    exact ⟨r1, r2, fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ hf) (r3 j)⟩

theorem goesIn_right {C : Ctx} {old : Nat} {f g : Facts} {n : Names} {s s' : State World} {e' : Edge} (h : Agree C.X C.T n s s') (hf : Holds f s.vars)
    (hg : Holds g s'.vars) (he : C.goesIn old f n (some g) e' = true) : ∃ t, C.stand e'.to = some t ∧ t.asks = false ∧ t.old = old ∧
      Agree C.X C.T t.names s { s' with vars := enter s'.vars (C.new.params e'.to) e'.gives } ∧ Holds t.facts s.vars := by
  unfold Ctx.goesIn at he
  split at he
  case h_2 => cases he
  case h_1 r t hr ht =>
  simp only [Option.some.injEq] at hr; subst hr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at he
  obtain ⟨⟨⟨⟨⟨hask, ho⟩, hx⟩, hn⟩, hc⟩, hb'⟩ := he
  refine ⟨t, ht, hask, ho, ⟨fun v hv => ?_, fun v' v hm => (same_right h (hn (v', v) hm) : s'.vars _ = s.vars _), h.bits, fun v => ?_, h.world, h.seen⟩,
    fun v u hm => ?_⟩
  · show s'.vars (given _ _ v) = s.vars v
    rw [given_other fun hm => by rw [hx v hm] at hv; cases hv]; exact h.vars v hv
  · show s'.vars (given _ _ v) < _
    by_cases hm : v ∈ C.new.params e'.to
    · exact hb' v hm ▸ h.bits' _
    · rw [given_other hm]; exact h.bits' v
  · have h0 := of_right hf (h.bits v)
    rcases hc (v, u) hm with (hs | ⟨hv, hs⟩) | ⟨w, hw, hwe, hs⟩
    · exact says_right hs h0
    · exact says_right hs (both_right h0 (h.vars v hv ▸ of_right hg (h.bits' v)))
    · simp only at hwe; subst hwe
      exact says_right hs (both_right h0 (h.names w.1 w.2 hw ▸ of_right hg (h.bits' _)))

/-! ### Both functions, however far -/

/-- What `check` found out about each block that stands for one. -/
def Ctx.Right (C : Ctx) : Prop := ∀ j t, C.stand j = some t → ∃ b', C.new.block j = some b' ∧ C.block t b' = true

/-- That every instruction does what its name says. -/
def Machine.DoesAll (M : Machine World) (f : Func) : Prop :=
  ∀ j b, f.block j = some b → (∀ i ∈ b.insts, M.Does i) ∧ ∀ i es, b.last = .other i es → M.Does i

/-- Both runs stand at one place: at blocks of which one stands for the other, or behind the functions, which gave the same. -/
structure Ctx.Same (C : Ctx) (r r' : State World × Place) : Prop where
  world : r'.1.world = r.1.world
  seen : r'.1.seen = r.1.seen
  place : match r.2, r'.2 with
    | .before j, .before j' => ∃ t, C.stand j' = some t ∧ t.old = j
    | .left gs, .left gs' => gs = gs'
    | _, _ => False

theorem run_block {M : Machine World} {f : Func} {n j : Nat} {b : Block} {s : State World} (hb : f.block j = some b) :
    M.run f (n + 1) j s =
      let s := M.steps b.insts s
      let go (e : Edge) (s : State World) := M.run f n e.to { s with vars := enter s.vars (f.params e.to) e.gives }
      match b.last with
      | .jump e => go e s
      | .branch c yes no => go (if s.vars c = 0 then no else yes) s
      | .ret gives => (s, .left (gives.map s.vars))
      | .other i next =>
        let r := M.step i s
        match next[r.2]? with
        | some e => go e r.1
        | none => (r.1, .left []) := by
  simp only [Machine.run, hb, Func.params]

theorem edges_at {C : Ctx} {n : Names} {f : Facts} : ∀ {es es' : List Edge}, C.edges n f es es' = true → ∀ k : Nat,
    (es[k]? = none ∧ es'[k]? = none) ∨ ∃ e e', es[k]? = some e ∧ es'[k]? = some e' ∧ C.edge n f e e' = true
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp [Ctx.edges] at h
  | _ :: _, [], h, _ => by simp [Ctx.edges] at h
  | e :: es, e' :: es', h, k => by
    simp only [Ctx.edges, Bool.and_eq_true] at h
    match k with
    | 0 => exact .inr ⟨e, e', rfl, rfl, h.1⟩
    | k + 1 => simpa using edges_at h.2 k

/-- How far the old function is behind the new one's `n` blocks: an entrance is a block that it doesn't have. -/
theorem run_same {M : Machine World} {C : Ctx} (hC : C.Right) (hd : M.DoesAll C.old) (hd' : M.DoesAll C.new) :
    ∀ (n : Nat) {j' : Nat} {t : Stands} {s s' : State World}, C.stand j' = some t → Agree C.X C.T t.names s s' → Holds t.facts s.vars →
      ∃ m, n ≤ (if t.asks then 2 * m + 1 else 2 * m) ∧ C.Same (M.run C.old m t.old s) (M.run C.new n j' s')
  | 0, _, t, _, _, ht, h, _ => ⟨0, Nat.zero_le _, h.world, h.seen, ⟨t, ht, rfl⟩⟩
  | n + 1, j', t, s, s', ht, h, hh => by
    have ih := fun {j' t s s'} => run_same hC hd hd' n (j' := j') (t := t) (s := s) (s' := s')
    obtain ⟨b', hb', hok⟩ := hC j' t ht
    unfold Ctx.block at hok
    rw [run_block hb']
    split at hok
    · -- an entrance
      next hask =>
      simp only [hask, ite_true]
      have go : ∀ {n' : Names} {f' g : Facts} {e : Edge}, ask C.X C.T t.names [] b'.insts = some (n', f') → Holds g (M.steps b'.insts s').vars →
          C.goesIn t.old t.facts n' (some g) e = true → ∃ m, n + 1 ≤ 2 * m + 1 ∧ C.Same (M.run C.old m t.old s)
            (M.run C.new n e.to { M.steps b'.insts s' with vars := enter (M.steps b'.insts s').vars (C.new.params e.to) e.gives }) := fun hak hhg he => by
        obtain ⟨u, hu, hask', ho, hau, hhu⟩ := goesIn_right (ask_right (hd' j' b' hb').1 h (fun v g hm => by simp at hm) hak).1 hh hhg he
        obtain ⟨m, hm, hsm⟩ := ih hu hau hhu
        simp only [hask', Bool.false_eq_true, ite_false] at hm
        exact ⟨m, by omega, ho ▸ hsm⟩
      split at hok
      · next n' f' e hak hl =>
        simp only [hl]
        exact go hak (ask_right (hd' j' b' hb').1 h (fun v g hm => by simp at hm) hak).2.1 hok
      · next n' f' c y z hak hl =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨ha, hf', hfit⟩ := ask_right (hd' j' b' hb').1 h (fun v g hm => by simp at hm) hak
        obtain ⟨g, hg, hhg⟩ := on_right (c := c) (hd' j' b' hb').1 hfit hf' ha.bits'
        simp only [hl]
        by_cases e : (M.steps b'.insts s').vars c = 0
        · simp only [e, ne_eq, not_true_eq_false, decide_false] at hg; rw [hg] at hok
          simp only [e, ite_true]; exact go hak hhg hok.2
        · simp only [e, ne_eq, not_false_eq_true, decide_true] at hg; rw [hg] at hok
          simp only [e, ite_false]; exact go hak hhg hok.1
      · cases hok
    · -- a block that does the same
      next hask =>
      split at hok
      case h_1 => cases hok
      case h_2 b hb =>
      split at hok
      case h_1 => cases hok
      case h_2 n' f' hfo =>
      obtain ⟨ha, hf', hfit⟩ := follow_right (hd t.old b hb).1 (hd' j' b' hb').1 h hh hfo
      simp only [hask, Bool.false_eq_true, ite_false]
      -- both go on, by `e` and by `e'`
      have go : ∀ {k : Names} {g : Facts} {r r' : State World} {e e' : Edge}, Agree C.X C.T k r r' → Holds g r.vars → C.edge k g e e' = true →
          ∃ m, n ≤ 2 * m + 1 ∧ C.Same (M.run C.old m e.to { r with vars := enter r.vars (C.old.params e.to) e.gives })
            (M.run C.new n e'.to { r' with vars := enter r'.vars (C.new.params e'.to) e'.gives }) := fun hr hg he => by
        obtain ⟨u, hu, ho, hau, hhu⟩ := edge_right hr hg he
        obtain ⟨m, hm, hsm⟩ := ih hu hau hhu
        exact ⟨m, by split at hm <;> omega, ho ▸ hsm⟩
      unfold Ctx.ends at hok
      split at hok
      · -- a jump
        next e e' hl hl' =>
        obtain ⟨m, hm, hs⟩ := go ha hf' hok
        exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl'] using hs⟩
      · -- a return
        next gs gs' hl hl' =>
        refine ⟨n + 1, by omega, ?_⟩
        rw [run_block hb]; simp only [hl, hl']
        exact ⟨ha.world, ha.seen, (alike_right ha hok).symm⟩
      · -- an instruction that says itself where it goes
        next i es i' es' hl hl' =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨⟨hi, hi'⟩, htw⟩, hes⟩ := hok
        have h1 := (hd t.old b hb).2 i es hl; have h1' := (hd' j' b' hb').2 i' es' hl'
        obtain ⟨hr, hw⟩ := twin_right ha h1 h1' hi hi' htw
        have hg : Holds (after f' i) (M.step i (M.steps b.insts s)).1.vars := by
          by_cases ho : i.op = .other
          · exact after_other hf' ho
          · exact after_right h1 (fits_nodup hi) hf' (fits_reads hi ha.bits) ho
        obtain hno | ⟨e, e', he, he', hee⟩ := edges_at hes (M.step i (M.steps b.insts s)).2
        · refine ⟨n + 1, by omega, ?_⟩
          rw [run_block hb]; simp only [hl, hl', hw, hno.1, hno.2]
          exact ⟨hr.world, hr.seen, rfl⟩
        · obtain ⟨m, hm, hs⟩ := go hr hg hee
          exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl', hw, he, he'] using hs⟩
      · -- a branch in both
        next c y z c' y' z' hl hl' =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hcc, hy⟩, hz⟩ := hok
        have hc := same_right ha hcc
        obtain ⟨g, hg, hhg⟩ := on_right (c := c) (hd t.old b hb).1 hfit hf' ha.bits
        by_cases e : (M.steps b.insts s).vars c = 0
        · simp only [e, ne_eq, not_true_eq_false, decide_false] at hg
          rw [hg] at hz
          obtain ⟨m, hm, hs⟩ := go ha hhg hz
          exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl', hc, e, ite_true] using hs⟩
        · simp only [e, ne_eq, not_false_eq_true, decide_true] at hg
          rw [hg] at hy
          obtain ⟨m, hm, hs⟩ := go ha hhg hy
          exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl', hc, e, ite_false] using hs⟩
      · -- a branch that's decided
        next c y z e' hl hl' =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hy, hz⟩ := hok
        obtain ⟨g, hg, hhg⟩ := on_right (c := c) (hd t.old b hb).1 hfit hf' ha.bits
        by_cases e : (M.steps b.insts s).vars c = 0
        · simp only [e, ne_eq, not_true_eq_false, decide_false] at hg
          rw [hg] at hz
          obtain ⟨m, hm, hs⟩ := go ha hhg hz
          exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl', e, ite_true] using hs⟩
        · simp only [e, ne_eq, not_false_eq_true, decide_true] at hg
          rw [hg] at hy
          obtain ⟨m, hm, hs⟩ := go ha hhg hy
          exact ⟨m + 1, by omega, by rw [run_block hb]; simpa only [hl, hl', e, ite_false] using hs⟩
      · cases hok

theorem check_right {C : Ctx} {entry : Nat} (h : C.check entry = true) :
    C.old.params entry = C.new.params entry ∧ C.Right ∧
      ∃ t, C.stand entry = some t ∧ t.old = entry ∧ t.names = [] ∧ t.facts = [] ∧ t.asks = false := by
  simp only [Ctx.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨h0, fun j t hj => ?_, ?_⟩
  · have hlt : j < C.stands.length := by
      simp only [Ctx.stand] at hj
      cases hn : C.stands[j]? with
      | none => simp [hn] at hj
      | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
    have := h2 j hlt
    simp only [hj] at this
    cases hb : C.new.block j with
    | none => simp [hb] at this
    | some b' =>
      simp only [hb, Bool.and_eq_true] at this
      exact ⟨b', rfl, this.2⟩
  · cases ht : C.stand entry with
    | none => simp [ht] at h1
    | some t => exact ⟨t, rfl, by simpa [ht, and_assoc] using h1⟩

/-- **Where the check says yes, the new function does what the old one does.** However far the new one has gone, the old one gets to the same
place in half as many blocks or more: every instruction that does more than compute words has read the same words, in the same order and in the
same world, and where the function is left, it's left with the same. `M` is any machine whose instructions do what their names say; `s` any
state in which each variable's value has as many bits as the variable. -/
theorem same_as_before {M : Machine World} {C : Ctx} {entry : Nat} (h : C.check entry = true) (hd : M.DoesAll C.old) (hd' : M.DoesAll C.new)
    (s : State World) (hs : ∀ v, s.vars v < 2 ^ C.T v) (n : Nat) : ∃ m, n ≤ 2 * m ∧ C.Same (M.run C.old m entry s) (M.run C.new n entry s) := by
  obtain ⟨_, hC, t, ht, ho, hn, hf, ha⟩ := check_right h
  obtain ⟨m, hm, hr⟩ := run_same hC hd hd' n ht (s := s) (s' := s)
    ⟨fun _ _ => rfl, fun v' v hm => by rw [hn] at hm; simp at hm, hs, hs, rfl, rfl⟩ (fun v g hm => by rw [hf] at hm; simp at hm)
  exact ⟨m, by simpa [ha] using hm, ho ▸ hr⟩

/-- A run that has left the function has. -/
theorem run_stays {M : Machine World} {f : Func} {t : State World} {gs : List Nat} :
    ∀ {m j : Nat} {s : State World}, M.run f m j s = (t, .left gs) → ∀ k, M.run f (m + k) j s = (t, .left gs)
  | 0, _, _, h, _ => by simp [Machine.run] at h
  | m + 1, j, s, h, k => by
    have ih := fun {j s} => run_stays (M := M) (f := f) (t := t) (gs := gs) (m := m) (j := j) (s := s)
    rw [show m + 1 + k = (m + k) + 1 by omega]
    cases hb : f.block j with
    | none => simp [Machine.run, hb] at h
    | some b =>
      rw [run_block hb] at h ⊢
      cases hl : b.last with
      | jump e => simp only [hl] at h ⊢; exact ih h k
      | branch c y n => simp only [hl] at h ⊢; exact ih h k
      | ret _ => simp only [hl] at h ⊢; exact h
      | other i next =>
        simp only [hl] at h ⊢
        split at h
        · exact ih h k
        · exact h

/-- **And the one is left where the other is,** with the same results, having done the same. -/
theorem left_alike {M : Machine World} {C : Ctx} {entry : Nat} (h : C.check entry = true) (hd : M.DoesAll C.old) (hd' : M.DoesAll C.new)
    (s : State World) (hs : ∀ v, s.vars v < 2 ^ C.T v) (gs : List Nat) (w : World) (seen : List (Nat × List Nat)) :
    (∃ m t, M.run C.old m entry s = (t, .left gs) ∧ t.world = w ∧ t.seen = seen) ↔
      ∃ n t, M.run C.new n entry s = (t, .left gs) ∧ t.world = w ∧ t.seen = seen := by
  constructor
  · rintro ⟨m, t, hm, rfl, rfl⟩
    obtain ⟨k, hk, hr⟩ := same_as_before h hd hd' s hs (2 * m)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    rw [run_stays hm d] at hr
    refine ⟨2 * m, (M.run C.new (2 * m) entry s).1, ?_, hr.world, hr.seen⟩
    have hp := hr.place
    cases he : (M.run C.new (2 * m) entry s).2 with
    | before j => simp [he] at hp
    | left gs' => simp only [he] at hp; subst hp; exact Prod.ext rfl he
  · rintro ⟨n, t, hn, rfl, rfl⟩
    obtain ⟨m, _, hr⟩ := same_as_before h hd hd' s hs n
    rw [hn] at hr
    refine ⟨m, (M.run C.old m entry s).1, ?_, hr.world.symm, hr.seen.symm⟩
    have hp := hr.place
    cases he : (M.run C.old m entry s).2 with
    | before j => simp [he] at hp
    | left gs' => simp only [he] at hp; subst hp; exact Prod.ext rfl he

/-- The state in which a function begins that is called with the words `ws`: the parameters of its first block get them, by their places. -/
def Func.called (f : Func) (entry : Nat) (ws : Nat → Nat) (s : State World) : State World :=
  { s with vars := define s.vars (f.params entry) ws }

/-- **A call of the new function is left where a call of the old one with the same words is,** with the same results, having done the same. (`s`: what
the variables hold that nothing has been given yet. No function reads one, as Cranelift's verifier sees to.) -/
theorem called_alike {M : Machine World} {C : Ctx} {entry : Nat} (h : C.check entry = true) (hd : M.DoesAll C.old) (hd' : M.DoesAll C.new)
    (ws : Nat → Nat) (hw : ∀ k v, (C.old.params entry)[k]? = some v → ws k < 2 ^ C.T v) (s : State World) (hs : ∀ v, s.vars v < 2 ^ C.T v)
    (gs : List Nat) (w : World) (seen : List (Nat × List Nat)) :
    (∃ m t, M.run C.old m entry (C.old.called entry ws s) = (t, .left gs) ∧ t.world = w ∧ t.seen = seen) ↔
      ∃ n t, M.run C.new n entry (C.new.called entry ws s) = (t, .left gs) ∧ t.world = w ∧ t.seen = seen := by
  have e : C.new.called entry ws s = C.old.called entry ws s := by simp only [Func.called, (check_right h).1]
  rw [e]
  refine left_alike h hd hd' _ (define_bits hs fun k n hk => ?_) gs w seen
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  exact hw k v hv

end Known

#print axioms Known.same_as_before
#print axioms Known.left_alike
#print axioms Known.called_alike
