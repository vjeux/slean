/-!
# A choice without a branch, checked

Where a block of a function ends on a condition, and each of its two ways only computes words and then goes on to one and the same block,
or leaves the function, the code generator lets the machine compute both, and takes the words of the right one by a `select`
(slean-ir's `jit/choices.rs`, spec 015 FR111). This file has a check of the result alone, beside the function as it was, and proves that
the two do the same (`Choices.same_as_before`): every instruction that does more than compute a word reads the same words, in the same
order and in the same world, and the function is left with the same results, or by neither.
-/

namespace Choices

/-- What is known of an instruction by its name. `total`: it gives words that depend on what it reads alone, and does nothing else (it
can't raise either). `choice`: one of these, which reads a condition and two words, and gives the first of them where the condition isn't
0, else the second. `other`: it may do anything. -/
inductive Kind where
  | other | total | choice
  deriving DecidableEq, Repr

/-- An instruction: `id` says which one; it reads variables and writes others, which are numbers. -/
structure Inst where
  id : Nat
  kind : Kind
  reads : List Nat
  writes : List Nat
  deriving DecidableEq, Repr

/-- A way to the block `to`, whose parameters get the values of the variables `gives`. -/
structure Edge where
  to : Nat
  gives : List Nat
  deriving DecidableEq, Repr

/-- How a block ends. `other`: by an instruction that says itself on which of its ways it goes on; where there is no such way, the function
is left. -/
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

/-- A function: its blocks by their numbers, `none` for one that it doesn't have. -/
abbrev Func := List (Option Block)

def Func.block (f : Func) (j : Nat) : Option Block := (f[j]?).join

/-! ## What a function does

`act id xs w` is what the instruction `id` does once it has read `xs`, in the world `w` (memory, whatever a call sees): what it writes,
the world after it, and which way it goes if its block ends with it. `truth` says of a word whether it isn't 0. -/

structure Machine (Val World : Type) where
  act : Nat → List Val → World → (Nat → Val) × World × Nat
  truth : Val → Bool

variable {Val World : Type}

/-- That `i` does what its kind says. -/
def Machine.Does (M : Machine Val World) (i : Inst) : Prop :=
  i.kind ≠ .other → (∀ xs w w', (M.act i.id xs w).2.1 = w ∧ (M.act i.id xs w).1 = (M.act i.id xs w').1) ∧
    (i.kind = .choice → ∀ c a b w, (M.act i.id [c, a, b] w).1 0 = if M.truth c then a else b)

/-- `seen`: what the instructions that may do anything have read, the latest first. -/
structure State (Val World : Type) where
  vars : Nat → Val
  world : World
  seen : List (Nat × List Val)

/-- The variables' values after `xs` were given the values `ys 0`, `ys 1`, … -/
def define (vs : Nat → Val) : List Nat → (Nat → Val) → Nat → Val
  | [], _ => vs
  | x :: xs, ys => fun v => if v = x then ys 0 else define vs xs (fun k => ys (k + 1)) v

/-- The variables' values in a block with the parameters `ps` that is entered with the values of `gives`. -/
def enter (vs : Nat → Val) (ps gives : List Nat) : Nat → Val := fun v => vs (((ps.zip gives).lookup v).getD v)

def Machine.step (M : Machine Val World) (i : Inst) (s : State Val World) : State Val World × Nat :=
  let xs := i.reads.map s.vars
  let r := M.act i.id xs s.world
  ({ vars := define s.vars i.writes r.1, world := r.2.1, seen := if i.kind = .other then (i.id, xs) :: s.seen else s.seen }, r.2.2)

def Machine.steps (M : Machine Val World) : List Inst → State Val World → State Val World
  | [], s => s
  | i :: is, s => M.steps is (M.step i s).1

/-- Where a run stands: before a block, or behind the function, which gave these. -/
inductive Place (Val : Type) where
  | before (j : Nat)
  | left (gives : List Val)

/-- A run through `n` blocks from the block `j` on, or until the function is left. -/
def Machine.run (M : Machine Val World) (f : Func) : Nat → Nat → State Val World → State Val World × Place Val
  | 0, j, s => (s, .before j)
  | n + 1, j, s =>
    match f.block j with
    | none => (s, .before j)
    | some b =>
      let s := M.steps b.insts s
      let go (e : Edge) (s : State Val World) := M.run f n e.to { s with vars := enter s.vars ((f.block e.to).elim [] (·.params)) e.gives }
      match b.last with
      | .jump e => go e s
      | .branch c yes no => go (if M.truth (s.vars c) then yes else no) s
      | .ret gives => (s, .left (gives.map s.vars))
      | .other i next =>
        let r := M.step i s
        match next[r.2]? with
        | some e => go e r.1
        | none => (r.1, .left [])

/-! ## The check

`extra` are the variables that only the new function gives values at once: whatever a way computes, and the choices. -/

/-- The variable of the old function that has, on some way, the value that `v` has in the new one: `v` itself, or what `names` says of an
extra one. -/
def nameOf (extra : List Nat) (names : List (Nat × Nat)) (v : Nat) : Option Nat :=
  if extra.contains v then names.lookup v else some v

/-- What the instructions `es` of the new function give where the condition `c` is `yes`, and the old one has the instructions `is` on that
way: whose values the extra variables have. `none`: they aren't all there, in their order, reading the same. -/
def follow (extra : List Nat) (c : Nat) (yes : Bool) : List Inst → List Inst → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], [], names => some names
  | [], _ :: _, _ => none
  | e :: es, is, names =>
    if is.head? = some e then
      if e.reads.all fun r => nameOf extra names r == some r then follow extra c yes es is.tail (e.writes.map (fun x => (x, x)) ++ names) else none
    else
      match e with
      | ⟨_, .choice, [c', a, b], [v]⟩ =>
        match nameOf extra names (if yes then a else b) with
        | some u => if c' = c then follow extra c yes es is ((v, u) :: names) else follow extra c yes es is names
        | none => follow extra c yes es is names
      | _ => follow extra c yes es is names

/-- Whether the new function goes on as the old one does, `names` saying whose values the extra variables have. -/
def goesOn (extra : List Nat) (names : List (Nat × Nat)) : Last → Last → Bool
  | .jump e, .jump e' => e.to == e'.to && e'.gives.map (nameOf extra names) == e.gives.map some
  | .ret gs, .ret gs' => gs'.map (nameOf extra names) == gs.map some
  | _, _ => false

/-- Whether the new function, once it has done `es` and ends its block with `last`, stands where the old one does that goes the way `e`:
right behind it, or behind the block it leads to. -/
def way (old : Func) (extra : List Nat) (c : Nat) (yes : Bool) (es : List Inst) (last : Last) (e : Edge) : Bool :=
  (match follow extra c yes es [] [] with
    | some names => goesOn extra names (.jump e) last
    | none => false) ||
  match old.block e.to with
  | some b => b.params == [] && b.insts.all (·.kind != .other) &&
      match follow extra c yes es b.insts [] with
      | some names => goesOn extra names b.last last
      | none => false
  | none => false

def Inst.free (extra : List Nat) (i : Inst) : Bool := i.reads.all (!extra.contains ·)

def Last.free (extra : List Nat) : Last → Bool
  | .jump e => e.gives.all (!extra.contains ·)
  | .branch c y n => !extra.contains c && y.gives.all (!extra.contains ·) && n.gives.all (!extra.contains ·)
  | .ret gs => gs.all (!extra.contains ·)
  | .other i next => i.free extra && next.all fun e => e.gives.all (!extra.contains ·)

/-- Whether the block `b'` of the new function does what `b` of the old one does, and the block on the way behind it. -/
def blockOk (old : Func) (extra : List Nat) (b b' : Block) : Bool :=
  b.params == b'.params && b.insts.all (·.free extra) &&
  if b.insts = b'.insts ∧ b.last = b'.last then b.last.free extra
  else match b.last with
    | .branch c yes no =>
      let es := b'.insts.drop b.insts.length
      b'.insts.take b.insts.length == b.insts && !extra.contains c && es.all (·.kind != .other) &&
      (es.flatMap (·.writes)).all extra.contains && decide (es.flatMap (·.writes)).Nodup &&
      way old extra c true es b'.last yes && way old extra c false es b'.last no
    | _ => false

/-- The variables that a block of the new function gives values and the old one's doesn't. -/
def extraOf (old new : Func) : List Nat :=
  (old.zip new).flatMap fun
    | (some b, some b') => if b.insts = b'.insts then [] else (b'.insts.drop b.insts.length).flatMap (·.writes)
    | _ => []

/-- Whether `new` does what `old` does, for a function that begins with the block `entry`. -/
def check (old new : Func) (entry : Nat) : Bool :=
  let extra := extraOf old new
  let there (j : Nat) := (new.block j).isSome
  there entry && new.length ≤ old.length &&
  (List.range new.length).all fun j =>
    match new.block j with
    | none => true
    | some b' =>
      (match old.block j with
        | some b => blockOk old extra b b'
        | none => false) &&
      match b'.last with
      | .jump e => there e.to
      | .branch _ y n => there y.to && there n.to
      | .ret _ => true
      | .other _ next => next.all fun e => there e.to

/-! ## The proof -/

/-- Both functions stand at the same place: only extra variables may have other values. -/
structure Agree (extra : List Nat) (s s' : State Val World) : Prop where
  vars : ∀ v, extra.contains v = false → s.vars v = s'.vars v
  world : s.world = s'.world
  seen : s.seen = s'.seen

theorem define_other {vs : Nat → Val} : ∀ {xs : List Nat} {ys : Nat → Val}, v ∉ xs → define vs xs ys v = vs v
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [define, h.1, ite_false]
    exact define_other h.2

/-- Where the same values are written over the same or over others, the variables written have the same. -/
theorem define_same {vs vs' : Nat → Val} : ∀ {xs : List Nat} {ys : Nat → Val}, v ∈ xs → define vs xs ys v = define vs' xs ys v
  | x :: xs, ys, h => by
    simp only [define]
    by_cases e : v = x
    · simp [e]
    · simp only [e, ite_false]
      exact define_same (by simpa [e] using h)

theorem define_agree {vs vs' : Nat → Val} (h : vs v = vs' v) {xs : List Nat} {ys : Nat → Val} : define vs xs ys v = define vs' xs ys v := by
  by_cases e : v ∈ xs
  · exact define_same e
  · rw [define_other e, define_other e, h]

theorem reads_agree {extra : List Nat} {s s' : State Val World} (h : Agree extra s s') {rs : List Nat}
    (hr : rs.all (!extra.contains ·) = true) : rs.map s.vars = rs.map s'.vars := by
  apply List.map_congr_left
  intro r hm
  exact h.vars r (by simpa using List.all_eq_true.mp hr r hm)

theorem step_agree {M : Machine Val World} {extra : List Nat} {s s' : State Val World} {i : Inst} (h : Agree extra s s')
    (hi : i.free extra = true) : Agree extra (M.step i s).1 (M.step i s').1 ∧ (M.step i s).2 = (M.step i s').2 := by
  have hx := reads_agree h hi
  have he : M.act i.id (i.reads.map s.vars) s.world = M.act i.id (i.reads.map s'.vars) s'.world := by rw [hx, h.world]
  refine ⟨⟨fun v hv => ?_, ?_, ?_⟩, ?_⟩
  · show define _ _ _ v = define _ _ _ v
    rw [he]; exact define_agree (h.vars v hv)
  · exact congrArg (·.2.1) he
  · simp only [Machine.step, hx, h.seen]
  · exact congrArg (·.2.2) he

theorem steps_agree {M : Machine Val World} {extra : List Nat} : ∀ {is : List Inst} {s s' : State Val World}, Agree extra s s' →
    is.all (·.free extra) = true → Agree extra (M.steps is s) (M.steps is s')
  | [], _, _, h, _ => h
  | i :: is, s, s', h, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hi
    exact steps_agree (is := is) (step_agree h hi.1).1 hi.2

theorem steps_append {M : Machine Val World} : ∀ {is js : List Inst} {s : State Val World}, M.steps (is ++ js) s = M.steps js (M.steps is s)
  | [], _, _ => rfl
  | _ :: is, _, _ => steps_append (is := is)

/-- What `follow` keeps: `names` tells whose values the extra variables have, none of which `todo` still writes. -/
structure Named (extra todo : List Nat) (names : List (Nat × Nat)) (s s' : State Val World) : Prop extends Agree extra s s' where
  names : ∀ v u, (v, u) ∈ names → s'.vars v = s.vars u ∧ v ∉ todo ∧ u ∉ todo

theorem lookup_mem : ∀ {l : List (Nat × Nat)} {v u : Nat}, l.lookup v = some u → (v, u) ∈ l
  | (a, b) :: l, v, u, h => by
    simp only [List.lookup] at h
    split at h
    · next e => simp only [beq_iff_eq] at e; simp only [Option.some.injEq] at h; subst e; subst h; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem nameOf_right {extra todo : List Nat} {names : List (Nat × Nat)} {s s' : State Val World} (h : Named extra todo names s s')
    (ht : ∀ x ∈ todo, extra.contains x = true) (hn : nameOf extra names v = some u) : s'.vars v = s.vars u ∧ u ∉ todo := by
  unfold nameOf at hn
  split at hn
  · obtain ⟨h1, _, h3⟩ := h.names v u (lookup_mem hn)
    exact ⟨h1, h3⟩
  · next hv =>
    simp only [Option.some.injEq] at hn
    subst hn
    have hv : extra.contains v = false := by simpa using hv
    exact ⟨(h.vars v hv).symm, fun hm => by rw [ht v hm] at hv; cases hv⟩

/-- An instruction that computes a word leaves the world alone. -/
theorem step_total {M : Machine Val World} {i : Inst} (hd : M.Does i) (hk : i.kind ≠ .other) (s : State Val World) :
    (M.step i s).1.world = s.world ∧ (M.step i s).1.seen = s.seen := by
  simp [Machine.step, hk, ((hd hk).1 _ _ s.world).1]

theorem follow_right {M : Machine Val World} {extra : List Nat} {c : Nat} {yes : Bool} (hc : extra.contains c = false) :
    ∀ {es is : List Inst} {names out : List (Nat × Nat)} {s s' : State Val World}, (∀ e ∈ es, M.Does e ∧ e.kind ≠ .other) →
      (∀ x ∈ es.flatMap (·.writes), extra.contains x = true) → (es.flatMap (·.writes)).Nodup →
      Named extra (es.flatMap (·.writes)) names s s' → M.truth (s.vars c) = yes → follow extra c yes es is names = some out →
      Named extra [] out (M.steps is s) (M.steps es s')
  | [], [], names, out, s, s', _, _, _, h, _, hf => by
    simp only [follow, Option.some.injEq] at hf; subst hf; exact h
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hf => by simp [follow] at hf
  | e :: es, is, names, out, s, s', hd, hx, hn, h, ht, hf => by
    obtain ⟨hde, hke⟩ := hd e (by simp)
    have hd' : ∀ e ∈ es, M.Does e ∧ e.kind ≠ .other := fun e' he => hd e' (by simp [he])
    simp only [List.flatMap_cons, List.mem_append] at hx
    have hx' : ∀ x ∈ es.flatMap (·.writes), extra.contains x = true := fun x hm => hx x (.inr hm)
    have ho : ∀ x ∈ (e :: es).flatMap (·.writes), extra.contains x = true := fun x hm => hx x (by simpa using hm)
    simp only [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨_, hn', hdis⟩ := hn
    obtain ⟨hw', hs'⟩ := step_total hde hke s'
    -- what the new function alone does leaves the common variables, and the old one, alone
    have hout : ∀ v, extra.contains v = false → (M.step e s').1.vars v = s'.vars v := fun v hv =>
      define_other fun hm => by rw [hx v (.inl hm)] at hv; cases hv
    have hkeep : Named extra (es.flatMap (·.writes)) names s (M.step e s').1 := by
      refine ⟨⟨fun v hv => (h.vars v hv).trans (hout v hv).symm, h.world.trans hw'.symm, h.seen.trans hs'.symm⟩, fun v u hm => ?_⟩
      obtain ⟨h1, h2, h3⟩ := h.names v u hm
      simp only [List.flatMap_cons, List.mem_append, not_or] at h2 h3
      exact ⟨(define_other h2.1).trans h1, h2.2, h3.2⟩
    simp only [follow] at hf
    split at hf
    · -- both do it
      next hh =>
      split at hf
      case isFalse => cases hf
      case isTrue hr =>
      obtain ⟨is, rfl⟩ : ∃ t, is = e :: t := by
        cases is with
        | nil => simp at hh
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨t, by rw [hh]⟩
      simp only [List.tail_cons] at hf
      obtain ⟨hw, hs⟩ := step_total hde hke s
      have hxs : e.reads.map s.vars = e.reads.map s'.vars := by
        apply List.map_congr_left
        intro r hm
        have hr := List.all_eq_true.mp hr r hm
        exact (nameOf_right h ho (by simpa using hr)).1.symm
      have hv : ∀ v, s.vars v = s'.vars v → (M.step e s).1.vars v = (M.step e s').1.vars v := fun v hv => by
        simp only [Machine.step, hxs, ((hde hke).1 _ s.world s'.world).2]
        exact define_agree hv
      have hv' : ∀ v ∈ e.writes, (M.step e s).1.vars v = (M.step e s').1.vars v := fun v hv => by
        simp only [Machine.step, hxs, ((hde hke).1 _ s.world s'.world).2]
        exact define_same hv
      refine follow_right (es := es) (s := (M.step e s).1) hc hd' hx' hn' ⟨⟨fun v hv0 => hv v (h.vars v hv0), hw.trans (h.world.trans hw'.symm), hs.trans (h.seen.trans hs'.symm)⟩,
        fun v u hm => ?_⟩ ?_ hf
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx0, he⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have : x ∉ es.flatMap (·.writes) := fun h2 => hdis x hx0 x h2 rfl
          exact ⟨(hv' x hx0).symm, this, this⟩
        · obtain ⟨h1, h2, h3⟩ := h.names v u hm
          simp only [List.flatMap_cons, List.mem_append, not_or] at h2 h3
          refine ⟨?_, h2.2, h3.2⟩
          show define _ _ _ v = define _ _ _ u
          rw [define_other h2.1, define_other h3.1, h1]
      · have : (M.step e s).1.vars c = s.vars c := define_other fun hm => by rw [hx c (.inl hm)] at hc; cases hc
        rw [this]; exact ht
    · split at hf
      · -- a choice
        rename_i i c' a b v hh _
        split at hf
        · rename_i u hu
          split at hf
          · rename_i hcc
            subst hcc
            refine follow_right (es := es) hc hd' hx' hn' ⟨hkeep.toAgree, fun x y hm => ?_⟩ ht hf
            rcases List.mem_cons.mp hm with hm | hm
            · simp only [Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              obtain ⟨h1, h2⟩ := nameOf_right h ho hu
              simp only [List.flatMap_cons, List.mem_append, not_or] at h2
              refine ⟨?_, fun h2 => hdis x (by simp) x h2 rfl, h2.2⟩
              rw [← h1]
              have hch := (hde hke).2 rfl (s'.vars c') (s'.vars a) (s'.vars b) s'.world
              have hcc : M.truth (s'.vars c') = yes := by rw [← h.vars c' hc]; exact ht
              show define s'.vars [x] _ x = _
              simp only [define, ite_true]
              refine hch.trans ?_
              rw [hcc]
              cases yes <;> rfl
            · exact hkeep.names x y hm
          · exact follow_right (es := es) hc hd' hx' hn' hkeep ht hf
        · exact follow_right (es := es) hc hd' hx' hn' hkeep ht hf
      · exact follow_right (es := es) hc hd' hx' hn' hkeep ht hf

/-- From where the new function starts what it does at once. -/
theorem named_of_agree {extra todo : List Nat} {s s' : State Val World} (h : Agree extra s s') : Named extra todo [] s s' :=
  ⟨h, fun _ _ hm => by simp at hm⟩

/-- The values that a block's parameters get are the same, where those given have the same values. -/
theorem enter_agree {extra : List Nat} {vs vs' : Nat → Val} (h : ∀ v, extra.contains v = false → vs v = vs' v) :
    ∀ {ps gs gs' : List Nat}, gs'.map vs' = gs.map vs → ∀ v, extra.contains v = false → enter vs ps gs v = enter vs' ps gs' v
  | [], _, _, _, v, hv => by simpa [enter] using h v hv
  | _ :: _, [], [], _, v, hv => by simpa [enter] using h v hv
  | _ :: _, [], _ :: _, hg, _, _ => by simp at hg
  | _ :: _, _ :: _, [], hg, _, _ => by simp at hg
  | p :: ps, g :: gs, g' :: gs', hg, v, hv => by
    simp only [List.map_cons, List.cons.injEq] at hg
    have ih := enter_agree h (ps := ps) hg.2 v hv
    simp only [enter, List.zip_cons_cons, List.lookup] at ih ⊢
    split
    · simpa using hg.1.symm
    · exact ih

theorem named_values {extra : List Nat} {names : List (Nat × Nat)} {s s' : State Val World} (h : Named extra [] names s s') :
    ∀ {gs gs' : List Nat}, gs'.map (nameOf extra names) = gs.map some → gs'.map s'.vars = gs.map s.vars
  | [], [], _ => rfl
  | [], _ :: _, hg => by simp at hg
  | _ :: _, [], hg => by simp at hg
  | g :: gs, g' :: gs', hg => by
    simp only [List.map_cons, List.cons.injEq] at hg ⊢
    exact ⟨(nameOf_right h (by simp) hg.1).1, named_values h hg.2⟩

/-- Both runs stand at one place, where only extra variables may have other values. -/
structure Same (extra : List Nat) (r r' : State Val World × Place Val) : Prop where
  agree : Agree extra r.1 r'.1
  place : r.2 = r'.2

/-- What `check` found out about each block. -/
structure Fits (old new : Func) (extra : List Nat) : Prop where
  ok : ∀ {j b'}, new.block j = some b' → ∃ b, old.block j = some b ∧ blockOk old extra b b' = true
  there : ∀ {j b'}, new.block j = some b' → match b'.last with
    | .jump e => (new.block e.to).isSome
    | .branch _ y n => (new.block y.to).isSome ∧ (new.block n.to).isSome
    | .ret _ => True
    | .other _ next => ∀ e ∈ next, (new.block e.to).isSome

theorem block_params {old new : Func} {extra : List Nat} (hf : Fits old new extra) {j : Nat} (hj : (new.block j).isSome) :
    (old.block j).elim [] (·.params) = (new.block j).elim [] (·.params) := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨b, hb, hok⟩ := hf.ok hb'
  simp only [blockOk, Bool.and_eq_true, beq_iff_eq] at hok
  simp [hb, hb', hok.1.1]

/-- That every block's instructions do what their kinds say. -/
def Machine.DoesAll (M : Machine Val World) (f : Func) : Prop := ∀ j b, f.block j = some b → ∀ i ∈ b.insts, M.Does i

/-- Going the way `e`, from states that agree. -/
theorem go_same {M : Machine Val World} {old new : Func} {extra : List Nat} (hf : Fits old new extra) {n : Nat}
    (ih : ∀ {j} {s s' : State Val World}, (new.block j).isSome → Agree extra s s' → ∃ m, n ≤ m ∧ Same extra (M.run old m j s) (M.run new n j s'))
    {j : Nat} {gs gs' : List Nat} {s s' : State Val World} (h : Agree extra s s') (hj : (new.block j).isSome) (hg : gs'.map s'.vars = gs.map s.vars) :
    ∃ m, n ≤ m ∧ Same extra (M.run old m j { s with vars := enter s.vars ((old.block j).elim [] (·.params)) gs })
      (M.run new n j { s' with vars := enter s'.vars ((new.block j).elim [] (·.params)) gs' }) :=
  ih hj ⟨by rw [block_params hf hj]; exact enter_agree h.vars hg, h.world, h.seen⟩

theorem enter_none (vs : Nat → Val) (gs : List Nat) : enter vs [] gs = vs := by funext v; simp [enter]

theorem run_same {M : Machine Val World} {old new : Func} {extra : List Nat} (hf : Fits old new extra) (hd : M.DoesAll new) :
    ∀ (n : Nat) {j : Nat} {s s' : State Val World}, (new.block j).isSome → Agree extra s s' →
      ∃ m, n ≤ m ∧ Same extra (M.run old m j s) (M.run new n j s')
  | 0, _, _, _, _, h => ⟨0, Nat.le_refl 0, h, rfl⟩
  | n + 1, j, s, s', hj, h => by
    have ih := fun {j s s'} => run_same hf hd n (j := j) (s := s) (s' := s')
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨b, hb, hok⟩ := hf.ok hb'
    have hth := hf.there hb'
    simp only [blockOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨_, hfree⟩, hok⟩ := hok
    have ha : Agree extra (M.steps b.insts s) (M.steps b.insts s') := steps_agree h hfree
    split at hok
    · -- the block is as it was
      next he =>
      obtain ⟨hei, hel⟩ := he
      rw [← hel] at hth
      have hnew : M.run new (n + 1) j s' = M.run new (n + 1) j s' := rfl
      cases hl : b.last with
      | jump e =>
        simp only [hl, Last.free] at hok hth
        obtain ⟨m, hm, hs⟩ := go_same hf ih ha hth (reads_agree ha hok).symm
        exact ⟨m + 1, by omega, by simpa only [Machine.run, hb, hb', ← hei, ← hel, hl] using hs⟩
      | branch c y no =>
        simp only [hl, Last.free, Bool.and_eq_true, Bool.not_eq_true'] at hok hth
        have hc := ha.vars c hok.1.1
        cases ht : M.truth ((M.steps b.insts s').vars c) with
        | true =>
          obtain ⟨m, hm, hs⟩ := go_same hf ih ha hth.1 (reads_agree ha hok.1.2).symm
          exact ⟨m + 1, by omega, by simpa only [Machine.run, hb, hb', ← hei, ← hel, hl, hc, ht, ite_true] using hs⟩
        | false =>
          obtain ⟨m, hm, hs⟩ := go_same hf ih ha hth.2 (reads_agree ha hok.2).symm
          exact ⟨m + 1, by omega, by simpa only [Machine.run, hb, hb', ← hei, ← hel, hl, hc, ht, Bool.false_eq_true, ite_false] using hs⟩
      | ret gs =>
        simp only [hl, Last.free] at hok
        exact ⟨n + 1, Nat.le_refl _, by
          simp only [Machine.run, hb, hb', ← hei, ← hel, hl]
          exact ⟨ha, by rw [reads_agree ha hok]⟩⟩
      | other i next =>
        simp only [hl, Last.free, Bool.and_eq_true] at hok hth
        obtain ⟨hsa, hsw⟩ := step_agree (M := M) ha hok.1
        cases hnx : next[(M.step i (M.steps b.insts s')).2]? with
        | none => exact ⟨n + 1, Nat.le_refl _, by
            simp only [Machine.run, hb, hb', ← hei, ← hel, hl, hsw, hnx]; exact ⟨hsa, rfl⟩⟩
        | some e =>
          have hem := List.mem_of_getElem? hnx
          obtain ⟨m, hm, hs⟩ := go_same hf ih hsa (hth e hem) (reads_agree hsa (List.all_eq_true.mp hok.2 e hem)).symm
          exact ⟨m + 1, by omega, by simpa only [Machine.run, hb, hb', ← hei, ← hel, hl, hsw, hnx] using hs⟩
    · -- a choice
      split at hok
      case h_2 => cases hok
      case h_1 c yes no hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨htake, hc⟩, hno⟩, hex⟩, hnd⟩, hy⟩, hn⟩ := hok
      have hins : b'.insts = b.insts ++ b'.insts.drop b.insts.length := by
        conv => lhs; rw [← List.take_append_drop b.insts.length b'.insts, htake]
      generalize b'.insts.drop b.insts.length = es at hins hno hex hnd hy hn
      have hdo : ∀ e ∈ es, M.Does e ∧ e.kind ≠ .other := fun e he =>
        ⟨hd j b' hb' e (by rw [hins]; simp [he]), by simpa using List.all_eq_true.mp hno e he⟩
      have hx : ∀ x ∈ es.flatMap (·.writes), extra.contains x = true := List.all_eq_true.mp hex
      have hcv := ha.vars c hc
      -- one way of the two, `e`, which the old function goes
      have go : ∀ (yes' : Bool) (e : Edge), M.truth ((M.steps b.insts s).vars c) = yes' → (if yes' then yes else no) = e →
          way old extra c yes' es b'.last e = true →
          ∃ m, n + 1 ≤ m ∧ Same extra (M.run old m j s) (M.run new (n + 1) j s') := by
        intro yes' e ht he hw
        have hold : ∀ k, M.run old (k + 1) j s = M.run old k e.to
            { M.steps b.insts s with vars := enter (M.steps b.insts s).vars ((old.block e.to).elim [] (·.params)) e.gives } := by
          intro k; simp only [Machine.run, hb, hl, ht, he]
        have hnw : ∀ k, M.run new (k + 1) j s' = (match b'.last with
            | .jump e => M.run new k e.to { M.steps es (M.steps b.insts s') with
                vars := enter (M.steps es (M.steps b.insts s')).vars ((new.block e.to).elim [] (·.params)) e.gives }
            | .ret gs => (M.steps es (M.steps b.insts s'), .left (gs.map (M.steps es (M.steps b.insts s')).vars))
            | _ => M.run new (k + 1) j s') := by
          intro k; cases hl' : b'.last <;> simp only [Machine.run, hb', hl', hins, steps_append]
        simp only [way, Bool.or_eq_true] at hw
        rcases hw with hw | hw
        · -- right behind it
          split at hw
          case h_2 => cases hw
          case h_1 names hfo =>
          have hN := follow_right hc hdo hx hnd (named_of_agree ha) ht hfo
          cases hl' : b'.last with
          | jump e' =>
            simp only [hl', goesOn, Bool.and_eq_true, beq_iff_eq] at hw hth
            obtain ⟨hto, hg⟩ := hw
            obtain ⟨m, hm, hs⟩ := go_same hf ih hN.toAgree hth (named_values hN hg)
            refine ⟨m + 1, by omega, ?_⟩
            rw [hold, hnw, hl', hto]; exact hs
          | _ => simp [hl', goesOn] at hw
        · -- through a block of its own
          split at hw
          case h_2 => cases hw
          case h_1 b2 hb2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          obtain ⟨⟨hp, hno2⟩, hw⟩ := hw
          split at hw
          case h_2 => cases hw
          case h_1 names hfo =>
          have hN := follow_right hc hdo hx hnd (named_of_agree ha) ht hfo
          have hin : ({ M.steps b.insts s with vars := enter (M.steps b.insts s).vars ((old.block e.to).elim [] (·.params)) e.gives } : State Val World) =
              M.steps b.insts s := by simp [hb2, hp, enter_none]
          cases hl' : b'.last with
          | jump e' =>
            cases hl2 : b2.last with
            | jump e2 =>
              simp only [hl', hl2, goesOn, Bool.and_eq_true, beq_iff_eq] at hw hth
              obtain ⟨hto, hg⟩ := hw
              obtain ⟨m, hm, hs⟩ := go_same hf ih hN.toAgree hth (named_values hN hg)
              refine ⟨m + 2, by omega, ?_⟩
              rw [hold, hnw, hl', hin]
              simp only [Machine.run, hb2, hl2]
              rw [hto]; exact hs
            | _ => simp [hl', hl2, goesOn] at hw
          | ret gs' =>
            cases hl2 : b2.last with
            | ret gs =>
              simp only [hl', hl2, goesOn, beq_iff_eq] at hw
              refine ⟨n + 2, by omega, ?_⟩
              rw [hold, hnw, hl', hin]
              simp only [Machine.run, hb2, hl2]
              exact ⟨hN.toAgree, by rw [named_values hN hw]⟩
            | _ => simp [hl', hl2, goesOn] at hw
          | _ => cases hl2 : b2.last <;> simp [hl', hl2, goesOn] at hw
      cases ht : M.truth ((M.steps b.insts s).vars c) with
      | true => exact go true yes ht rfl hy
      | false => exact go false no ht rfl hn

theorem check_fits {old new : Func} {entry : Nat} (h : check old new entry = true) :
    Fits old new (extraOf old new) ∧ (new.block entry).isSome := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨he, _⟩, h⟩ := h
  have at_ : ∀ {j b'}, new.block j = some b' → j < new.length := fun {j b'} hj => by
    simp only [Func.block] at hj
    cases hn : new[j]? with
    | none => simp [hn] at hj
    | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
  refine ⟨⟨fun {j b'} hj => ?_, fun {j b'} hj => ?_⟩, he⟩
  · have := (h j (at_ hj))
    simp only [hj, Bool.and_eq_true] at this
    cases hb : old.block j with
    | none => simp [hb] at this
    | some b => exact ⟨b, rfl, by simpa [hb] using this.1⟩
  · have := (h j (at_ hj))
    simp only [hj, Bool.and_eq_true] at this
    cases hl : b'.last <;> simp_all

/-- **Where the check says yes, the new function does what the old one does.** However far the new one has gone, the old one gets to the
same place in as many blocks or more: every instruction that does more than compute a word has read the same words, in the same order and in
the same world, and where the function is left, it's left with the same. `M` is any machine whose instructions do what their kinds say. -/
theorem same_as_before {M : Machine Val World} {old new : Func} {entry : Nat} (h : check old new entry = true) (hd : M.DoesAll new)
    (s : State Val World) (n : Nat) : ∃ m, n ≤ m ∧ Same (extraOf old new) (M.run old m entry s) (M.run new n entry s) := by
  obtain ⟨hf, he⟩ := check_fits h
  exact run_same hf hd n he ⟨fun _ _ => rfl, rfl, rfl⟩

/-- A run that has left the function has. -/
theorem run_stays {M : Machine Val World} {f : Func} {t : State Val World} {gs : List Val} :
    ∀ {m j : Nat} {s : State Val World}, M.run f m j s = (t, .left gs) → ∀ k, M.run f (m + k) j s = (t, .left gs)
  | 0, _, _, h, _ => by simp [Machine.run] at h
  | m + 1, j, s, h, k => by
    have ih := fun {j s} => run_stays (M := M) (f := f) (t := t) (gs := gs) (m := m) (j := j) (s := s)
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [Machine.run] at h ⊢
    cases hb : f.block j with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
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
theorem left_alike {M : Machine Val World} {old new : Func} {entry : Nat} (h : check old new entry = true) (hd : M.DoesAll new)
    (s : State Val World) (gs : List Val) (w : World) (seen : List (Nat × List Val)) :
    (∃ m t, M.run old m entry s = (t, .left gs) ∧ t.world = w ∧ t.seen = seen) ↔
      ∃ n t, M.run new n entry s = (t, .left gs) ∧ t.world = w ∧ t.seen = seen := by
  constructor
  · rintro ⟨m, t, hm, rfl, rfl⟩
    obtain ⟨k, hk, hs⟩ := same_as_before h hd s m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [run_stays hm d] at hs
    exact ⟨m, (M.run new m entry s).1, Prod.ext rfl hs.place.symm, hs.agree.world.symm, hs.agree.seen.symm⟩
  · rintro ⟨n, t, hn, rfl, rfl⟩
    obtain ⟨m, _, hs⟩ := same_as_before h hd s n
    rw [hn] at hs
    exact ⟨m, (M.run old m entry s).1, Prod.ext rfl hs.place, hs.agree.world, hs.agree.seen⟩

end Choices

#print axioms Choices.same_as_before
#print axioms Choices.left_alike
