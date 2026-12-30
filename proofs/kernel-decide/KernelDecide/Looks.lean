import KernelDecide.Terms
/-!
# The maker (`engines/slean-kernel/src/rules/make.rs`): what's looked at, and its steps

What's looked at is a term under an environment, and what becomes of its value. Said here is which closed term that is, for given terms of the function's variables, and that each step
which makes no code goes to an equal one. The steps are a relation: which of them is taken, and when none is taken any more, is a choice (`UNFOLDS`, `CHOICES`, `PARTS`).
-/
namespace Rules

/-- A closed term. -/
abbrev CTm := { t : Tm // t.Closed }

theorem closed_app {f a : Tm} (hf : f.Closed) (ha : a.Closed) : (Tm.app f a).Closed := ⟨hf, ha⟩

theorem closed_apps {f : Tm} (hf : f.Closed) : ∀ {as : List Tm}, (∀ a ∈ as, a.Closed) → (f.apps as).Closed := by
  intro as h
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (closed_app hf (h a (List.mem_cons_self ..))) fun b m => h b (List.mem_cons_of_mem _ m)

/-- What the function's variables, and the terms that are looked at in it, stand for: by their slots. -/
abbrev Den := Nat → CTm

/-- The slot of the variable `i`: `env` are those bound since the function's term, the innermost first, `named` the variables that the term itself names (`Under::of_vars`). -/
def slotOf (named env : List Nat) (i : Nat) : Option Nat :=
  if i < env.length then env[i]? else named.idxOf? (i - env.length)

/-- What a term's variables stand for. One that has no slot is any closed term: nobody goes on with it. -/
def Den.env (D : Den) (named env : List Nat) (i : Nat) : Tm := match slotOf named env i with
  | some s => (D s).1
  | none => .sort 0

theorem Den.env_closed (D : Den) (named env : List Nat) (i : Nat) : (D.env named env i).Closed := by
  unfold Den.env; split
  · exact (D _).2
  · trivial

theorem Den.env_cons (D : Den) (named env : List Nat) (s : Nat) : D.env named (s :: env) = Tm.cons (D s).1 (D.env named env) := by
  funext i
  cases i with
  | zero => simp [Den.env, slotOf, Tm.cons]
  | succ i => simp [Den.env, slotOf, Tm.cons, Nat.add_lt_add_iff_right]

/-- What's looked at (`At`). -/
inductive Look_ where
  | term (e : Tm) (env : List Nat)
  | slot (s : Nat)

/-- What becomes of it (`Frame`), the next one first. A projection says of which type. -/
inductive Frame where
  | arg (s : Nat)
  | proj (s i : Nat)

def Den.look (D : Den) (named : List Nat) : Look_ → Tm
  | .term e env => e.inst (D.env named env) 0
  | .slot s => (D s).1

def Den.frame (D : Den) (t : Tm) : Frame → Tm
  | .arg s => .app t (D s).1
  | .proj s i => .proj s i t

/-- The term that's meant. -/
def Den.all (D : Den) (named : List Nat) (at_ : Look_) (ctx : List Frame) : Tm := ctx.foldl D.frame (D.look named at_)

theorem Den.look_closed (D : Den) (named : List Nat) : ∀ at_, (D.look named at_).Closed
  | .term _ _ => Tm.below_inst (D.env_closed named _)
  | .slot s => (D s).2

theorem Den.frames_closed (D : Den) : ∀ {ctx : List Frame} {t : Tm}, t.Closed → (ctx.foldl D.frame t).Closed
  | [], _, h => h
  | .arg s :: ctx, _, h => D.frames_closed (ctx := ctx) (closed_app h (D s).2)
  | .proj _ _ :: ctx, _, h => D.frames_closed (ctx := ctx) h

variable {O : Type} {E : World O} {T : Theory E}

/-- What's under the frames of a good term is good. -/
theorem frames_ok (D : Den) : ∀ {ctx : List Frame} {t : Tm}, T.ok (ctx.foldl D.frame t) → T.ok t
  | [], _, h => h
  | .arg _ :: ctx, _, h => T.fn (frames_ok D (ctx := ctx) h)
  | .proj .. :: ctx, _, h => T.inner (frames_ok D (ctx := ctx) h)

theorem frames_same (D : Den) : ∀ {ctx : List Frame} {t u : Tm}, T.ok (ctx.foldl D.frame t) → T.Same t u → T.Same (ctx.foldl D.frame t) (ctx.foldl D.frame u)
  | [], _, _, _, h => h
  | .arg s :: ctx, t, _, k, h => frames_same D (ctx := ctx) k (.app (frames_ok (t := .app t (D s).1) D (ctx := ctx) k) h (.refl _))
  | .proj a b :: ctx, t, _, k, h => frames_same D (ctx := ctx) k (.proj (frames_ok (t := .proj a b t) D (ctx := ctx) k) h)

theorem frames_args (D : Den) : ∀ (ss : List Nat) (ctx : List Frame) (t : Tm),
    (ss.map Frame.arg ++ ctx).foldl D.frame t = ctx.foldl D.frame (t.apps (ss.map fun s => (D s).1))
  | [], _, _ => rfl
  | s :: ss, ctx, t => frames_args D ss ctx (.app t (D s).1)

/-- What the maker knows of a slot (`Val`). -/
inductive Val where
  /-- It's this variable. -/
  | var (x : Nat)
  | term (e : Tm) (env : List Nat)
  /-- A term that's a constructor. -/
  | made (e : Tm) (env : List Nat) (c : Nat) (its : List Nat)

/-- What the maker knows of a variable (`Under::known`, `Under::taken`). -/
inductive Fact where
  /-- `x` is the constructor `c` with the fields in these slots. -/
  | con (x c : Nat) (its : List Nat)
  /-- `y` is the field `i`, of the structure `t`, of `x`. -/
  | field (x i t y : Nat)

/-- `t` is the constructor `c`, at some levels and as many parameters as it has, with the fields `fs`; and not a number's. -/
def IsC (E : World O) (c : Nat) (fs : List Tm) (t : Tm) : Prop :=
  ∃ ls ps s np nf, E.ctor c = some (s, np, nf) ∧ ps.length = np ∧ t = (Tm.const c ls).apps (ps ++ fs) ∧ (∀ p ∈ ps, p.Closed) ∧ ¬E.Succ c ls

/-- The slots are what's known of them, where the function's variables stand for `σ`. -/
def Knows (T : Theory E) (D : Den) (named : List Nat) (σ : List CTm) (s : Nat) : Val → Prop
  | .var x => ∃ t, σ[x]? = some t ∧ T.Same t.1 (D s).1
  | .term e env => (D s).1 = e.inst (D.env named env) 0
  | .made e env c its => (D s).1 = e.inst (D.env named env) 0 ∧ IsC E c (its.map fun i => (D i).1) (D s).1

/-- A variable is what's known of it. -/
def IsSo (T : Theory E) (D : Den) (σ : List CTm) : Fact → Prop
  | .con x c its => ∃ t, σ[x]? = some t ∧ ∃ u, IsC E c (its.map fun i => (D i).1) u ∧ T.Same t.1 u
  | .field x i t y => ∃ a b, σ[x]? = some a ∧ σ[y]? = some b ∧ T.Same b.1 (.proj t i a.1)

/-- The slots that a value names, and the variables that an environment names. -/
def Val.slots (named : List Nat) : Val → Nat → Prop
  | .var _, _ => False
  | .made _ env _ its, s => s ∈ its ∨ s ∈ env ∨ s < named.length
  | .term _ env, s => s ∈ env ∨ s < named.length

/-- And those that a fact names. -/
def Fact.slots : Fact → Nat → Prop
  | .con _ _ its, s => s ∈ its
  | .field .., _ => False

/-- A term under an environment, if it's no variable. -/
def Val.term? : Val → Option (Tm × List Nat)
  | .var _ => none
  | .term e env | .made e env _ _ => some (e, env)

/-- The slots, and the facts about variables, the newest first. `terms`: what each slot stands for, which stays as it was when the slot was made (`Under::terms`). -/
structure Slots where
  vals : List Val
  facts : List Fact
  terms : List Val

abbrev Slots.length (S : Slots) : Nat := S.vals.length
def Slots.push (S : Slots) (v : Val) : Slots := { S with vals := S.vals ++ [v], terms := S.terms ++ [v] }
def Slots.set (S : Slots) (s : Nat) (v : Val) : Slots := { S with vals := S.vals.set s v }
def Slots.add (S : Slots) (f : Fact) : Slots := { S with facts := f :: S.facts }

/-- What a slot stands for: a variable of the function, which is one term all through, or a term under an environment. (`Knows` says what's found out of it: something equal.) -/
def Stands (D : Den) (named : List Nat) (σ : List CTm) (s : Nat) : Val → Prop
  | .var x => σ[x]? = some (D s)
  | .term e env | .made e env _ _ => (D s).1 = e.inst (D.env named env) 0

/-- Every slot that's named is there, and each is what's known of it. -/
structure Ok (T : Theory E) (D : Den) (named : List Nat) (σ : List CTm) (S : Slots) : Prop where
  first : named.length ≤ S.length
  there : ∀ (s : Nat) (v : Val), S.vals[s]? = some v → ∀ i, v.slots named i → i < S.length
  knows : ∀ (s : Nat) (v : Val), S.vals[s]? = some v → Knows T D named σ s v
  facts_in : ∀ f ∈ S.facts, ∀ i, f.slots i → i < S.length
  facts : ∀ f ∈ S.facts, IsSo T D σ f
  size : S.terms.length = S.length
  there' : ∀ (s : Nat) (v : Val), S.terms[s]? = some v → ∀ i, v.slots named i → i < S.length
  stands : ∀ (s : Nat) (v : Val), S.terms[s]? = some v → Stands D named σ s v
  /-- Each stands for a good term. -/
  good : ∀ s, s < S.length → T.ok (D s).1

/-- What's looked at names only slots that are there. -/
def Look_.in_ (n : Nat) : Look_ → Prop
  | .term _ env => ∀ s ∈ env, s < n
  | .slot s => s < n

def Frame.in_ (n : Nat) : Frame → Prop
  | .arg s => s < n
  | .proj .. => True

def There (n : Nat) (at_ : Look_) (ctx : List Frame) : Prop := at_.in_ n ∧ ∀ f ∈ ctx, f.in_ n

/-! ## More slots -/

/-- The same for the slots that there are. -/
def Alike (n : Nat) (D D' : Den) : Prop := ∀ s, s < n → D s = D' s

theorem slotOf_lt {named env : List Nat} {n i s : Nat} (h : slotOf named env i = some s) (hn : named.length ≤ n) (he : ∀ s ∈ env, s < n) : s < n := by
  unfold slotOf at h
  split at h
  · exact he s (List.mem_of_getElem? h)
  · exact Nat.lt_of_lt_of_le (by simpa using (List.findIdx?_eq_some_iff_getElem.1 (by simpa [List.idxOf?] using h)).1) hn

theorem env_alike {n : Nat} {D D' : Den} (a : Alike n D D') {named env : List Nat} (hn : named.length ≤ n) (he : ∀ s ∈ env, s < n) : D.env named env = D'.env named env := by
  funext i
  unfold Den.env
  split
  · rename_i s h; rw [a s (slotOf_lt h hn he)]
  · rfl

theorem look_alike {n : Nat} {D D' : Den} (a : Alike n D D') {named : List Nat} (hn : named.length ≤ n) : ∀ {at_ : Look_}, at_.in_ n → D.look named at_ = D'.look named at_
  | .term _ _, h => by simp only [Den.look, env_alike a hn h]
  | .slot s, h => by simp only [Den.look, a s h]

theorem frames_alike {n : Nat} {D D' : Den} (a : Alike n D D') : ∀ {ctx : List Frame} {t : Tm}, (∀ f ∈ ctx, f.in_ n) → ctx.foldl D.frame t = ctx.foldl D'.frame t
  | [], _, _ => rfl
  | .arg s :: ctx, t, h => by
    have : D s = D' s := a s (h _ (List.mem_cons_self ..))
    simp only [List.foldl_cons, Den.frame, this]
    exact frames_alike a fun f m => h f (List.mem_cons_of_mem _ m)
  | .proj .. :: ctx, _, h => frames_alike a (ctx := ctx) fun f m => h f (List.mem_cons_of_mem _ m)

theorem all_alike {n : Nat} {D D' : Den} (a : Alike n D D') {named : List Nat} (hn : named.length ≤ n) {at_ : Look_} {ctx : List Frame} (h : There n at_ ctx) :
    D.all named at_ ctx = D'.all named at_ ctx := by
  simp only [Den.all, look_alike a hn h.1, frames_alike a h.2]

theorem map_alike {n : Nat} {D D' : Den} (a : Alike n D D') {its : List Nat} (h : ∀ i ∈ its, i < n) : (its.map fun i => (D i).1) = its.map fun i => (D' i).1 :=
  List.map_congr_left fun i m => by rw [a i (h i m)]

theorem knows_alike {n : Nat} {D D' : Den} (a : Alike n D D') {named : List Nat} (hn : named.length ≤ n) {σ : List CTm} {s : Nat} (hs : s < n) {v : Val}
    (hv : ∀ i, v.slots named i → i < n) (k : Knows T D named σ s v) : Knows T D' named σ s v := by
  cases v with
  | var x => simpa only [Knows, ← a s hs] using k
  | term e env => simpa only [Knows, ← a s hs, ← env_alike a hn fun i h => hv i (.inl h)] using k
  | made e env c its => simpa only [Knows, ← a s hs, ← map_alike a fun i h => hv i (.inl h), ← env_alike a hn fun i h => hv i (.inr (.inl h))] using k

theorem stands_alike {n : Nat} {D D' : Den} (a : Alike n D D') {named : List Nat} (hn : named.length ≤ n) {σ : List CTm} {s : Nat} (hs : s < n) {v : Val}
    (hv : ∀ i, v.slots named i → i < n) (k : Stands D named σ s v) : Stands D' named σ s v := by
  cases v with
  | var x => simpa only [Stands, ← a s hs] using k
  | term e env => simpa only [Stands, ← a s hs, ← env_alike a hn fun i h => hv i (.inl h)] using k
  | made e env c its => simpa only [Stands, ← a s hs, ← env_alike a hn fun i h => hv i (.inr (.inl h))] using k

theorem isSo_alike {n : Nat} {D D' : Den} (a : Alike n D D') {σ : List CTm} {f : Fact} (hf : ∀ i, f.slots i → i < n) (h : IsSo T D σ f) : IsSo T D' σ f := by
  cases f with
  | con x c its => simpa only [IsSo, ← map_alike a fun i h => hf i h] using h
  | field => exact h

/-- A new slot, for the closed term `t`. -/
def Den.new (D : Den) (n : Nat) (t : CTm) : Den := fun s => if s = n then t else D s

theorem alike_new (D : Den) (n : Nat) (t : CTm) : Alike n D (D.new n t) := fun s h => by simp [Den.new, Nat.ne_of_lt h]

theorem get_push {S : Slots} {v w : Val} {s : Nat} (h : (S.push v).vals[s]? = some w) : (s < S.length ∧ S.vals[s]? = some w) ∨ (s = S.length ∧ w = v) := by
  simp only [Slots.push, List.getElem?_append] at h
  split at h
  · exact .inl ⟨by assumption, h⟩
  · rename_i hs
    cases hk : s - S.vals.length with
    | zero => rw [hk] at h; cases h; exact .inr ⟨by simp only [Slots.length]; omega, rfl⟩
    | succ k => rw [hk] at h; simp at h

theorem get_push' {S : Slots} (e : S.terms.length = S.length) {v w : Val} {s : Nat} (h : (S.push v).terms[s]? = some w) : (s < S.length ∧ S.terms[s]? = some w) ∨ (s = S.length ∧ w = v) := by
  simp only [Slots.push, List.getElem?_append] at h
  split at h
  · exact .inl ⟨by omega, h⟩
  · rename_i hs
    cases hk : s - S.terms.length with
    | zero => rw [hk] at h; cases h; exact .inr ⟨by omega, rfl⟩
    | succ k => rw [hk] at h; simp at h

theorem length_push (S : Slots) (v : Val) : (S.push v).length = S.length + 1 := by simp [Slots.push, Slots.length]
theorem length_set (S : Slots) (s : Nat) (v : Val) : (S.set s v).length = S.length := by simp [Slots.set, Slots.length]

theorem Ok.push {D : Den} {named : List Nat} {σ : List CTm} {S : Slots} (ok : Ok T D named σ S) {v : Val} {t : CTm} (hg : T.ok t.1) (hv : ∀ i, v.slots named i → i < S.length)
    (k : Knows T (D.new S.length t) named σ S.length v) (st : Stands (D.new S.length t) named σ S.length v) : Ok T (D.new S.length t) named σ (S.push v) := by
  have l := length_push S v
  refine ⟨by have := ok.first; omega, fun s w e i h => ?_, fun s w e => ?_, fun f m i h => ?_, fun f m => ?_, by have := ok.size; simp only [Slots.push, Slots.length, List.length_append] at this ⊢; omega,
    fun s w e i h => ?_, fun s w e => ?_, fun s hs => by
      rw [l] at hs
      by_cases h : s = S.length
      · subst h; simpa [Den.new] using hg
      · simpa [Den.new, h] using ok.good s (by omega)⟩
  · rcases get_push e with ⟨_, e⟩ | ⟨_, rfl⟩
    · have := ok.there s w e i h; omega
    · have := hv i h; omega
  · rcases get_push e with ⟨hs, e⟩ | ⟨rfl, rfl⟩
    · exact knows_alike (alike_new D _ t) ok.first hs (ok.there s w e) (ok.knows s w e)
    · exact k
  · have := ok.facts_in f m i h; omega
  · exact isSo_alike (alike_new D _ t) (ok.facts_in f m) (ok.facts f m)
  · rcases get_push' ok.size e with ⟨_, e⟩ | ⟨_, rfl⟩
    · have := ok.there' s w e i h; omega
    · have := hv i h; omega
  · rcases get_push' ok.size e with ⟨hs, e⟩ | ⟨rfl, rfl⟩
    · exact stands_alike (alike_new D _ t) ok.first hs (ok.there' s w e) (ok.stands s w e)
    · exact st

theorem get_set {S : Slots} {v w : Val} {s s' : Nat} (h : (S.set s v).vals[s']? = some w) : (s' = s ∧ w = v) ∨ S.vals[s']? = some w := by
  simp only [Slots.set, List.getElem?_set] at h
  split at h
  · rename_i hs
    split at h
    · cases h; exact .inl ⟨hs.symm, rfl⟩
    · cases h
  · exact .inr h

/-- Something else is known of a slot, which is so, too. -/
theorem Ok.learn {D : Den} {named : List Nat} {σ : List CTm} {S : Slots} (ok : Ok T D named σ S) {s : Nat} {v : Val} (hv : ∀ i, v.slots named i → i < S.length)
    (k : Knows T D named σ s v) : Ok T D named σ (S.set s v) := by
  have l := length_set S s v
  refine ⟨by rw [l]; exact ok.first, fun s' w e i h => ?_, fun s' w e => ?_, fun f m i h => by rw [l]; exact ok.facts_in f m i h, ok.facts, by rw [l]; exact ok.size,
    fun s' w e i h => by rw [l]; exact ok.there' s' w e i h, ok.stands, fun s hs => ok.good s (by rw [l] at hs; exact hs)⟩
  · rw [l]
    rcases get_set e with ⟨_, rfl⟩ | e
    · exact hv i h
    · exact ok.there s' w e i h
  · rcases get_set e with ⟨rfl, rfl⟩ | e
    · exact k
    · exact ok.knows s' w e

/-- Something is known of a variable. -/
theorem Ok.fact {D : Den} {named : List Nat} {σ : List CTm} {S : Slots} (ok : Ok T D named σ S) {f : Fact} (hf : ∀ i, f.slots i → i < S.length) (h : IsSo T D σ f) :
    Ok T D named σ (S.add f) :=
  ⟨ok.first, ok.there, ok.knows, fun g m i h' => by rcases List.mem_cons.1 m with rfl | m; exact hf i h'; exact ok.facts_in g m i h',
    fun g m => by rcases List.mem_cons.1 m with rfl | m; exact h; exact ok.facts g m, ok.size, ok.there', ok.stands, ok.good⟩

/-- The slot of a term under an environment (`slot_of`): that of a variable, or a new one. -/
inductive SlotOf (named : List Nat) (S : Slots) (e : Tm) (env : List Nat) : Nat → Slots → Prop where
  | known {i s} (v : e = .bvar i) (h : slotOf named env i = some s) : SlotOf named S e env s S
  | new : SlotOf named S e env S.length (S.push (.term e env))

theorem SlotOf.right {named : List Nat} {S S' : Slots} {e : Tm} {env : List Nat} {s : Nat} (h : SlotOf named S e env s S') {D : Den} {σ : List CTm} (ok : Ok T D named σ S)
    (he : ∀ s ∈ env, s < S.length) (hk : T.ok (e.inst (D.env named env) 0)) :
    ∃ D', Alike S.length D D' ∧ Ok T D' named σ S' ∧ S.length ≤ S'.length ∧ s < S'.length ∧ (D' s).1 = e.inst (D.env named env) 0 := by
  cases h with
  | known v h => subst v; exact ⟨D, fun _ _ => rfl, ok, Nat.le_refl _, slotOf_lt h ok.first he, by simp [Tm.inst, Den.env, h]⟩
  | new =>
    let t : CTm := ⟨e.inst (D.env named env) 0, Tm.below_inst (D.env_closed named env)⟩
    have a := alike_new D S.length t
    have k : (D.new S.length t S.length).1 = e.inst ((D.new S.length t).env named env) 0 := by
      rw [← env_alike a ok.first he]
      simp [Den.new, t]
    refine ⟨_, a, ok.push (t := t) hk ?_ k k, by rw [length_push]; exact Nat.le_succ _, by rw [length_push]; exact Nat.lt_succ_self _, by simp [Den.new, t]⟩
    · rintro i (h | h)
      · exact he i h
      · exact Nat.lt_of_lt_of_le h ok.first

end Rules
