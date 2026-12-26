import Std.Data.HashMap
import Std.Data.HashSet
import Lcnf.Rules

/-!
# `extractClosed`: a value that needs nothing from outside becomes a constant of the program

`let x := v; k` becomes `let x := c; k`, where `c` is a new function without parameters whose code has the `let`s that `v` needs, and `v`. Then some of
what nobody uses any more goes. Lean's own pass is `partial`, so nothing can be proved about it. This is the pass written again, `extractClosed`, and
the theorem is that the program after it means what it meant before (`extractClosed_right`).

**Which `let`s are taken out, what the constants are called, and what goes, is any choice at all here** (`take`, `name`, `goes`): the theorem holds for
each. So most of what the pass in Rust goes by when it chooses needs no proof. Two of Lean's conditions do matter, for what the theorem says nothing of,
how often and when something is computed: `@[never_extract]`, and that nothing is taken out that calls a function of the same group. What the pass makes of its
choice is held against this one: the test reads the choice off its result, and the two codes have to be the same.

A value that needs something else than `let`s isn't taken out, whatever the choice says (`closed`). Nor does anything go that's still used (`leave`).
Code in which a variable gets its value twice, or has none where it's used, stays as it is (`fresh`).
-/

namespace Lcnf

/-! ### The pass -/

def argReads : List Arg → List Var
  | [] => []
  | .var x :: as => x :: argReads as
  | .erased :: as => argReads as

/-- The variables of a value, from the first one on. -/
def Val.reads : Val → List Var
  | .lit _ | .erased => []
  | .proj _ x => [x]
  | .const _ as => argReads as
  | .app x as => x :: argReads as

/-- The `let`s in scope. -/
abbrev Lets := Std.HashMap Var Val

/-- The `let`s that these variables need, each one behind those that it needs itself: what Lean's `extractLetValue` collects, from the last to the first.
(One that two others need comes twice, as there.) `none`: something isn't a `let`'s. -/
def needed (Γ : Lets) : Nat → List Var → Option (List (Var × Val))
  | _, [] => some []
  | 0, _ :: _ => Option.none
  | n + 1, x :: xs => match Γ[x]? with
    | Option.none => Option.none
    | some v => match needed Γ n v.reads, needed Γ (n + 1) xs with
      | some before, some others => some (others ++ (before ++ [(x, v)]))
      | _, _ => Option.none
termination_by n xs => (n, xs.length)

def Arg.to (ρ : Var → Option Var) : Arg → Option Arg
  | .var x => (ρ x).map .var
  | .erased => some .erased

/-- The value, its variables called by other names. -/
def Val.to (ρ : Var → Option Var) : Val → Option Val
  | .lit l => some (.lit l)
  | .erased => some .erased
  | .proj i x => (ρ x).map (.proj i)
  | .const f as => (as.mapM (Arg.to ρ)).map (.const f)
  | .app x as => match ρ x, as.mapM (Arg.to ρ) with
    | some y, some bs => some (.app y bs)
    | _, _ => Option.none

/-- These `let`s, and the last one's value. Their variables are numbered from `n` on, so the same `let`s have the same code, whatever the names. -/
def numbered : (Var → Option Var) → Var → List (Var × Val) → Option Code
  | _, _, [] => Option.none
  | ρ, n, [(_, v)] => (v.to ρ).map fun v => .let_ n v (.ret n)
  | ρ, n, (x, v) :: d :: ds => match v.to ρ, numbered (fun y => if y = x then some n else ρ y) (n + 1) (d :: ds) with
    | some v, some k => some (.let_ n v k)
    | _, _ => Option.none

/-- The code of the constant for `v`, the value of `x`; `none` if `v` needs something that isn't a `let`'s. -/
def closed (Γ : Lets) (x : Var) (v : Val) : Option Code := match needed Γ (Γ.size + 1) v.reads with
  | some ds => numbered (fun _ => Option.none) 0 (ds ++ [(x, v)])
  | Option.none => Option.none

section pass
variable (take : Var → Bool) (name : Var → Glob)

/-- The code with constants for the values that are taken out, and these constants with their code, in their order. -/
def Code.extract : Code → Lets → Code × List (Glob × Code)
  | .let_ x v k, Γ => match if take x then closed Γ x v else Option.none with
    | some b =>
      let v' := .const (name x) []
      let r := k.extract (Γ.insert x v')
      (.let_ x v' r.1, (name x, b) :: r.2)
    | Option.none =>
      let r := k.extract (Γ.insert x v)
      (.let_ x v r.1, r.2)
  | .func jp x ps b k, Γ =>
    let r := b.extract Γ
    let s := k.extract Γ
    (.func jp x ps r.1 s.1, r.2 ++ s.2)
  | .cases t x a, Γ => let r := a.extract Γ; (.cases t x r.1, r.2)
  | .alt c ys b r, Γ =>
    let s := b.extract Γ
    let t := r.extract Γ
    (.alt c ys s.1 t.1, s.2 ++ t.2)
  | .rest b, Γ => let r := b.extract Γ; (.rest r.1, r.2)
  | c, _ => (c, [])

end pass

def insertAll (s : Std.HashSet Var) (xs : List Var) : Std.HashSet Var := xs.foldl (·.insert ·) s

/-- The code without those `let`s and functions that nobody uses and that are to go, and `m` with what it uses (Lean's `elimDeadVars`, where all are). -/
def Code.leave (goes : Var → Bool) : Code → Std.HashSet Var → Code × Std.HashSet Var
  | .let_ x v k, m =>
    let r := k.leave goes m
    if goes x && !r.2.contains x then r else (.let_ x v r.1, insertAll r.2 v.reads)
  | .func jp x ps b k, m =>
    let r := k.leave goes m
    if goes x && !r.2.contains x then r else let s := b.leave goes r.2; (.func jp x ps s.1 r.1, s.2)
  | .cases t x a, m => let r := a.leave goes m; (.cases t x r.1, r.2.insert x)
  | .alt c ys b r, m => let s := b.leave goes m; let t := r.leave goes s.2; (.alt c ys s.1 t.1, t.2)
  | .rest b, m => let r := b.leave goes m; (.rest r.1, r.2)
  | .ret x, m => (.ret x, m.insert x)
  | .jmp j as, m => (.jmp j as, insertAll (m.insert j) (argReads as))
  | c, m => (c, m)

/-- Whether each variable gets a name that has no meaning yet where it stands, and each value names only what has one. -/
def Code.fresh : Code → Std.HashSet Var → Bool
  | .let_ x v k, s => !s.contains x && v.reads.all s.contains && k.fresh (s.insert x)
  | .func _ x ps b k, s => ps.all (!s.contains ·) && b.fresh (insertAll s ps) && !s.contains x && k.fresh (s.insert x)
  | .cases _ _ a, s => a.fresh s
  | .alt _ ys b r, s => ys.all (!s.contains ·) && b.fresh (insertAll s ys) && r.fresh s
  | .rest b, s => b.fresh s
  | _, _ => true

/-- **The pass,** on the code `c` of a function with the parameters `ps`: its code then, and the new constants with theirs. -/
def extractClosed (take : Var → Bool) (name : Var → Glob) (goes : Var → Bool) (ps : List Var) (c : Code) : Code × List (Glob × Code) :=
  if c.fresh (insertAll {} ps) then
    let r := c.extract take name {}
    ((r.1.leave goes {}).1, r.2)
  else (c, [])

/-! ### What a variable stands for -/

theorem argReads_mem {x : Var} : ∀ {as : List Arg}, .var x ∈ as → x ∈ argReads as
  | .var y :: as, h => by
    rcases List.mem_cons.mp h with e | h
    · cases e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (argReads_mem h)
  | .erased :: as, h => by
    rcases List.mem_cons.mp h with e | h
    · cases e
    · exact argReads_mem (as := as) h

theorem Val.reads_uses {v : Val} {x : Var} (h : v.uses x) : x ∈ v.reads := by
  cases v with
  | lit | erased => exact h.elim
  | proj i y => cases (h : x = y); exact List.mem_cons_self ..
  | const f as => exact argReads_mem h
  | app y as =>
    rcases h with h | h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (argReads_mem h)

theorem args_congr {σ τ : Var → T} : ∀ {as : List Arg}, (∀ x, .var x ∈ as → σ x = τ x) → args σ as = args τ as
  | [], _ => rfl
  | a :: as, h => by
    funext i
    cases i with
    | zero => cases a with
      | var x => exact h x (List.mem_cons_self ..)
      | erased => rfl
    | succ i => exact congrFun (args_congr (as := as) fun x hx => h x (List.mem_cons_of_mem _ hx)) i

/-- A value goes by what its variables stand for alone. -/
theorem val_congr {σ τ : Var → T} {v : Val} (h : ∀ x, x ∈ v.reads → σ x = τ x) : val σ v = val τ v := by
  have h : ∀ x, v.uses x → σ x = τ x := fun x hx => h x (Val.reads_uses hx)
  cases v with
  | lit | erased => rfl
  | proj i x => exact congrArg (T.proj i) (h x rfl)
  | const f as => exact congrArg (T.const f as.length) (args_congr h)
  | app x as =>
    show T.app (σ x) as.length (args σ as) = T.app (τ x) as.length (args τ as)
    rw [h x (.inl rfl), args_congr fun y hy => h y (.inr hy)]

theorem set_same {σ : Var → T} {x t} : set σ x t x = t := ite_eq_left rfl
theorem set_not {σ : Var → T} {x y t} (h : y ≠ x) : set σ x t y = σ y := ite_eq_right h

theorem mem_insertAll {x : Var} : ∀ {xs : List Var} {s : Std.HashSet Var}, x ∈ insertAll s xs ↔ x ∈ xs ∨ x ∈ s
  | [], s => by simp [insertAll]
  | y :: xs, s => by
    show x ∈ insertAll (s.insert y) xs ↔ _
    rw [mem_insertAll, Std.HashSet.mem_insert, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl (by simpa using (beq_iff_eq.mp h).symm))
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl (by simp [h]))
      · exact .inl h
      · exact .inr (.inr h)

section meaning
variable {N : Prog} {Γ : Lets} {σ : Var → T}

/-- Each of these variables stands for what its value gives. -/
def Holds (N : Prog) (Γ : Lets) (σ : Var → T) : Prop := ∀ x v, Γ[x]? = some v → Gives N (val σ v) (σ x)

/-- These `let`s before the code `k`. -/
def lets : List (Var × Val) → Code → Code
  | [], k => k
  | (x, v) :: ds, k => .let_ x v (lets ds k)

theorem lets_append (ds es : List (Var × Val)) (k : Code) : lets (ds ++ es) k = lets ds (lets es k) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (Code.let_ d.1 d.2) ih

/-- The `let`s that some variables need give them what they stand for, wherever they're worked out. -/
theorem needed_run (h : Holds N Γ σ) (n : Nat) (xs : List Var) : ∀ ds, needed Γ n xs = some ds → ∀ τ, ∃ τ',
    (∀ k w, Gives N (.run τ (lets ds k)) w ↔ Gives N (.run τ' k) w) ∧ (∀ y, τ' y = σ y ∨ τ' y = τ y) ∧ ∀ x, x ∈ xs → τ' x = σ x := by
  induction n, xs using needed.induct Γ with
  | case1 n => intro ds e τ; unfold needed at e; cases e; exact ⟨τ, fun _ _ => Iff.rfl, fun _ => .inr rfl, fun _ hx => nomatch hx⟩
  | case2 x xs => intro ds e; unfold needed at e; cases e
  | case3 n x xs e' => intro ds e; unfold needed at e; rw [e'] at e; cases e
  | case4 n x xs v hv before others hb ho ih1 ih2 =>
    intro ds e τ
    unfold needed at e
    rw [hv] at e; dsimp only at e; rw [hb, ho] at e
    cases e
    obtain ⟨τ1, r1, s1, a1⟩ := ih2 _ hb τ
    obtain ⟨τ2, r2, s2, a2⟩ := ih1 _ ho τ1
    have hx : Gives N (val τ2 v) (σ x) := val_congr (fun y hy => (a2 y hy).symm) ▸ h x v hv
    refine ⟨set τ2 x (σ x), fun k w => ?_, fun y => ?_, fun y hy => ?_⟩
    · rw [lets_append, r1, lets_append, r2]
      exact gives_let.trans ⟨fun ⟨u, hu, hw⟩ => hx.one hu ▸ hw, fun hw => ⟨_, hx, hw⟩⟩
    · by_cases e : y = x
      · subst e; exact .inl set_same
      · rw [set_not e]
        rcases s2 y with h | h
        · exact .inl h
        · exact h ▸ s1 y
    · by_cases e : y = x
      · subst e; exact set_same
      · rw [set_not e]
        rcases s2 y with h | h
        · exact h
        · exact h.trans (a1 y ((List.mem_cons.mp hy).resolve_left e))
  | case5 n x xs v hv no ih1 ih2 =>
    intro ds e
    unfold needed at e
    rw [hv] at e; dsimp only at e
    split at e
    · next b o hb ho => exact absurd ho (no b o hb)
    · cases e

theorem args_to {ρ : Var → Option Var} {τ τ' : Var → T} (h : ∀ y m, ρ y = some m → τ' m = τ y) : ∀ {as bs : List Arg}, as.mapM (Arg.to ρ) = some bs →
    bs.length = as.length ∧ args τ' bs = args τ as
  | [], bs, e => by cases e; exact ⟨rfl, rfl⟩
  | a :: as, bs, e => by
    rw [List.mapM_cons] at e
    cases ha : a.to ρ with
    | none => rw [ha] at e; cases e
    | some b =>
      cases hs : as.mapM (Arg.to ρ) with
      | none => rw [ha, hs] at e; cases e
      | some cs =>
        rw [ha, hs] at e; cases e
        have ⟨l, k⟩ := args_to h hs
        refine ⟨congrArg (· + 1) l, funext fun i => ?_⟩
        cases i with
        | zero =>
          show arg τ' b = arg τ a
          cases a with
          | erased => cases ha; rfl
          | var x =>
            cases hx : ρ x with
            | none => rw [Arg.to, hx] at ha; cases ha
            | some m => rw [Arg.to, hx] at ha; cases ha; exact h x m hx
        | succ i => exact congrFun k i

/-- By another name a variable stands for the same. -/
theorem val_to {ρ : Var → Option Var} {τ τ' : Var → T} (h : ∀ y m, ρ y = some m → τ' m = τ y) {v v' : Val} (e : v.to ρ = some v') : val τ' v' = val τ v := by
  cases v with
  | lit | erased => cases e; rfl
  | proj i x =>
    cases hx : ρ x with
    | none => rw [Val.to, hx] at e; cases e
    | some m => rw [Val.to, hx] at e; cases e; exact congrArg (T.proj i) (h x m hx)
  | const f as =>
    cases hs : as.mapM (Arg.to ρ) with
    | none => rw [Val.to, hs] at e; cases e
    | some bs =>
      rw [Val.to, hs] at e; cases e
      have ⟨l, k⟩ := args_to h hs
      show T.const f bs.length (args τ' bs) = T.const f as.length (args τ as)
      rw [l, k]
  | app x as =>
    cases hx : ρ x with
    | none => rw [Val.to, hx] at e; cases e
    | some y =>
      cases hs : as.mapM (Arg.to ρ) with
      | none => rw [Val.to, hx, hs] at e; cases e
      | some bs =>
        rw [Val.to, hx, hs] at e; cases e
        have ⟨l, k⟩ := args_to h hs
        show T.app (τ' y) bs.length (args τ' bs) = T.app (τ x) as.length (args τ as)
        rw [l, k, h x y hx]

theorem numbered_gives {w : T} : ∀ (ds : List (Var × Val)) {ρ : Var → Option Var} {n : Var} {τ τ' : Var → T} {b : Code} {x : Var},
    (∀ y m, ρ y = some m → m < n ∧ τ' m = τ y) → numbered ρ n ds = some b → ds.getLast?.map (·.1) = some x → Gives N (.run τ (lets ds (.ret x))) w →
    Gives N (.run τ' b) w
  | [], _, _, _, _, _, _, _, e, _, _ => by cases e
  | [(y, v)], ρ, n, τ, τ', b, x, h, e, l, g => by
    cases l
    unfold numbered at e
    cases hv : v.to ρ with
    | none => rw [hv] at e; cases e
    | some v' =>
      rw [hv] at e; cases e
      obtain ⟨u, hu, hw⟩ := gives_let.mp g
      refine gives_let.mpr ⟨u, (val_to (fun y m e => (h y m e).2) hv) ▸ hu, ?_⟩
      have := gives_run.mp hw
      refine gives_run.mpr ?_
      show Gives N (set τ' n u n) w
      have : Gives N (set τ y u y) w := this
      rw [set_same] at this ⊢; exact this
  | (y, v) :: d :: ds, ρ, n, τ, τ', b, x, h, e, l, g => by
    unfold numbered at e
    split at e
    · next v' k hv hk =>
      cases e
      obtain ⟨u, hu, hw⟩ := gives_let.mp g
      refine gives_let.mpr ⟨u, (val_to (fun y m e => (h y m e).2) hv) ▸ hu, ?_⟩
      refine numbered_gives (d :: ds) (τ := set τ y u) (fun z m e => ?_) hk (by simpa using l) hw
      split at e
      · next c => cases e; cases c; exact ⟨Nat.lt_succ_self _, by rw [set_same, set_same]⟩
      · next c =>
        have ⟨a, b⟩ := h z m e
        exact ⟨Nat.lt_succ_of_lt a, by rw [set_not (Nat.ne_of_lt a), set_not c]; exact b⟩
    · cases e

/-- The constant's code gives what the value gives. -/
theorem closed_gives (h : Holds N Γ σ) {x v b} (e : closed Γ x v = some b) {u} (hu : Gives N (val σ v) u) : Gives N (.run nowhere b) u := by
  unfold closed at e
  cases hn : needed Γ (Γ.size + 1) v.reads with
  | none => rw [hn] at e; cases e
  | some ds =>
    rw [hn] at e
    obtain ⟨τ, r, _, a⟩ := needed_run h _ _ ds hn nowhere
    refine numbered_gives (ds ++ [(x, v)]) (x := x) (τ := nowhere) (fun y m (e : Option.none = some m) => by cases e) e (by simp) ?_
    rw [lets_append]
    refine (r _ _).mpr (gives_let.mpr ⟨u, val_congr (fun y hy => (a y hy).symm) ▸ hu, gives_run.mpr ?_⟩)
    show Gives N (set τ x u x) u
    rw [set_same]; exact hu.self

/-! ### The code with constants for some values -/

/-- What `Γ` says of variables still holds where one gets a value that had none. -/
theorem Holds.insert {S : Std.HashSet Var} (h : Holds N Γ σ) (reads : ∀ y v, Γ[y]? = some v → y ∈ S ∧ ∀ z, z ∈ v.reads → z ∈ S) {x v u}
    (hx : x ∉ S) (hv : ∀ z, z ∈ v.reads → z ∈ S) (hu : Gives N (val σ v) u) : Holds N (Γ.insert x v) (set σ x u) := by
  have other : ∀ {v' : Val}, (∀ z, z ∈ v'.reads → z ∈ S) → val (set σ x u) v' = val σ v' := fun hr =>
    val_congr fun z hz => set_not fun e => hx (e ▸ hr z hz)
  intro y v' e
  rw [Std.HashMap.getElem?_insert] at e
  split at e
  · next c =>
    cases e; cases beq_iff_eq.mp c
    rw [other hv, set_same]; exact hu
  · next c =>
    have ne : y ≠ x := fun e => c (beq_iff_eq.mpr e.symm)
    rw [other (reads y v' e).2, set_not ne]; exact h y v' e

/-- The variables that `Γ` speaks of are in scope. -/
def InScope (Γ : Lets) (S : Std.HashSet Var) : Prop := ∀ y v, Γ[y]? = some v → y ∈ S ∧ ∀ z, z ∈ v.reads → z ∈ S

theorem InScope.insert {S : Std.HashSet Var} (h : InScope Γ S) {x v} (hv : ∀ z, z ∈ v.reads → z ∈ S) : InScope (Γ.insert x v) (S.insert x) := by
  intro y v' e
  rw [Std.HashMap.getElem?_insert] at e
  split at e
  · next c =>
    cases e
    exact ⟨Std.HashSet.mem_insert.mpr (.inl c), fun z hz => Std.HashSet.mem_insert.mpr (.inr (hv z hz))⟩
  · have ⟨a, b⟩ := h y v' e
    exact ⟨Std.HashSet.mem_insert.mpr (.inr a), fun z hz => Std.HashSet.mem_insert.mpr (.inr (b z hz))⟩

theorem InScope.more {S : Std.HashSet Var} (h : InScope Γ S) (xs : List Var) : InScope Γ (insertAll S xs) := fun y v e =>
  have ⟨a, b⟩ := h y v e
  ⟨mem_insertAll.mpr (.inr a), fun z hz => mem_insertAll.mpr (.inr (b z hz))⟩

/-- And it still holds where other variables get values. -/
theorem Holds.other {S : Std.HashSet Var} (h : Holds N Γ σ) (sc : InScope Γ S) {τ : Var → T} (e : ∀ y, y ∈ S → τ y = σ y) : Holds N Γ τ := fun y v hv => by
  have ⟨a, b⟩ := sc y v hv
  rw [e y a, val_congr fun z hz => e z (b z hz)]; exact h y v hv

/-- The new constants are functions of the program without parameters, with this code. -/
def There (N : Prog) (l : List (Glob × Code)) : Prop := ∀ f b, (f, b) ∈ l → N.ctor f = Option.none ∧ N.arity f = 0 ∧ N.body f = some ([], b)

theorem There.left {l m} (h : There N (l ++ m)) : There N l := fun f b e => h f b (List.mem_append_left _ e)
theorem There.right {l m} (h : There N (l ++ m)) : There N m := fun f b e => h f b (List.mem_append_right _ e)

/-- A constant gives what its code gives. -/
theorem There.gives {f b} (h : N.ctor f = Option.none ∧ N.arity f = 0 ∧ N.body f = some ([], b)) {as w} :
    Gives N (.const f 0 as) w ↔ Gives N (.run nowhere b) w :=
  (gives_const h.1 h.2.2 h.2.1.symm).trans ⟨And.right, fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩⟩

variable (take : Var → Bool) (name : Var → Glob)

/-- What an alternative does with the fields of `s`: `pick`, by the same rules. -/
theorem pick_ext (fair : Fair N) {σ : Var → T} {s : T} {c : Glob} : ∀ {alts : Code} {Γ : Lets} {S : Std.HashSet Var}, alts.fresh S = true → InScope Γ S → Holds N Γ σ →
    There N (alts.extract take name Γ).2 →
    (∀ (b : Code) (Γ : Lets) (S : Std.HashSet Var) (τ : Var → T), sizeOf b < sizeOf alts → b.fresh S = true → InScope Γ S → Holds N Γ τ →
      There N (b.extract take name Γ).2 → Le N (.run τ b) (.run τ (b.extract take name Γ).1)) →
    Le N (pick σ s c alts) (pick σ s c (alts.extract take name Γ).1)
  | .alt d ys b r, Γ, S, f, sc, h, th, ih => by
    unfold Code.fresh at f
    simp only [Bool.and_eq_true] at f
    unfold Code.extract at th ⊢
    dsimp only at th ⊢
    unfold pick
    split
    · refine ih b Γ _ _ (by simp +arith) f.1.2 (sc.more ys) (h.other sc fun y hy => ?_) th.left
      refine bind_out fun hm => ?_
      have := List.all_eq_true.mp f.1.1 y hm
      simp [Std.HashSet.contains_iff_mem.mpr hy] at this
    · exact pick_ext fair f.2 sc h th.right fun b Γ S τ hb => ih b Γ S τ (by simp +arith; omega)
  | .rest b, Γ, S, f, sc, h, th, ih => by
    unfold Code.fresh at f
    unfold Code.extract at th ⊢
    dsimp only at th ⊢
    unfold pick
    exact ih b Γ S σ (by simp +arith) f sc h th
  | .let_ .., Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .func .., Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .jmp .., Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .cases .., Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .ret .., Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .unreach, Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none
  | .none, Γ, S, f, sc, h, th, ih => by unfold pick; exact .none fun _ => not_none

/-- **What the code gives, it gives with constants in it,** if these are functions of the program with the code that comes with them. -/
theorem extract_le (fair : Fair N) (c : Code) {Γ : Lets} {S : Std.HashSet Var} {σ : Var → T} (f : c.fresh S = true) (sc : InScope Γ S) (h : Holds N Γ σ)
    (th : There N (c.extract take name Γ).2) : Le N (.run σ c) (.run σ (c.extract take name Γ).1) := by
  match c with
  | .let_ x v k =>
    unfold Code.fresh at f
    simp only [Bool.and_eq_true] at f
    have hx : x ∉ S := fun m => by simp [Std.HashSet.contains_iff_mem.mpr m] at f
    have hv : ∀ z, z ∈ v.reads → z ∈ S := fun z hz => Std.HashSet.contains_iff_mem.mp (List.all_eq_true.mp f.1.2 z hz)
    unfold Code.extract at th ⊢
    split at th
    · next b hb =>
      dsimp only at th ⊢
      split at hb
      · have tb := th _ _ (List.mem_cons_self ..)
        have hv' : ∀ z, z ∈ (Val.const (name x) []).reads → z ∈ S := fun z hz => nomatch hz
        refine .fold fun w hw => ?_
        obtain ⟨u, hu, hw⟩ := gives_let.mp hw
        have hu' : Gives N (val σ (.const (name x) [])) u := (There.gives tb).mpr (closed_gives h hb hu)
        obtain ⟨w', hw', al⟩ := (extract_le fair k f.2 (sc.insert hv') (h.insert sc hx hv' hu') fun f b e => th f b (List.mem_cons_of_mem _ e)).unfold hw
        exact ⟨w', gives_let.mpr ⟨u, hu', hw'⟩, al⟩
      · cases hb
    · next hb =>
      dsimp only at th ⊢
      refine .fold fun w hw => ?_
      obtain ⟨u, hu, hw⟩ := gives_let.mp hw
      obtain ⟨w', hw', al⟩ := (extract_le fair k f.2 (sc.insert hv) (h.insert sc hx hv hu) th).unfold hw
      exact ⟨w', gives_let.mpr ⟨u, hu, hw'⟩, al⟩
  | .func jp x ps b k =>
    unfold Code.fresh at f
    simp only [Bool.and_eq_true] at f
    have hx : x ∉ S := fun m => by simp [Std.HashSet.contains_iff_mem.mpr m] at f
    unfold Code.extract at th ⊢
    dsimp only at th ⊢
    refine (func_eqv.1.trans ?_).trans func_eqv.2
    -- the function first, then the rest of the code with it
    have inner : Le N (.clo σ ps b) (.clo σ ps (b.extract take name Γ).1) := by
      have body : ∀ as, Le N (.run (bind σ ps as) b) (.run (bind σ ps as) (b.extract take name Γ).1) := fun as =>
        extract_le fair b f.1.1.2 (sc.more ps) (h.other sc fun y hy => bind_out fun hm => by
          have := List.all_eq_true.mp f.1.1.1 y hm
          simp [Std.HashSet.contains_iff_mem.mpr hy] at this) th.left
      cases ps with
      | nil => exact jp_le (body fun _ => .none)
      | cons p ps =>
        have w : ∀ {b : Code}, Wants N (p :: ps).length (.clo σ (p :: ps) b) := .clo (List.cons_ne_nil _ _)
        refine fn_le fair (w.takes (Nat.le_refl _)) w fun as there => ?_
        exact ((beta (List.cons_ne_nil _ _) rfl there).1.trans (body as)).trans (beta (List.cons_ne_nil _ _) rfl there).2
    refine (Le.set fair inner).trans ?_
    refine extract_le fair k f.2 (S := S.insert x) (fun y v e => ?_) (h.other sc fun y hy => set_not fun e => hx (e ▸ hy)) th.right
    have ⟨a, b⟩ := sc y v e
    exact ⟨Std.HashSet.mem_insert.mpr (.inr a), fun z hz => Std.HashSet.mem_insert.mpr (.inr (b z hz))⟩
  | .cases t x a =>
    unfold Code.fresh at f
    unfold Code.extract at th ⊢
    dsimp only at th ⊢
    refine .fold fun w hw => ?_
    obtain ⟨u, hu, hw⟩ := gives_cases.mp hw
    unfold choose at hw
    split at hw
    · next d hd =>
      obtain ⟨w', hw', al⟩ := (pick_ext take name fair (s := σ x) (c := d) f sc h th fun b Γ S τ hb f sc h th => extract_le fair b f sc h th).unfold hw
      exact ⟨w', gives_cases.mpr ⟨u, hu, by unfold choose; rw [hd]; exact hw'⟩, al⟩
    · exact absurd hw not_none
  | .jmp .. => exact .refl _
  | .ret _ => exact .refl _
  | .unreach => exact .refl _
  | .none => exact .refl _
  | .alt .. => exact .none fun _ => no_alt
  | .rest _ => exact .none fun _ => no_rest
termination_by sizeOf c
decreasing_by all_goals simp_wf; try omega

/-! ### What goes -/

section goes
variable (goes : Var → Bool)

theorem leave_keeps {x : Var} (c : Code) : ∀ {m : Std.HashSet Var}, x ∈ m → x ∈ (c.leave goes m).2 := by
  induction c with
  | let_ y v k ih =>
    intro m h
    unfold Code.leave; dsimp only
    split
    · exact ih h
    · exact mem_insertAll.mpr (.inr (ih h))
  | func jp y ps b k ib ik =>
    intro m h
    unfold Code.leave; dsimp only
    split
    · exact ik h
    · exact ib (ik h)
  | jmp j as => intro m h; exact mem_insertAll.mpr (.inr (Std.HashSet.mem_insert.mpr (.inr h)))
  | cases t y a ih => intro m h; exact Std.HashSet.mem_insert.mpr (.inr (ih h))
  | ret y => intro m h; exact Std.HashSet.mem_insert.mpr (.inr h)
  | unreach | none => intro m h; exact h
  | alt c ys b r ib ir => intro m h; exact ir (ib h)
  | rest b ih => intro m h; exact ih h

/-- What's left uses only what's noted. -/
theorem leave_uses {x : Var} (c : Code) : ∀ {m : Std.HashSet Var}, (c.leave goes m).1.uses x → x ∈ (c.leave goes m).2 := by
  induction c with
  | let_ y v k ih =>
    intro m h
    unfold Code.leave at h ⊢; dsimp only at h ⊢
    split at h
    · next e => rw [ite_eq_left e]; exact ih h
    · next e =>
      rw [ite_eq_right e]
      rcases h with h | h
      · exact mem_insertAll.mpr (.inl (Val.reads_uses h))
      · exact mem_insertAll.mpr (.inr (ih h.2))
  | func jp y ps b k ib ik =>
    intro m h
    unfold Code.leave at h ⊢; dsimp only at h ⊢
    split at h
    · next e => rw [ite_eq_left e]; exact ik h
    · next e =>
      rw [ite_eq_right e]
      rcases h with h | h
      · exact ib h.2
      · exact leave_keeps goes b (ik h.2)
  | jmp j as =>
    intro m h
    rcases h with h | h
    · cases h; exact mem_insertAll.mpr (.inr (Std.HashSet.mem_insert_self))
    · exact mem_insertAll.mpr (.inl (argReads_mem h))
  | cases t y a ih =>
    intro m h
    rcases h with h | h
    · cases h; exact Std.HashSet.mem_insert_self
    · exact Std.HashSet.mem_insert.mpr (.inr (ih h))
  | ret y => intro m h; cases (h : x = y); exact Std.HashSet.mem_insert_self
  | unreach | none => intro m h; exact h.elim
  | alt c ys b r ib ir =>
    intro m h
    rcases h with h | h
    · exact leave_keeps goes r (ib h.2)
    · exact ir h
  | rest b ih => intro m h; exact ih h

/-- What the code gives, it gives without a variable that nobody uses. -/
theorem run_without (fair : Fair N) {σ : Var → T} {x t} {c : Code} (h : ¬ c.uses x) : Le N (.run (set σ x t) c) (.run σ c) :=
  .run fair fun y hy => by rw [set_not (y := y) (fun e : y = x => h (e ▸ hy))]; exact .refl _

/-- **What the code gives, it gives without what nobody uses,** and so does an alternative with the fields of `s`. -/
theorem leave_both (fair : Fair N) (c : Code) : (∀ (m : Std.HashSet Var) (σ : Var → T), Le N (.run σ c) (.run σ (c.leave goes m).1)) ∧
    ∀ (m : Std.HashSet Var) (σ : Var → T) (s : T) (d : Glob), Le N (pick σ s d c) (pick σ s d (c.leave goes m).1) := by
  have stuck : ∀ {c : Code} {σ s d t}, (∀ {σ s d}, pick σ s d c = .none) → Le N (pick σ s d c) t := fun h => h ▸ .none fun _ => not_none
  induction c with
  | let_ x v k ih =>
    refine ⟨fun m σ => ?_, fun m σ s d => stuck rfl⟩
    unfold Code.leave; dsimp only
    split
    · next e =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      refine .fold fun w hw => ?_
      obtain ⟨u, _, hw⟩ := gives_let.mp hw
      refine ((ih.1 m _).trans (run_without fair fun hu => ?_)).unfold hw
      simp [Std.HashSet.contains_iff_mem.mpr (leave_uses goes k hu)] at e
    · refine .fold fun w hw => ?_
      obtain ⟨u, hu, hw⟩ := gives_let.mp hw
      obtain ⟨w', hw', al⟩ := (ih.1 m _).unfold hw
      exact ⟨w', gives_let.mpr ⟨u, hu, hw'⟩, al⟩
  | func jp x ps b k ib ik =>
    refine ⟨fun m σ => ?_, fun m σ s d => stuck rfl⟩
    unfold Code.leave; dsimp only
    split
    · next e =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      refine (func_eqv.1.trans (ik.1 m _)).trans (run_without fair fun hu => ?_)
      simp [Std.HashSet.contains_iff_mem.mpr (leave_uses goes k hu)] at e
    · refine ((func_eqv.1.trans ((Le.set fair ?_).trans (ik.1 m _)))).trans func_eqv.2
      cases ps with
      | nil => exact jp_le (ib.1 _ _)
      | cons p ps =>
        have w : ∀ {b : Code}, Wants N (p :: ps).length (.clo σ (p :: ps) b) := .clo (List.cons_ne_nil _ _)
        refine fn_le fair (w.takes (Nat.le_refl _)) w fun as there => ?_
        exact ((beta (List.cons_ne_nil _ _) rfl there).1.trans (ib.1 _ _)).trans (beta (List.cons_ne_nil _ _) rfl there).2
  | cases t x a ih =>
    refine ⟨fun m σ => .fold fun w hw => ?_, fun m σ s d => stuck rfl⟩
    obtain ⟨u, hu, hw⟩ := gives_cases.mp hw
    unfold choose at hw
    split at hw
    · next d hd =>
      obtain ⟨w', hw', al⟩ := (ih.2 m σ (σ x) d).unfold hw
      exact ⟨w', gives_cases.mpr ⟨u, hu, by unfold choose; rw [hd]; exact hw'⟩, al⟩
    · exact absurd hw not_none
  | jmp | ret | unreach | none => exact ⟨fun _ _ => .refl _, fun _ _ _ _ => stuck rfl⟩
  | alt c ys b r ib ir =>
    refine ⟨fun m σ => .none fun _ => no_alt, fun m σ s d => ?_⟩
    unfold Code.leave; dsimp only
    unfold pick; split
    · exact ib.1 _ _
    · exact ir.2 _ _ _ _
  | rest b ih => exact ⟨fun m σ => .none fun _ => no_rest, fun m σ s d => ih.1 m σ⟩

end goes
end meaning

/-! ### The program after the pass -/

/-- What `extractClosed` makes of the code `c`, of a function with the parameters `ps`, gives in the program `N` all that `c` gives, where `N` has the
new constants with the code that comes with them. -/
theorem extractClosed_le {N : Prog} (fair : Fair N) (take : Var → Bool) (name : Var → Glob) (goes : Var → Bool) (ps : List Var) (c : Code)
    (th : There N (extractClosed take name goes ps c).2) (as : Nat → T) :
    Le N (.run (bind nowhere ps as) c) (.run (bind nowhere ps as) (extractClosed take name goes ps c).1) := by
  unfold extractClosed at th ⊢
  split
  · next f =>
    rw [ite_eq_left f] at th
    dsimp only at th ⊢
    refine (extract_le take name fair c (S := insertAll {} ps) f (fun y v e => by simp at e) (fun y v e => by simp at e) th).trans ?_
    exact (leave_both goes fair _).1 {} _
  · exact .refl _

/-- The choices of one function's step: which `let`s are taken out, what the constants are called, and what goes. -/
structure Choices where
  take : Var → Bool
  name : Var → Glob
  goes : Var → Bool

/-- **The pass is right.** `O` is the program before it and `N` the one after it: each function's code is what `extractClosed` makes of it by some
choices, and the new constants are functions of `N`, which had no code in `O`. Then whatever is seen of a term in `O` is seen of it in `N`. -/
theorem extractClosed_right {O N : Prog} (same : Same O N) (fair : Fair N)
    (none : ∀ f, O.body f = Option.none → N.body f = Option.none ∨ ∀ as, O.ext f as = .next .none)
    (each : ∀ f ps b, O.ctor f = Option.none → O.body f = some (ps, b) → ∃ h : Choices,
      N.body f = some (ps, (extractClosed h.take h.name h.goes ps b).1) ∧ There N (extractClosed h.take h.name h.goes ps b).2)
    {t d} : Shows O t d → Shows N t d :=
  refines {
    same, fair, none
    body := fun f ps b hc hb => by
      obtain ⟨h, hn, th⟩ := each f ps b hc hb
      exact ⟨ps, _, hn, fun as _ => extractClosed_le fair _ _ _ _ _ th _⟩ }

#print axioms extractClosed_right

end Lcnf
