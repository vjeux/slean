import Lcnf.Work

/-!
# Copies of a function

`specialize` makes a copy `g` of a function `f` for certain arguments. That `g` does what `f` does can't be seen by putting in the code of the two,
since both come back to themselves. It's shown for all arguments at once (`copy_le`): one goes through the code of `f`, and where that calls `f` again
with the arguments that the copy is for, there's a call of `g` (`swap`).
-/

namespace Lcnf

/-! ### Other terms for the roots -/

mutual
/-- The term with `ρ r` in the place of the root `r`. -/
def S.inst (ρ : Nat → Option S) : S → Option S
  | .root r => ρ r
  | .lit l => some (.lit l)
  | .erased => some .erased
  | .proj d i s => if d.bound = s.bound then (s.inst ρ).map (.proj' i) else Option.none
  | .const d f as => if d.bound = as.bound then (as.inst ρ).map (.const' f) else Option.none
  | .app d s as => if d.bound = max s.bound as.bound then (s.inst ρ).bind fun s => (as.inst ρ).map (.app' s) else Option.none
  | .enter d s => if d.bound = s.bound then (s.inst ρ).map .enter' else Option.none
  | .clo d σ ps b => if d.bound = σ.bound then (σ.inst ρ).map fun σ => .clo' σ ps b else Option.none
  | .run d σ c => if d.bound = σ.bound then (σ.inst ρ).map fun σ => .run' σ c else Option.none
def Ss.inst (ρ : Nat → Option S) : Ss → Option Ss
  | .nil => some .nil
  | .cons d x s r => if d.bound = max s.bound r.bound then (s.inst ρ).bind fun s => (r.inst ρ).map (.cons' x s) else Option.none
end

section inst
variable {ρ : Nat → Option S} {η θ : Nat → T}

mutual
theorem S.inst_close (h : ∀ r u, ρ r = some u → η r = u.close θ) :
    ∀ {s t : S}, s.inst ρ = some t → s.close η = t.close θ
  | .root r, t, e => h r t e
  | .lit _, _, e => by cases e; rfl
  | .erased, _, e => by cases e; rfl
  | .proj d i s, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      rw [S.proj_close b, S.close_proj, S.inst_close h hu]
    · cases e
  | .const d f as, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      have ⟨l, a, _⟩ := Ss.inst_close h hu
      rw [S.const_close b, S.close_const, l, a]
    · cases e
  | .app d s as, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
      have ⟨l, a, _⟩ := Ss.inst_close h hv
      rw [S.app_close b, S.close_app, l, a, S.inst_close h hu]
    · cases e
  | .enter d s, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      rw [S.enter_close b, S.close_enter, S.inst_close h hu]
    · cases e
  | .clo d σ ps c, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      have ⟨_, _, a⟩ := Ss.inst_close h hu
      rw [S.clo_close b, S.close_clo, a]
    · cases e
  | .run d σ c, t, e => by
    unfold S.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
      have ⟨_, _, a⟩ := Ss.inst_close h hu
      rw [S.run_close b, S.close_run, a]
    · cases e
theorem Ss.inst_close (h : ∀ r u, ρ r = some u → η r = u.close θ) :
    ∀ {s t : Ss}, s.inst ρ = some t → s.length = t.length ∧ s.args η = t.args θ ∧ s.env η = t.env θ
  | .nil, _, e => by cases e; exact ⟨rfl, rfl, rfl⟩
  | .cons d x s r, t, e => by
    unfold Ss.inst at e; split at e
    · next b =>
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
      have ⟨l, a, c⟩ := Ss.inst_close h hv
      exact ⟨congrArg (· + 1) l, by rw [Ss.args_of b, Ss.args_cons, S.inst_close h hu, a], by rw [Ss.env_of b, Ss.env_cons, S.inst_close h hu, c]⟩
    · cases e
end
end inst

/-- The `i`th of these. -/
def Ss.at_ : Ss → Nat → Option S
  | .nil, _ => Option.none
  | .cons d _ s r, i => if d.bound = max s.bound r.bound then match i with
      | 0 => some s
      | i + 1 => r.at_ i
    else Option.none

theorem Ss.at_args {θ : Nat → T} : ∀ {as : Ss} {i s}, as.at_ i = some s → as.args θ i = s.close θ
  | .nil, _, _, e => by cases e
  | .cons d _ s r, i, t, e => by
    unfold Ss.at_ at e; split at e
    · next b =>
      rw [Ss.args_of b]
      cases i with
      | zero => cases e; rfl
      | succ i => exact Ss.at_args e
    · cases e

theorem args_at {σ : Var → T} : ∀ {as : List Arg} {i a}, as[i]? = some a → args σ as i = arg σ a
  | [], _, _, e => by cases e
  | b :: as, 0, a, e => by cases e; rfl
  | b :: as, i + 1, a, e => args_at (as := as) e

theorem bind_in {x : Var} : ∀ {xs : List Var} {σ τ : Var → T} {as : Nat → T}, x ∈ xs → bind σ xs as x = bind τ xs as x
  | y :: xs, σ, τ, as, h => by
    unfold bind
    by_cases k : x ∈ xs
    · exact bind_in k
    · rw [bind_out k, bind_out k]
      have e : x = y := (List.mem_cons.mp h).resolve_right k
      unfold set; rw [ite_eq_left e, ite_eq_left e]

/-! ### For which arguments a copy is

Where to look: nothing hangs on it. -/

mutual
/-- The term with roots in the place of `bs`: which one of them it was. -/
def S.abs (bs : List S) (s : S) : S := match bs.findIdx? (· == s) with
  | some j => .root j
  | Option.none => match s with
    | .proj _ i s => .proj' i (s.abs bs)
    | .const _ f as => .const' f (as.abs bs)
    | .app _ s as => .app' (s.abs bs) (as.abs bs)
    | .enter _ s => .enter' (s.abs bs)
    | .clo _ σ ps b => .clo' (σ.abs bs) ps b
    | .run _ σ c => .run' (σ.abs bs) c
    | s => s
def Ss.abs (bs : List S) : Ss → Ss
  | .nil => .nil
  | .cons _ x s r => .cons' x (s.abs bs) (r.abs bs)
end

mutual
/-- The roots that it names, before those of `l`. -/
def S.roots : S → List Nat → List Nat
  | .root r, l => if r ∈ l then l else r :: l
  | .lit _, l | .erased, l => l
  | .proj _ _ s, l | .enter _ s, l => s.roots l
  | .const _ _ as, l => as.roots l
  | .app _ s as, l => s.roots (as.roots l)
  | .clo _ σ _ _, l | .run _ σ _, l => σ.roots l
def Ss.roots : Ss → List Nat → List Nat
  | .nil, l => l
  | .cons _ _ s r, l => s.roots (r.roots l)
end

def Ss.list : Ss → List S
  | .nil => []
  | .cons _ _ s r => s :: r.list

mutual
/-- Whether it's small enough to be gone through: what's left of `n`. -/
def S.small : S → Nat → Nat
  | s, n => if n = 0 then 0 else match s with
    | .proj _ _ s | .enter _ s => s.small (n - 1)
    | .const _ _ as => as.small (n - 1)
    | .app _ s as => as.small (s.small (n - 1))
    | .clo _ σ _ _ | .run _ σ _ => σ.small (n - 1)
    | _ => n - 1
def Ss.small : Ss → Nat → Nat
  | .nil, n => n
  | .cons _ _ s r, n => if n = 0 then 0 else r.small (s.small (n - 1))
end

/-! ### A copy, and what's said of it -/

/-- The function `f` with the arguments `E`, where the roots stand for the arguments of `g`, `m` of them. Those at `keep` (some of the parameters of `f`,
and new variables for some arguments of `g`) are the same each time that the code comes back to `f`; `σ` says what they are, and `fix` which roots
that names. -/
structure Plan where
  f : Glob
  g : Glob
  m : Nat
  E : Ss
  σ : Ss
  keep : List Var
  fix : List Nat
  /-- Arguments of `g` that `E` doesn't name, and of which there's nothing when the program runs (types, for example). -/
  gone : List Nat
  /-- A variable for each of the roots at `fix`. -/
  own : Nat → Var
  /-- Which argument of `f` another root is: where to look. -/
  from_ : Nat → Nat

variable (p : Plan)

def Plan.copied : Copied where
  f := p.f
  n := p.E.length
  g := p.g
  m := p.m
  E θ := p.E.args θ

theorem has_erased' {P : Prog} : Has P .erased := ⟨_, gives_iff.mpr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩⟩

/-- What the variables at `keep` stand for. -/
def Plan.Inv (P : Prog) (τ : Var → T) : Prop := ∃ θ : Nat → T, (∀ j, j < p.m → Has P (θ j)) ∧ ∀ x, x ∈ p.keep → τ x = p.σ.env θ x

theorem Plan.stable {P : Prog} : Stable (p.Inv P) (· ∈ p.keep) := fun τ x u ⟨θ, h, k⟩ hx =>
  ⟨θ, h, fun y hy => by
    have e : y ≠ x := fun e => hx (by rw [← e]; exact hy)
    exact (show set τ x u y = τ y from ite_eq_right e).trans (k y hy)⟩

/-- It holds for each number below `n`. -/
def allBelow {C : Nat → Prop} (f : (i : Nat) → Option (PLift (C i))) : (n : Nat) → Option (PLift (∀ i, i < n → C i))
  | 0 => some ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => match allBelow f n, f n with
    | some ⟨a⟩, some ⟨b⟩ => some ⟨fun i h => by
        by_cases e : i = n
        · rw [e]; exact b
        · exact a i (by omega)⟩
    | _, _ => Option.none

/-- The roots at `fix`, each by itself. -/
def Plan.same (r : Nat) : Option S := if r ∈ p.fix then some (.root r) else Option.none

/-- What's to be shown of a call of `f` that becomes one of `g`. -/
def Plan.Fits (as bs : List Arg) : Prop := ∀ P τ, p.Inv P τ → (∀ i, i < p.E.length → args τ as i = p.E.args (args τ bs) i) ∧
  ∀ j, j < p.m → (∃ i, i < p.E.length ∧ p.E.args (args τ bs) i = args τ bs j) ∨ Has P (args τ bs j)

/-- `bs`, where the call of `f` has the arguments `as`. -/
def Plan.given (as : List Arg) : List Arg := (List.range p.m).map fun j =>
  if j ∈ p.fix then .var (p.own j) else if j ∈ p.gone then .erased else as.getD (p.from_ j) .erased

def Plan.fits (as bs : List Arg) : Option (PLift (p.Fits as bs)) := do
  -- the roots at `fix` are what they were
  let ⟨fixed⟩ ← allBelow (C := fun r => r ∈ p.fix → ∀ (τ : Var → T) (θ : Nat → T), (∀ x, x ∈ p.keep → τ x = p.σ.env θ x) → args τ bs r = θ r)
    (fun r => if hr : r ∈ p.fix then match hb : bs[r]? with
      | some (.var z) => if h : z ∈ p.keep ∧ p.σ.get z = some (.root r) then
          some ⟨fun _ τ θ k => by rw [args_at hb]; exact (k z h.1).trans (Ss.get_env h.2)⟩ else Option.none
      | _ => Option.none
    else some ⟨fun h => absurd h hr⟩) p.m
  if hm : ∀ r, r ∈ p.fix → r < p.m then
    let ⟨each⟩ ← allBelow (C := fun i => ∀ (τ : Var → T) (θ : Nat → T), (∀ x, x ∈ p.keep → τ x = p.σ.env θ x) → args τ as i = p.E.args (args τ bs) i)
      (fun i => match hs : p.E.at_ i, ha : as[i]? with
        | some s, some a =>
          -- another root is given on as it is; what's erased is; and the rest is the parameter itself
          if hj : ∃ j, j < p.m ∧ s = .root j ∧ bs[j]? = some a then some ⟨fun τ θ _ => by
              obtain ⟨j, _, e, hb⟩ := hj
              rw [args_at ha, Ss.at_args hs, e]; exact (args_at hb).symm⟩
          else if he : s = .erased ∧ a = .erased then some ⟨fun τ θ _ => by rw [args_at ha, Ss.at_args hs, he.1, he.2]; rfl⟩
          else match a with
            | .var x => if h : x ∈ p.keep ∧ p.σ.get x = some s ∧ s.inst p.same = some s then some ⟨fun τ θ k => by
                rw [args_at ha, Ss.at_args hs]
                refine (k x h.1).trans ((Ss.get_env h.2.1).trans (S.inst_close (fun r u e => ?_) h.2.2))
                unfold Plan.same at e
                split at e
                · next hr => cases e; exact (fixed r (hm r hr) hr τ θ k).symm
                · cases e⟩ else Option.none
            | .erased => Option.none
        | _, _ => Option.none) p.E.length
    let ⟨there⟩ ← allBelow (C := fun j => j ∈ p.fix ∨ bs[j]? = some .erased ∨ ∃ i, i < p.E.length ∧ p.E.at_ i = some (.root j))
      (fun j => if h : j ∈ p.fix then some ⟨.inl h⟩ else if h : bs[j]? = some .erased then some ⟨.inr (.inl h)⟩ else
        if h : p.from_ j < p.E.length ∧ p.E.at_ (p.from_ j) = some (.root j) then some ⟨.inr (.inr ⟨_, h⟩)⟩ else Option.none) p.m
    return ⟨fun P τ ⟨θ, h, k⟩ => ⟨fun i hi => each i hi τ θ k, fun j hj => (there j hj).elim
      (fun hf => .inr (by rw [fixed j hj hf τ θ k]; exact h j hj)) fun h => h.elim (fun e => .inr (by rw [args_at e]; exact has_erased'))
        fun ⟨i, hi, e⟩ => .inl ⟨i, hi, Ss.at_args e⟩⟩⟩
  else Option.none

/-- The plan for the copy `g` of `f`, by one call of each. -/
def Plan.of (f g : Glob) (ps : List Var) (as bs : Ss) : Plan := Id.run do
  let bl := bs.list
  let mut own_ : List (Option Nat) := []
  let mut hit : List Nat := []
  for a in as.list do
    -- (what's erased is that, whatever else is; and of two that are the same the one that nobody has yet)
    match if a = .erased then Option.none else (List.range bl.length).find? fun j => !hit.contains j && bl[j]? == some a with
    | some j => hit := j :: hit; own_ := some j :: own_
    | Option.none => own_ := Option.none :: own_
  -- (nor does a number within another argument stand for one that is an argument itself)
  let atom : S → Bool | .lit _ => true | .const _ _ .nil => true | _ => false
  let within := (bl.zip (List.range bl.length)).map fun (b, j) => if b = .erased || (atom b && hit.contains j) then .root 4000000000 else b
  let E := (as.list.zip own_.reverse).map fun (a, j) => match j with | some j => .root j | Option.none => a.abs within
  let isRoot : S → Bool | .root _ => true | _ => false
  let named := E.foldl (fun l e => if isRoot e then l else e.roots l) []
  let gone := (List.range bl.length).filter fun j => bl[j]? == some .erased
  let fix := (List.range bl.length).filter fun j => (named.contains j || !hit.contains j) && !gone.contains j
  let own j := 4200000000 + j
  let keep := (ps.zip E).filterMap fun (x, e) => match e with | .root j => if fix.contains j then some x else Option.none | _ => some x
  let σ := (ps.zip E).foldl (fun σ (x, e) => .cons' x e σ) (fix.foldl (fun σ j => .cons' (own j) (.root j) σ) .nil)
  return { f, g, m := bl.length, E := E.foldr (.cons' 0) .nil, σ, keep := keep ++ fix.map own, fix, gone, own
           from_ := fun j => (E.findIdx? (· == .root j)).getD 0 }

/-- The code, with calls of `g` where it calls `f` with the arguments that the copy is for. -/
def Plan.swap : (c : Code) → { c' : Code // ∀ P, Swap P (· = p.copied) (p.Inv P) (· ∈ p.keep) c c' }
  | .let_ x v k =>
    if hx : x ∈ p.keep then ⟨_, fun _ => .same⟩ else
    let ⟨k', hk⟩ := swap k
    let plain : { c' : Code // ∀ P, Swap P (· = p.copied) (p.Inv P) (· ∈ p.keep) (.let_ x v k) c' } := ⟨.let_ x v k', fun P => .let_ hx (hk P)⟩
    match hv : v with
    | .const f as =>
      let bs := p.given as
      if h : f = p.f ∧ as.length = p.E.length ∧ bs.length = p.m then match p.fits as bs with
        | some ⟨w⟩ => ⟨.let_ x (.const p.g bs) k', fun P => by
            rw [h.1]
            exact .call (d := p.copied) rfl h.2.1 h.2.2 (fun τ hτ => (w P τ hτ).1) (fun τ hτ => (w P τ hτ).2) hx (hk P)⟩
        | Option.none => hv ▸ plain
      else hv ▸ plain
    | _ => hv ▸ plain
  | .func jp x ps b k =>
    if h : x ∉ p.keep ∧ ∀ y, y ∈ ps → y ∉ p.keep then
      let ⟨b', hb⟩ := swap b
      let ⟨k', hk⟩ := swap k
      ⟨.func jp x ps b' k', fun P => .func h.1 h.2 (hb P) (hk P)⟩
    else ⟨_, fun _ => .same⟩
  | .cases t x alts => let ⟨a, h⟩ := swap alts; ⟨.cases t x a, fun P => .cases (h P)⟩
  | .alt c ys b r =>
    if h : ∀ y, y ∈ ys → y ∉ p.keep then
      let ⟨b', hb⟩ := swap b
      let ⟨r', hr⟩ := swap r
      ⟨.alt c ys b' r', fun P => .alt h (hb P) (hr P)⟩
    else ⟨_, fun _ => .same⟩
  | .rest b => let ⟨b', h⟩ := swap b; ⟨.rest b', fun P => .rest (h P)⟩
  | _ => ⟨_, fun _ => .same⟩

end Lcnf
