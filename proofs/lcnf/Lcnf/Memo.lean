import Lcnf.Look

/-!
# What was shown once

The same two terms come up on several ways through the code, a join point's body on each way into it. What was shown of them on one way holds on
another one if that knows everything that it rests on. So it's shown a second time with what's known of these two alone (`Known.narrow`), and from
then on it's there for all ways that know as much.
-/

namespace Lcnf
variable {tb : Tables} {P : Prog} {θ : Nat → T}

/-- Whether `j` says all that `i` does. -/
def Info.within (i j : Info) : Bool :=
  (!i.has || j.has) && (i.is.isNone || i.is == j.is) && i.isnt.all (j.isnt.contains ·) && (!i.con || j.con) && decide (i.takes ≤ j.takes) &&
    (i.cur.isNone || i.cur == j.cur) && i.ge.isEmpty && (i.among.isNone || i.among == j.among)

theorem Info.within_holds {i j : Info} (h : i.within j = true) {t} (k : j.Holds P θ t) : i.Holds P θ t := by
  unfold Info.within at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff, Option.isNone_iff_eq_none,
    List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact {
    has := fun e => k.has (h1.resolve_left (by simp [e]))
    is := fun c e => k.is c ((h2.resolve_left (by simp [e])) ▸ e)
    isnt := fun c hc => k.isnt c (h3 c hc)
    con := fun e => k.con (h4.resolve_left (by simp [e]))
    among := fun cs e => k.among cs ((h8.resolve_left (by simp [e])) ▸ e)
    takes := k.takes.mono h5
    cur := fun s e => k.cur s ((h6.resolve_left (by simp [e])) ▸ e)
    ge := fun s hs => by rw [h7] at hs; cases hs }

abbrev Facts := List (S × Info)

/-- They are all so. -/
def Facts.Hold (P : Prog) (θ : Nat → T) (l : Facts) : Prop := ∀ f, f ∈ l → f.2.Holds P θ (f.1.close θ)

/-- Whether `Γ` knows all of these. -/
def Known.knows (tb : Tables) (Γ : Known) : (l : Facts) → Option (Yes (Always tb Γ fun P θ => l.Hold P θ))
  | [] => some ⟨fun _ _ _ _ _ h => nomatch h⟩
  | f :: l => if h : f.2.within (Γ.info f.1) = true then (Γ.knows tb l).map fun ⟨k⟩ =>
      ⟨fun P fit θ o g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ Info.within_holds h (o.info f.1)) (k P fit θ o g)⟩
    else Option.none

/-- What `Γ` knows of these terms, and no more. -/
structure Narrow (Γ : Known) where
  Δ : Known
  facts : Facts
  known : ∀ P θ, Γ.Ok P θ → facts.Hold P θ
  ok : ∀ P θ, facts.Hold P θ → Δ.Ok P θ

def Known.keep (Γ : Known) : (l : List S) → { N : Narrow Γ // N.Δ.next = Γ.next }
  | [] => ⟨{ Δ := .empty Γ.next, facts := [], known := fun _ _ _ _ h => (nomatch h), ok := fun _ _ _ => Known.empty_ok }, rfl⟩
  | s :: l =>
    let ⟨N, e⟩ := Γ.keep l
    if h : s.bound ≤ Γ.next then
      let i : Info := { Γ.info s with ge := [] }
      have hi : i.Below Γ.next := { cur := (Γ.info_below s).cur, ge := fun _ h => nomatch h }
      ⟨{ Δ := N.Δ.put s i (e ▸ h) (e ▸ hi), facts := (s, i) :: N.facts
         known := fun P θ o f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ { Known.Ok.info o s with ge := fun _ h => nomatch h }) (N.known P θ o f)
         ok := fun P θ h => Known.put_ok (N.ok P θ fun f hf => h f (List.mem_cons_of_mem _ hf)) (h (s, i) (List.mem_cons_self ..)) }, e⟩
    else ⟨N, e⟩

/-- The parts of these terms of which `Γ` knows something, and of what they come to. -/
partial def Known.parts (Γ : Known) (ts : List S) : List S := (go ts ({}, [])).2
where
  go : List S → Std.HashSet S × List S → Std.HashSet S × List S
  | [], r => r
  | t :: ts, (seen, l) =>
    if seen.contains t || seen.size > 4000 then go ts (seen, l) else
    let seen := seen.insert t
    let (l, ts) := match Γ.map[t]? with
      -- (what's known of the fields of what a constructor made counts only where the field is named)
      | some i => (t :: l, match i.cur with | some (.const ..) | Option.none => ts | some u => u :: ts)
      | Option.none => (l, ts)
    go (match t with
      | .proj _ _ s | .enter _ s => s :: ts
      | .const _ _ as | .clo _ as _ _ | .run _ as _ => all as ts
      | .app _ s as => s :: all as ts
      | _ => ts) (seen, l)
  all : Ss → List S → List S
  | .nil, ts => ts
  | .cons _ _ s r, ts => s :: all r ts

/-- These terms and all of their parts, and of what they come to: nothing if that's too many. -/
partial def Known.named (tb : Tables) (Γ : Known) (ts : List S) : Option (Array S) := (go ts ({}, #[])).map (·.2)
where
  go : List S → Std.HashSet S × Array S → Option (Std.HashSet S × Array S)
  | [], r => some r
  | t :: ts, (seen, l) =>
    if seen.contains t then go ts (seen, l) else if l.size > 400 then Option.none else
    let ts := match (Γ.info t).cur with | some u => u :: ts | Option.none => ts
    go (match t with
      | .proj _ _ s | .enter _ s => s :: ts
      | .const _ _ as | .clo _ as _ _ | .run _ as _ => Known.parts.all as ts
      | .app _ s as => s :: Known.parts.all as ts
      | _ => ts) (seen.insert t, match t with | .lit _ | .erased => l | _ => l.push t)

/-- What `Γ` knows of these terms. The index is the same, but for what isn't known to be there then. -/
def Known.narrow (tb : Tables) (Γ : Known) (ts : List S) : Narrow Γ :=
  let ⟨N, _⟩ := Γ.keep (Γ.parts ts)
  let there (s : S) : Bool := (here tb N.Δ s).isSome
  { N with
    Δ := N.Δ.find fun _ => { Γ.index with
      calls := Γ.index.calls.map fun _ l => l.filter there
      apps := Γ.index.apps.filter there
      funs := Γ.index.funs.map fun _ l => l.filter there
      jumps := Γ.index.jumps.map fun _ l => l.filter there
      stuck := Γ.index.stuck.map fun _ l => l.filter there
      all := Γ.index.all.filter there }
    ok := N.ok }

/-- What was shown of two terms, and what it rests on. -/
structure Shown (tb : Tables) where
  a : S
  b : S
  facts : Facts
  yes : ∀ P, tb.Fit P → ∀ θ, facts.Hold P θ → Le P (a.close θ) (b.close θ)

end Lcnf
