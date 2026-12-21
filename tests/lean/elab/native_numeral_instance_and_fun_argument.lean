-- spec 027 FR28: `mkInstMVar` synthesizes a numeral's instance at once, its type's metavariables
-- and all, and leaves it pending only when the search does not assign it. `OfNat (?n → MyUnit) 1`
-- has its instance before `l` tells `?n`, so `compactForm`'s type holds no metavariable (the
-- native elaborator left it pending: "Failed to infer type of definition `compactForm`",
-- grh-lean's `RepresentationDefs`).
structure MyUnit where val : Nat
instance {n : Type u} : OfNat (n → MyUnit) 1 := ⟨fun _ => ⟨1⟩⟩
abbrev HCParam {n : Type u} (_ : n → MyUnit) := n → Int
abbrev toHCParam {n : Type u} (ε : n → MyUnit) (l : n → Int) : HCParam ε := l
variable {n : Type u} {ε : n → MyUnit}
abbrev HCParam.compactForm (l : HCParam ε) := toHCParam 1 l
#check @HCParam.compactForm

-- spec 027 FR28: a `fun` argument's expected type is `fType`'s domain as it stands: `DRF Nat ?β m`
-- unfolds to `… (?β a)`, which `instantiateMVars` beta-reduces once `?β` is the function
-- `fun a => β (a+1)`: `k`'s type argument is `β (x+1)`, not `(fun a => β (a+1)) x`.
abbrev DF (α : Type) (β : α → Type) (m : Type → Type) := (a : α) → m (β a)
abbrev DFT (α : Type) (β : α → Type) (m : Type → Type) := ReaderT (DF α β m) m
abbrev DRF (α : Type) (β : α → Type) (m : Type → Type) := DF α β (DFT α β m)
def k {m : Type → Type} {γ : Type} [Inhabited (m γ)] : m γ := default
def recF {α : Type} {β : α → Type} {m : Type → Type} (_f : DRF α β m) : DF α β m := fun _ => sorry
def t4 {m : Type → Type} [∀ γ, Inhabited (m γ)] (β : Nat → Type) :
    DF Nat (fun a => β (a+1)) m := recF fun _ => k
set_option pp.explicit true in
#print t4

-- The same after an explicit argument at which the expected type is propagated (Lake's
-- `recFetchMemoize`, `inline <| recFetchAcyclic keyOf fun a => …`): the next argument's domain
-- still holds `?β`, assigned since.
def recK {α : Type} {β : α → Type} {m : Type → Type} (_key : α → Nat) (_f : DRF α β m) :
    DF α β m := fun _ => sorry
def t5 {m : Type → Type} [∀ γ, Inhabited (m γ)] (β : Nat → Type) (key : Nat → Nat) :
    DF Nat (fun a => β (key a)) m := inline <| recK key (fun _ => k)
set_option pp.explicit true in
#print t5

-- Every argument's expected type is the domain as it stands, a named one's and a structure
-- instance field's included.
def t6 {m : Type → Type} [∀ γ, Inhabited (m γ)] (β : Nat → Type) (key : Nat → Nat) :
    DF Nat (fun a => β (key a)) m := recK (_f := fun _ => k) key
set_option pp.explicit true in
#print t6
structure Wrap (α : Type) (β : α → Type) (m : Type → Type) where
  key : α → Nat
  run : DRF α β m
def t7 {m : Type → Type} [∀ γ, Inhabited (m γ)] (β : Nat → Type) (key : Nat → Nat) :
    Wrap Nat (fun a => β (key a)) m := { key := key, run := fun _ => k }
set_option pp.explicit true in
#print t7
