/-!
spec 023 FR114: the local context of a term's info has each binder's type, and its value, as they were
elaborated: with the metavariables that a later part of the term assigns. The universe of `α → m β` is
that of `α : Type ?u` and `β : Type ?u` (`max v ?u`), instantiated when it is printed.
-/
universe u v

#info_trees in
theorem a (m : Type u → Type v) [Monad m]
    (h : ∀ {α β} (x : α) (f : α → m β), pure x >>= f = f x) : True := trivial

#info_trees in
theorem b (m : Type u → Type v) [Monad m]
    (h : ∀ {α β γ} (x : m α) (f : α → m β) (g : β → m γ), x >>= f >>= g = x >>= fun x => f x >>= g) :
    True := trivial

#info_trees in
theorem c (m : Type u → Type v) (h : (fun {α β} (f : α → m β) => f) = fun {α β : Type u} (f : α → m β) => f) :
    True := trivial

#info_trees in
theorem d (m : Type u → Type v) (n : ∀ {α : Type u}, m α → Nat)
    (h : ∀ {α β}, let t := (α → m β); ∀ (f : t) (x : α), n (f x) = 0) :
    True := trivial

#info_trees in
theorem e (m : Type u → Type v) (n : ∀ {α : Type u}, m α → Nat)
    (h : ∀ {α β} (f : α → m β) (x : α), let g : α → m β := f; have k : α → m β := g; n (k x) = 0) :
    True := trivial
