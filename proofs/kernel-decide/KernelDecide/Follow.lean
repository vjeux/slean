import KernelDecide.WholeRight
/-!
# A run that was written down, step by step

The follower takes what the machine did (an instruction, a call that was found, a copy of the heap) and does it by the proof's own steps; whoever waits gets its value at once, as in the
machine. Where the log says how far heap and stack go, that's compared.
-/
open Std
namespace Rules

/-- A word as the log has it. -/
def File.logWord (f : File) (s : String) : Word := match s.toList with
  | 'r' :: r => .ref (num (String.ofList r))
  | _ => f.wordOf s

/-- What's reached: where the machine is, and that the proof's steps lead there from the question on. -/
structure Reached (P : Program Nat String) (g pc : Nat) where
  m : Mem
  md : Mode
  ok : Steps P (begins P g pc) (m.abs, md)

variable {P : Program Nat String} {g pc : Nat} (texts : Nat → Bool)

def Reached.step (r : Reached P g pc) (s : Say) : Err (Reached P g pc) := match h : after P texts (r.m, r.md) s with
  | .ok (m, md) => .ok ⟨m, md, r.ok.trans (after_ok h)⟩
  | .error e => .error e

/-- Whoever waits gets it, one after the other. -/
def Reached.settle : Nat → Reached P g pc → Err (Reached P g pc)
  | 0, _ => .error "too many wait"
  | n + 1, r => match r.md with
    | .gives _ => if r.m.waits.isEmpty then .ok r else do settle n (← r.step texts .got)
    | .code .. => .ok r

/-- Where the objects go when the heap is copied, in the machine's order: those on the stack first, then the closed terms', whoever waits, and then what each of them has. Nothing of this
has to be right: `moved` looks at what comes of it. -/
structure Plan where
  to : HashMap Nat Nat := {}
  from_ : HashMap Nat Nat := {}
  next : Nat := 2
  queue : Array Nat := #[]

def sizeOf_ : Obj Nat → Nat
  | .con _ ws | .closure _ ws | .later _ ws _ => max ws.length 1
  | .number n => max (n.log2 / 64 + 1) 1
  | .was _ | .term .. => 1

def Plan.word (h : HashMap Nat (Obj Nat)) (sizes : HashMap Nat Nat) (p : Plan) (w : Word) : Plan := match follow h far w with
  | .ref a => if p.to.contains a then p else match h[a]? with
    | some o => { to := p.to.insert a p.next, from_ := p.from_.insert p.next a, next := p.next + 1 + (sizes[a]?).getD (sizeOf_ o), queue := p.queue.push a }
    | none => p
  | _ => p

partial def Plan.rest (h : HashMap Nat (Obj Nat)) (k : Nat) (p : Plan) : Plan := match p.queue[k]? with
  | none => p
  | some a => Plan.rest h (k + 1) (((h[a]?).map Obj.words).getD [] |>.foldl (Plan.word h {}) p)

def planOf (terms : Nat) (m : Mem) : Plan :=
  let p := m.stack.foldl (Plan.word m.heap {}) {}
  let p := (List.range terms).foldl (fun p k => match m.looked[k]? with | some w => Plan.word m.heap {} p w | none => p) p
  -- (the innermost waits last)
  let p := m.waits.reverse.foldl (fun p w => match w with | .later w => Plan.word m.heap {} p w | _ => p) p
  Plan.rest m.heap 0 p

/-- So many instructions, one after the other. -/
def Reached.plain : Nat → Reached P g pc → Err (Reached P g pc)
  | 0, r => .ok r
  | n + 1, r => do Reached.plain n (← (← r.step texts (.ins .plain)).settle texts 100000000)

/-- One line of the log. -/
def Reached.line (f : File) (r : Reached P g pc) (l : String) : Err (Reached P g pc) := match l.splitOn " " with
  | ["I", n] => r.plain texts (num n)
  | ["O"] => do (← r.step texts (.ins .one)).settle texts 100000000
  | ["K"] => do (← r.step texts (.ins .keeps)).settle texts 100000000
  | ["F", w] => do (← r.step texts (.ins (.found (f.logWord w)))).settle texts 100000000
  | "W" :: ws => do (← r.step texts (.ins (.asked (ws.map f.logWord)))).settle texts 100000000
  | ["C", n] => do
    let p := planOf f.terms.size r.m
    let r ← r.step texts (.copied p.to p.from_ p.next)
    if p.next = num n then .ok r else .error s!"the copied heap has {p.next} words, the machine's {n}"
  | ["S", pc', base, heap, stack, waits] => match r.md with
    | .code pc base' =>
      if pc = num pc' ∧ base' = num base ∧ r.m.next = num heap ∧ r.m.stack.size = num stack ∧ r.m.waits.length = num waits then .ok r
      else .error s!"it's at {pc} {base'} {r.m.next} {r.m.stack.size} {r.m.waits.length}, the machine at {l}"
    | .gives _ => .error "it's over, and the machine goes on"
  | _ => .ok r

/-- The machine as it begins with the question. -/
def Checked.begin {f : File} (c : Checked f) : Err (Reached c.B.P 0 c.pc) := match h : Mem.empty.enter c.B.P 0 c.pc with
  | .error e => .error e
  | .ok (m, md) => .ok ⟨m, md, by
      have := Mem.enter_ok h
      rw [this, Mem.empty_abs]; exact .none⟩

/-- **What a program that was looked at and a run that was followed say together:** in every theory of the environment that was written down (`Theory`), the term that was asked about equals
`Bool.true`, if it's a good one. -/
def File.IsTrue (f : File) : Prop := ∀ T : Theory (f.world f.table), T.ok (f.table.tm f.asked) → T.eq (f.table.tm f.asked) (.const (f.pre 3) 0)

/-- So in every environment, a forged one too, the kernel's own steps lead from that term to `Bool.true`, in some order and both ways, if the machine didn't go by types. -/
theorem File.IsTrue.by_steps {f : File} (nothing : f.grounded = false) (h : f.IsTrue) : Eqv (f.world f.table) (f.table.tm f.asked) (.const (f.pre 3) 0) := h (.least _ nothing) trivial

def Reached.says {f : File} (c : Checked f) (r : Reached c.B.P 0 c.pc) : Option (PLift f.IsTrue) := match r with
  | ⟨m, .gives w, ok⟩ =>
    if h : m.waits.isEmpty = true ∧ w = c.B.P.bools true then some ⟨c.says (h.2 ▸ ok) (List.isEmpty_iff.1 h.1)⟩ else none
  | ⟨_, .code .., _⟩ => none

/-- The whole check of a program and its run: whether the machine's answer is `true`, with the proof, or it has none. -/
def File.follow (f : File) (log : List String) : Err (Option (PLift f.IsTrue)) := do
  let c ← f.check
  let rec go : Reached c.B.P 0 c.pc → Nat → List String → Err (Reached c.B.P 0 c.pc)
    | r, _, [] => .ok r
    | r, k, l :: ls => match r.line (fun k => match f.nodes[f.closedTerm k]? with | some (.str _) => true | _ => false) f l with
      | .ok r => go r (k + 1) ls
      -- (where the machine gives the question back, so does this, at the same instruction, or at the value that needs itself, which the machine sees when it's done with the words around it)
      | .error e => if f.ended = "left" ∧ ls.length ≤ 4 then .ok r else .error s!"line {k}: {e}"
  let r ← go (← c.begin) 1 log
  .ok (r.says c)

#print axioms File.follow

end Rules
