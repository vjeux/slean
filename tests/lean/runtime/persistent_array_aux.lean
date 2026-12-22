import Lean
/-!
spec 001 FR3 (same results): `PersistentArray`'s monadic helpers (`anyMAux`, `findSomeMAux`,
`findSomeRevMAux`, `forInAux`, `forMFrom0` and its `_lam_0`, `mapMAux`, `foldlMAux`,
`foldlFromMAux`, `forFromMAux`) and `Expr`'s `mkAppRangeAux`, `mkAppRevRangeAux` and
`etaExpandedAux`, ported to Rust. Lean exports their callers for inlining, so code that inlines a
caller calls the helper by name: here functions generic over the monad (nothing specializes
them) and `#eval`s run them, with an effect per element so the order of the visits shows, over
arrays deep enough to have inner nodes, and with start indexes inside the root and the tail.
-/

open Lean

def anyG [Monad m] (t : PersistentArray Nat) (p : Nat → m Bool) : m Bool := t.anyM p
def allG [Monad m] (t : PersistentArray Nat) (p : Nat → m Bool) : m Bool := t.allM p
def findG [Monad m] (t : PersistentArray Nat) (f : Nat → m (Option Nat)) : m (Option Nat) :=
  t.findSomeM? f
def findRevG [Monad m] (t : PersistentArray Nat) (f : Nat → m (Option Nat)) : m (Option Nat) :=
  t.findSomeRevM? f
def forInG [Monad m] (t : PersistentArray Nat) (f : Nat → Nat → m (ForInStep Nat)) : m Nat :=
  forIn t 0 f
def forMG [Monad m] (t : PersistentArray Nat) (f : Nat → m PUnit) (start : Nat) : m PUnit :=
  t.forM f start
def foldlMG [Monad m] (t : PersistentArray Nat) (f : Nat → Nat → m Nat) (start : Nat) : m Nat :=
  t.foldlM f 0 start
def mapMG [Monad m] (t : PersistentArray Nat) (f : Nat → m Nat) : m (PersistentArray Nat) :=
  t.mapM f


-- The public helpers called directly, the monad generic: their `_redArg` forms by name.
def anyAuxG [Monad m] (n : PersistentArrayNode Nat) (p : Nat → m Bool) : m Bool :=
  PersistentArray.anyMAux p n
def findAuxG [Monad m] (n : PersistentArrayNode Nat) (f : Nat → m (Option Nat)) : m (Option Nat) :=
  PersistentArray.findSomeMAux f n
def findRevAuxG [Monad m] (n : PersistentArrayNode Nat) (f : Nat → m (Option Nat)) :
    m (Option Nat) :=
  PersistentArray.findSomeRevMAux f n
def forInAuxG [Monad m] (n : PersistentArrayNode Nat) (f : Nat → Nat → m (ForInStep Nat)) :
    m (ForInStep Nat) :=
  PersistentArray.forInAux (inh := ⟨0⟩) f n 0
def mapAuxG [Monad m] (n : PersistentArrayNode Nat) (f : Nat → m Nat) :
    m (PersistentArrayNode Nat) :=
  PersistentArray.mapMAux f n
def forMFrom0G [Monad m] (t : PersistentArray Nat) (f : Nat → m PUnit) : m PUnit :=
  t.forMFrom0 f
def big : PersistentArray Nat := (List.range 2000).toPArray'

def visits (act : IO.Ref (Array Nat) → IO α) : IO (α × Array Nat) := do
  let log ← IO.mkRef #[]
  let r ← act log
  return (r, ← log.get)

def summary (xs : Array Nat) : String :=
  s!"{xs.size} visits, first {xs.toList.take 3}, last {xs.toList.reverse.take 3}"

#eval show IO Unit from do
  let (r, xs) ← visits fun log => anyG big fun x => do log.modify (·.push x); pure (x == 1500)
  IO.println s!"anyM: {r}, {summary xs}"
  let (r, xs) ← visits fun log => anyG big fun x => do log.modify (·.push x); pure (x == 5000)
  IO.println s!"anyM none: {r}, {summary xs}"
  let (r, xs) ← visits fun log => allG big fun x => do log.modify (·.push x); pure (x < 1990)
  IO.println s!"allM: {r}, {summary xs}"
  let (r, xs) ← visits fun log => findG big fun x => do
    log.modify (·.push x); pure (if x * x > 1000000 then some x else none)
  IO.println s!"findSomeM?: {r}, {summary xs}"
  let (r, xs) ← visits fun log => findRevG big fun x => do
    log.modify (·.push x); pure (if x < 40 then some x else none)
  IO.println s!"findSomeRevM?: {r}, {summary xs}"
  let (r, xs) ← visits fun log => findRevG big fun x => do
    log.modify (·.push x); pure (if x == 1990 then some x else none)
  IO.println s!"findSomeRevM? in the tail: {r}, {summary xs}"
  let (r, xs) ← visits fun log => forInG big fun x acc => do
    log.modify (·.push x); pure (if x == 1234 then .done (acc + 1000000) else .yield (acc + x))
  IO.println s!"forIn: {r}, {summary xs}"
  let (r, xs) ← visits fun log => forInG big fun x acc => do
    log.modify (·.push x); pure (.yield (acc + x))
  IO.println s!"forIn all: {r}, {summary xs}"
  for start in [0, 7, 1000, 1990, 2500] do
    let ((), xs) ← visits fun log => forMG big (fun x => log.modify (·.push x)) start
    IO.println s!"forM from {start}: {summary xs}"
    let (r, xs) ← visits fun log => foldlMG big (fun acc x => do log.modify (·.push x); pure (acc + x)) start
    IO.println s!"foldlM from {start}: {r}, {summary xs}"
  let (r, xs) ← visits fun log => mapMG big fun x => do log.modify (·.push x); pure (x * 2)
  IO.println s!"mapM: size {r.size}, sum {r.foldl (· + ·) 0}, r[1999] {r[1999]!}, {summary xs}"

#eval (show StateM Nat Nat from foldlMG big (fun acc x => do modify (· + 1); pure (acc + x)) 33).run 0

#eval mkAppRange (mkConst `f) 1 3 #[mkConst `a, mkConst `b, mkConst `c, mkConst `d]
#eval mkAppRange (mkConst `f) 3 1 #[mkConst `a, mkConst `b]
#eval Expr.mkAppRevRange (mkConst `f) 1 3 #[mkConst `a, mkConst `b, mkConst `c, mkConst `d]
#eval Expr.mkAppRevRange (mkConst `f) 2 2 #[mkConst `a]
#eval Expr.etaExpanded? (.lam `x (mkConst `Nat) (.app (mkConst `g) (.bvar 0)) .default)
#eval Expr.etaExpanded? (.lam `x (mkConst `Nat) (.lam `y (mkConst `Nat)
  (mkApp2 (mkConst `g) (.bvar 1) (.bvar 0)) .default) .default)
#eval Expr.etaExpanded? (.lam `x (mkConst `Nat) (.app (.bvar 0) (.bvar 0)) .default)
#eval Expr.etaExpandedStrict? (mkConst `g)

#eval show IO Unit from do
  let root := big.root
  let (r, xs) ← visits fun log => anyAuxG root fun x => do log.modify (·.push x); pure (x == 700)
  IO.println s!"anyMAux: {r}, {summary xs}"
  let (r, xs) ← visits fun log => findAuxG root fun x => do
    log.modify (·.push x); pure (if x > 900 then some x else none)
  IO.println s!"findSomeMAux: {r}, {summary xs}"
  let (r, xs) ← visits fun log => findRevAuxG root fun x => do
    log.modify (·.push x); pure (if x < 100 then some x else none)
  IO.println s!"findSomeRevMAux: {r}, {summary xs}"
  let (r, xs) ← visits fun log => forInAuxG root fun x acc => do
    log.modify (·.push x); pure (if x == 300 then .done acc else .yield (acc + x))
  let r := match r with | .done b => s!"done {b}" | .yield b => s!"yield {b}"
  IO.println s!"forInAux: {r}, {summary xs}"
  let (r, xs) ← visits fun log => forInAuxG root fun x acc => do
    log.modify (·.push x); pure (.yield (acc + x))
  let r := match r with | .done b => s!"done {b}" | .yield b => s!"yield {b}"
  IO.println s!"forInAux all: {r}, {summary xs}"
  let (r, xs) ← visits fun log => mapAuxG root fun x => do log.modify (·.push x); pure (x + 1)
  let t : PersistentArray Nat := { big with root := r }
  IO.println s!"mapMAux: sum {t.foldl (· + ·) 0}, {summary xs}"
  let ((), xs) ← visits fun log => forMFrom0G big fun x => log.modify (·.push x)
  IO.println s!"forMFrom0: {summary xs}"
