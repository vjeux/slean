-- spec 003 FR13: an error in every place of every kind of `do` element, elaborated by the elaborator of today and, after an edit of
-- one word, by the legacy one. An error message keeps the context of its term, that one has the elaborators of the elements that
-- are made into terms, and the server gives messages to a task: until Dec 25, 2026 those elaborators belonged to one thread, and
-- `_ <- bad` ended the process (#56).
import Lean
set_option backward.do.legacy false
variable (e : Lean.Expr) (s : Lean.Syntax)

def f0 : Lean.MetaM Unit := do
  bad
  pure ()

def f1 : Lean.MetaM Unit := do
  bad 1 2
  pure ()

def f2 : Lean.MetaM Unit := do
  do bad
  pure ()

def f3 : Lean.MetaM Unit := do
  x <- bad
  pure ()

def f4 : Lean.MetaM Unit := do
  _ <- bad
  pure ()

def f5 : Lean.MetaM Unit := do
  _ <- (1 : Nat)
  pure ()

def f6 : Lean.MetaM Unit := do
  _ <- [1].mapM
  pure ()

def f7 : Lean.MetaM Unit := do
  _ <- sorry
  pure ()

def f8 : Lean.MetaM Unit := do
  let _ <- bad
  pure ()

def f9 : Lean.MetaM Unit := do
  let x <- bad
  pure ()

def f10 : Lean.MetaM Unit := do
  let x : bad <- pure 1
  pure ()

def f11 : Lean.MetaM Unit := do
  let mut x <- bad
  x := 1
  pure ()

def f12 : Lean.MetaM Unit := do
  let (a, b) <- bad
  pure ()

def f13 : Lean.MetaM Unit := do
  let (a, b) : Nat × Nat <- bad
  pure ()

def f14 : Lean.MetaM Unit := do
  let ⟨a, b⟩ <- pure (bad, 1)
  pure ()

def f15 : Lean.MetaM Unit := do
  let bad a <- pure 1
  pure ()

def f16 : Lean.MetaM Unit := do
  let mut (a, b) <- bad
  a := b
  pure ()

def f17 : Lean.MetaM Unit := do
  let some a <- bad | return
  pure ()

def f18 : Lean.MetaM Unit := do
  let some a <- pure (some 1) | bad
  pure ()

def f19 : Lean.MetaM Unit := do
  let some a <- pure (some 1) | return
    bad
  pure ()

def f20 : Lean.MetaM Unit := do
  let #[a, b] <- bad | return
  pure ()

def f21 : Lean.MetaM Unit := do
  let mut some a <- bad | return
  pure ()

def f22 : Lean.MetaM Unit := do
  let x := bad
  pure ()

def f23 : Lean.MetaM Unit := do
  let x : bad := 1
  pure ()

def f24 : Lean.MetaM Unit := do
  let x (n : bad) := 1
  pure ()

def f25 : Lean.MetaM Unit := do
  let mut x := bad
  x := 2
  pure ()

def f26 : Lean.MetaM Unit := do
  let (a, b) := bad
  pure ()

def f27 : Lean.MetaM Unit := do
  let bad a := 1
  pure ()

def f28 : Lean.MetaM Unit := do
  let mut (a, b) := bad
  b := a
  pure ()

def f29 : Lean.MetaM Unit := do
  let f | 0 => bad | _ => 1
  pure ()

def f30 : Lean.MetaM Unit := do
  let some a := bad | return
  pure ()

def f31 : Lean.MetaM Unit := do
  let some a := some 1 | bad
  pure ()

def f32 : Lean.MetaM Unit := do
  let mut some a := bad | return
  pure ()

def f33 : Lean.MetaM Unit := do
  let (eq := h) x := bad
  pure ()

def f34 : Lean.MetaM Unit := do
  let (zeta := bad) x := 1
  pure ()

def f35 : Lean.MetaM Unit := do
  have x := bad
  pure ()

def f36 : Lean.MetaM Unit := do
  have x : bad := 1
  pure ()

def f37 : Lean.MetaM Unit := do
  have (a, b) := bad
  pure ()

def f38 : Lean.MetaM Unit := do
  have : 1 = 2 := bad
  pure ()

def f39 : Lean.MetaM Unit := do
  let rec x := bad
  pure ()

def f40 : Lean.MetaM Unit := do
  let rec f (n : bad) : Nat := 1
  pure ()

def f41 : Lean.MetaM Unit := do
  let_expr Eq a b c := bad | return
  pure ()

def f42 : Lean.MetaM Unit := do
  let_expr Eq a b c := e | bad
  pure ()

def f43 : Lean.MetaM Unit := do
  let_expr Eq a b c <- bad | return
  pure ()

def f44 : Lean.MetaM Unit := do
  let mut x := 1
  x := bad
  pure ()

def f45 : Lean.MetaM Unit := do
  let mut x := 1
  x <- bad
  pure ()

def f46 : Lean.MetaM Unit := do
  let mut x := 1
  x : bad := 2
  pure ()

def f47 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 1
  (x, y) := bad
  pure ()

def f48 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 2
  (x, y) <- bad
  pure ()

def f49 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 2
  (x, _) <- bad
  y := x
  pure ()

def f50 : Lean.MetaM Unit := do
  bad := 1
  pure ()

def f51 : Lean.MetaM Unit := do
  bad <- pure 1
  pure ()

def f52 : Lean.MetaM Unit := do
  (bad, _) := (1, 2)
  pure ()

def f53 : Lean.MetaM Unit := do
  (bad, _) <- pure (1, 2)
  pure ()

def f54 : Lean.MetaM Unit := do
  if bad then pure () else pure ()
  pure ()

def f55 : Lean.MetaM Unit := do
  if true then bad else pure ()
  pure ()

def f56 : Lean.MetaM Unit := do
  if true then pure () else bad
  pure ()

def f57 : Lean.MetaM Unit := do
  if h : bad then pure ()
  pure ()

def f58 : Lean.MetaM Unit := do
  if (<- bad) then pure ()
  pure ()

def f59 : Lean.MetaM Unit := do
  if true then pure () else if bad then pure ()
  pure ()

def f60 : Lean.MetaM Unit := do
  if let some x := bad then pure ()
  pure ()

def f61 : Lean.MetaM Unit := do
  if let some x := some 1 then bad
  pure ()

def f62 : Lean.MetaM Unit := do
  if let some x <- bad then pure ()
  pure ()

def f63 : Lean.MetaM Unit := do
  if let some x <- pure (some 1) then bad x
  pure ()

def f64 : Lean.MetaM Unit := do
  if let bad x := 1 then pure ()
  pure ()

def f65 : Lean.MetaM Unit := do
  unless bad do pure ()
  pure ()

def f66 : Lean.MetaM Unit := do
  unless true do bad
  pure ()

def f67 : Lean.MetaM Unit := do
  match bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f68 : Lean.MetaM Unit := do
  match 1 with
  | 1 => bad
  | _ => pure ()
  pure ()

def f69 : Lean.MetaM Unit := do
  match 1 with
  | bad x => pure ()
  | _ => pure ()
  pure ()

def f70 : Lean.MetaM Unit := do
  match 1, bad with
  | 1, 2 => pure ()
  | _, _ => pure ()
  pure ()

def f71 : Lean.MetaM Unit := do
  match <- bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f72 : Lean.MetaM Unit := do
  match h : bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f73 : Lean.MetaM Unit := do
  match (some 1) with
  | some x y => pure ()
  | none => pure ()
  pure ()

def f74 : Lean.MetaM Unit := do
  match (dependent := true) bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f75 : Lean.MetaM Unit := do
  match (dependent := true) 1 with
  | 1 => bad
  | _ => pure ()
  pure ()

def f76 : Lean.MetaM Unit := do
  match (motive := bad) 1 with
  | _ => pure ()
  pure ()

def f77 : Lean.MetaM Unit := do
  match bad with
  | `($x + $y) => pure ()
  | _ => pure ()
  pure ()

def f78 : Lean.MetaM Unit := do
  match s with
  | `($x + $y) => bad
  | _ => pure ()
  pure ()

def f79 : Lean.MetaM Unit := do
  match_expr bad with
  | Eq a b c => pure ()
  | _ => pure ()
  pure ()

def f80 : Lean.MetaM Unit := do
  match_expr e with
  | Eq a b c => bad
  | _ => pure ()
  pure ()

def f81 : Lean.MetaM Unit := do
  match_expr e with
  | Eq a b c => pure ()
  | _ => bad
  pure ()

def f82 : Lean.MetaM Unit := do
  match_expr (meta := false) e with
  | Eq a b c => bad
  | _ => pure ()
  pure ()

def f83 : Lean.MetaM Unit := do
  for x in bad do pure ()
  pure ()

def f84 : Lean.MetaM Unit := do
  for x in [1] do bad
  pure ()

def f85 : Lean.MetaM Unit := do
  for x in [1] do
    _ <- bad
  pure ()

def f86 : Lean.MetaM Unit := do
  for (a, b) in bad do pure ()
  pure ()

def f87 : Lean.MetaM Unit := do
  for bad x in [1] do pure ()
  pure ()

def f88 : Lean.MetaM Unit := do
  for h : x in bad do pure ()
  pure ()

def f89 : Lean.MetaM Unit := do
  for h : x in [1] do bad
  pure ()

def f90 : Lean.MetaM Unit := do
  for x in [1], y in bad do pure ()
  pure ()

def f91 : Lean.MetaM Unit := do
  for x in [1], y in [2] do bad
  pure ()

def f92 : Lean.MetaM Unit := do
  let mut x := 1
  for y in [1] do
    x := bad
  pure ()

def f93 : Lean.MetaM Unit := do
  let mut x := 1
  for y in [1] do
    if x = 1 then return bad
    x := y
  pure ()

def f94 : Lean.MetaM Unit := do
  while bad do pure ()
  pure ()

def f95 : Lean.MetaM Unit := do
  while true do bad
  pure ()

def f96 : Lean.MetaM Unit := do
  while let some x := bad do pure ()
  pure ()

def f97 : Lean.MetaM Unit := do
  while h : bad do pure ()
  pure ()

def f98 : Lean.MetaM Unit := do
  repeat bad
  pure ()

def f99 : Lean.MetaM Unit := do
  repeat
    _ <- bad
  pure ()

def f100 : Lean.MetaM Unit := do
  repeat
    bad
  until true
  pure ()

def f101 : Lean.MetaM Unit := do
  repeat
    pure ()
  until bad
  pure ()

def f102 : Lean.MetaM Unit := do
  try bad catch _ => pure ()
  pure ()

def f103 : Lean.MetaM Unit := do
  try pure () catch _ => bad
  pure ()

def f104 : Lean.MetaM Unit := do
  try pure () catch e : bad => pure ()
  pure ()

def f105 : Lean.MetaM Unit := do
  try pure () catch
    | bad x => pure ()
  pure ()

def f106 : Lean.MetaM Unit := do
  try pure () finally bad
  pure ()

def f107 : Lean.MetaM Unit := do
  try bad finally pure ()
  pure ()

def f108 : Lean.MetaM Unit := do
  let mut x := 1
  try x := bad catch _ => x := 2
  pure ()

def f109 : Lean.MetaM Unit := do
  return bad
  pure ()

def f110 : Lean.MetaM Unit := do
  return (<- bad)
  pure ()

def f111 : Lean.MetaM Unit := do
  if true then return bad
  pure ()

def f112 : Lean.MetaM Unit := do
  break
  pure ()

def f113 : Lean.MetaM Unit := do
  continue
  pure ()

def f114 : Lean.MetaM Unit := do
  IO.println (<- bad)
  pure ()

def f115 : Lean.MetaM Unit := do
  IO.println (<- pure bad)
  pure ()

def f116 : Lean.MetaM Unit := do
  IO.println s!"{<- bad} {bad}"
  pure ()

def f117 : Lean.MetaM Unit := do
  let x := 1 + (<- bad)
  pure ()

def f118 : Lean.MetaM Unit := do
  dbg_trace bad
  pure ()

def f119 : Lean.MetaM Unit := do
  dbg_trace "{bad}"
  pure ()

def f120 : Lean.MetaM Unit := do
  assert! bad
  pure ()

def f121 : Lean.MetaM Unit := do
  debug_assert! bad
  pure ()

def f122 : Lean.MetaM Unit := do
  assert bad
  pure ()

def f123 : Lean.MetaM Unit := do
  let f := fun x => do
    _ <- bad
  f 1
  pure ()

def f124 : Lean.MetaM Unit := do
  erased x := bad
  pure ()

def f125 : Lean.MetaM Unit := do
  erased x <- bad
  pure ()

def last : StateT Nat (Except String) Nat := do
  let (a, b) <- bad
  return a

example := do
  _ <- bad
  return 1

example : Nat := Id.run do
  let (a, b) <- bad
  return a

instance : Inhabited (IO Nat) where
  default := do
    let some a <- bad | return 1
    return a

#eval show IO Unit from do
  _ <- bad

theorem t : (do let (a, b) <- bad; some a) = some 1 := by
  exact do
    _ <- bad
-- lsp-edits: next version
-- spec 003 FR13: an error in every place of every kind of `do` element, elaborated by the elaborator of today and, after an edit of
-- one word, by the legacy one. An error message keeps the context of its term, that one has the elaborators of the elements that
-- are made into terms, and the server gives messages to a task: until Dec 25, 2026 those elaborators belonged to one thread, and
-- `_ <- bad` ended the process (#56).
import Lean
set_option backward.do.legacy true
variable (e : Lean.Expr) (s : Lean.Syntax)

def f0 : Lean.MetaM Unit := do
  bad
  pure ()

def f1 : Lean.MetaM Unit := do
  bad 1 2
  pure ()

def f2 : Lean.MetaM Unit := do
  do bad
  pure ()

def f3 : Lean.MetaM Unit := do
  x <- bad
  pure ()

def f4 : Lean.MetaM Unit := do
  _ <- bad
  pure ()

def f5 : Lean.MetaM Unit := do
  _ <- (1 : Nat)
  pure ()

def f6 : Lean.MetaM Unit := do
  _ <- [1].mapM
  pure ()

def f7 : Lean.MetaM Unit := do
  _ <- sorry
  pure ()

def f8 : Lean.MetaM Unit := do
  let _ <- bad
  pure ()

def f9 : Lean.MetaM Unit := do
  let x <- bad
  pure ()

def f10 : Lean.MetaM Unit := do
  let x : bad <- pure 1
  pure ()

def f11 : Lean.MetaM Unit := do
  let mut x <- bad
  x := 1
  pure ()

def f12 : Lean.MetaM Unit := do
  let (a, b) <- bad
  pure ()

def f13 : Lean.MetaM Unit := do
  let (a, b) : Nat × Nat <- bad
  pure ()

def f14 : Lean.MetaM Unit := do
  let ⟨a, b⟩ <- pure (bad, 1)
  pure ()

def f15 : Lean.MetaM Unit := do
  let bad a <- pure 1
  pure ()

def f16 : Lean.MetaM Unit := do
  let mut (a, b) <- bad
  a := b
  pure ()

def f17 : Lean.MetaM Unit := do
  let some a <- bad | return
  pure ()

def f18 : Lean.MetaM Unit := do
  let some a <- pure (some 1) | bad
  pure ()

def f19 : Lean.MetaM Unit := do
  let some a <- pure (some 1) | return
    bad
  pure ()

def f20 : Lean.MetaM Unit := do
  let #[a, b] <- bad | return
  pure ()

def f21 : Lean.MetaM Unit := do
  let mut some a <- bad | return
  pure ()

def f22 : Lean.MetaM Unit := do
  let x := bad
  pure ()

def f23 : Lean.MetaM Unit := do
  let x : bad := 1
  pure ()

def f24 : Lean.MetaM Unit := do
  let x (n : bad) := 1
  pure ()

def f25 : Lean.MetaM Unit := do
  let mut x := bad
  x := 2
  pure ()

def f26 : Lean.MetaM Unit := do
  let (a, b) := bad
  pure ()

def f27 : Lean.MetaM Unit := do
  let bad a := 1
  pure ()

def f28 : Lean.MetaM Unit := do
  let mut (a, b) := bad
  b := a
  pure ()

def f29 : Lean.MetaM Unit := do
  let f | 0 => bad | _ => 1
  pure ()

def f30 : Lean.MetaM Unit := do
  let some a := bad | return
  pure ()

def f31 : Lean.MetaM Unit := do
  let some a := some 1 | bad
  pure ()

def f32 : Lean.MetaM Unit := do
  let mut some a := bad | return
  pure ()

def f33 : Lean.MetaM Unit := do
  let (eq := h) x := bad
  pure ()

def f34 : Lean.MetaM Unit := do
  let (zeta := bad) x := 1
  pure ()

def f35 : Lean.MetaM Unit := do
  have x := bad
  pure ()

def f36 : Lean.MetaM Unit := do
  have x : bad := 1
  pure ()

def f37 : Lean.MetaM Unit := do
  have (a, b) := bad
  pure ()

def f38 : Lean.MetaM Unit := do
  have : 1 = 2 := bad
  pure ()

def f39 : Lean.MetaM Unit := do
  let rec x := bad
  pure ()

def f40 : Lean.MetaM Unit := do
  let rec f (n : bad) : Nat := 1
  pure ()

def f41 : Lean.MetaM Unit := do
  let_expr Eq a b c := bad | return
  pure ()

def f42 : Lean.MetaM Unit := do
  let_expr Eq a b c := e | bad
  pure ()

def f43 : Lean.MetaM Unit := do
  let_expr Eq a b c <- bad | return
  pure ()

def f44 : Lean.MetaM Unit := do
  let mut x := 1
  x := bad
  pure ()

def f45 : Lean.MetaM Unit := do
  let mut x := 1
  x <- bad
  pure ()

def f46 : Lean.MetaM Unit := do
  let mut x := 1
  x : bad := 2
  pure ()

def f47 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 1
  (x, y) := bad
  pure ()

def f48 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 2
  (x, y) <- bad
  pure ()

def f49 : Lean.MetaM Unit := do
  let mut x := 1
  let mut y := 2
  (x, _) <- bad
  y := x
  pure ()

def f50 : Lean.MetaM Unit := do
  bad := 1
  pure ()

def f51 : Lean.MetaM Unit := do
  bad <- pure 1
  pure ()

def f52 : Lean.MetaM Unit := do
  (bad, _) := (1, 2)
  pure ()

def f53 : Lean.MetaM Unit := do
  (bad, _) <- pure (1, 2)
  pure ()

def f54 : Lean.MetaM Unit := do
  if bad then pure () else pure ()
  pure ()

def f55 : Lean.MetaM Unit := do
  if true then bad else pure ()
  pure ()

def f56 : Lean.MetaM Unit := do
  if true then pure () else bad
  pure ()

def f57 : Lean.MetaM Unit := do
  if h : bad then pure ()
  pure ()

def f58 : Lean.MetaM Unit := do
  if (<- bad) then pure ()
  pure ()

def f59 : Lean.MetaM Unit := do
  if true then pure () else if bad then pure ()
  pure ()

def f60 : Lean.MetaM Unit := do
  if let some x := bad then pure ()
  pure ()

def f61 : Lean.MetaM Unit := do
  if let some x := some 1 then bad
  pure ()

def f62 : Lean.MetaM Unit := do
  if let some x <- bad then pure ()
  pure ()

def f63 : Lean.MetaM Unit := do
  if let some x <- pure (some 1) then bad x
  pure ()

def f64 : Lean.MetaM Unit := do
  if let bad x := 1 then pure ()
  pure ()

def f65 : Lean.MetaM Unit := do
  unless bad do pure ()
  pure ()

def f66 : Lean.MetaM Unit := do
  unless true do bad
  pure ()

def f67 : Lean.MetaM Unit := do
  match bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f68 : Lean.MetaM Unit := do
  match 1 with
  | 1 => bad
  | _ => pure ()
  pure ()

def f69 : Lean.MetaM Unit := do
  match 1 with
  | bad x => pure ()
  | _ => pure ()
  pure ()

def f70 : Lean.MetaM Unit := do
  match 1, bad with
  | 1, 2 => pure ()
  | _, _ => pure ()
  pure ()

def f71 : Lean.MetaM Unit := do
  match <- bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f72 : Lean.MetaM Unit := do
  match h : bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f73 : Lean.MetaM Unit := do
  match (some 1) with
  | some x y => pure ()
  | none => pure ()
  pure ()

def f74 : Lean.MetaM Unit := do
  match (dependent := true) bad with
  | 1 => pure ()
  | _ => pure ()
  pure ()

def f75 : Lean.MetaM Unit := do
  match (dependent := true) 1 with
  | 1 => bad
  | _ => pure ()
  pure ()

def f76 : Lean.MetaM Unit := do
  match (motive := bad) 1 with
  | _ => pure ()
  pure ()

def f77 : Lean.MetaM Unit := do
  match bad with
  | `($x + $y) => pure ()
  | _ => pure ()
  pure ()

def f78 : Lean.MetaM Unit := do
  match s with
  | `($x + $y) => bad
  | _ => pure ()
  pure ()

def f79 : Lean.MetaM Unit := do
  match_expr bad with
  | Eq a b c => pure ()
  | _ => pure ()
  pure ()

def f80 : Lean.MetaM Unit := do
  match_expr e with
  | Eq a b c => bad
  | _ => pure ()
  pure ()

def f81 : Lean.MetaM Unit := do
  match_expr e with
  | Eq a b c => pure ()
  | _ => bad
  pure ()

def f82 : Lean.MetaM Unit := do
  match_expr (meta := false) e with
  | Eq a b c => bad
  | _ => pure ()
  pure ()

def f83 : Lean.MetaM Unit := do
  for x in bad do pure ()
  pure ()

def f84 : Lean.MetaM Unit := do
  for x in [1] do bad
  pure ()

def f85 : Lean.MetaM Unit := do
  for x in [1] do
    _ <- bad
  pure ()

def f86 : Lean.MetaM Unit := do
  for (a, b) in bad do pure ()
  pure ()

def f87 : Lean.MetaM Unit := do
  for bad x in [1] do pure ()
  pure ()

def f88 : Lean.MetaM Unit := do
  for h : x in bad do pure ()
  pure ()

def f89 : Lean.MetaM Unit := do
  for h : x in [1] do bad
  pure ()

def f90 : Lean.MetaM Unit := do
  for x in [1], y in bad do pure ()
  pure ()

def f91 : Lean.MetaM Unit := do
  for x in [1], y in [2] do bad
  pure ()

def f92 : Lean.MetaM Unit := do
  let mut x := 1
  for y in [1] do
    x := bad
  pure ()

def f93 : Lean.MetaM Unit := do
  let mut x := 1
  for y in [1] do
    if x = 1 then return bad
    x := y
  pure ()

def f94 : Lean.MetaM Unit := do
  while bad do pure ()
  pure ()

def f95 : Lean.MetaM Unit := do
  while true do bad
  pure ()

def f96 : Lean.MetaM Unit := do
  while let some x := bad do pure ()
  pure ()

def f97 : Lean.MetaM Unit := do
  while h : bad do pure ()
  pure ()

def f98 : Lean.MetaM Unit := do
  repeat bad
  pure ()

def f99 : Lean.MetaM Unit := do
  repeat
    _ <- bad
  pure ()

def f100 : Lean.MetaM Unit := do
  repeat
    bad
  until true
  pure ()

def f101 : Lean.MetaM Unit := do
  repeat
    pure ()
  until bad
  pure ()

def f102 : Lean.MetaM Unit := do
  try bad catch _ => pure ()
  pure ()

def f103 : Lean.MetaM Unit := do
  try pure () catch _ => bad
  pure ()

def f104 : Lean.MetaM Unit := do
  try pure () catch e : bad => pure ()
  pure ()

def f105 : Lean.MetaM Unit := do
  try pure () catch
    | bad x => pure ()
  pure ()

def f106 : Lean.MetaM Unit := do
  try pure () finally bad
  pure ()

def f107 : Lean.MetaM Unit := do
  try bad finally pure ()
  pure ()

def f108 : Lean.MetaM Unit := do
  let mut x := 1
  try x := bad catch _ => x := 2
  pure ()

def f109 : Lean.MetaM Unit := do
  return bad
  pure ()

def f110 : Lean.MetaM Unit := do
  return (<- bad)
  pure ()

def f111 : Lean.MetaM Unit := do
  if true then return bad
  pure ()

def f112 : Lean.MetaM Unit := do
  break
  pure ()

def f113 : Lean.MetaM Unit := do
  continue
  pure ()

def f114 : Lean.MetaM Unit := do
  IO.println (<- bad)
  pure ()

def f115 : Lean.MetaM Unit := do
  IO.println (<- pure bad)
  pure ()

def f116 : Lean.MetaM Unit := do
  IO.println s!"{<- bad} {bad}"
  pure ()

def f117 : Lean.MetaM Unit := do
  let x := 1 + (<- bad)
  pure ()

def f118 : Lean.MetaM Unit := do
  dbg_trace bad
  pure ()

def f119 : Lean.MetaM Unit := do
  dbg_trace "{bad}"
  pure ()

def f120 : Lean.MetaM Unit := do
  assert! bad
  pure ()

def f121 : Lean.MetaM Unit := do
  debug_assert! bad
  pure ()

def f122 : Lean.MetaM Unit := do
  assert bad
  pure ()

def f123 : Lean.MetaM Unit := do
  let f := fun x => do
    _ <- bad
  f 1
  pure ()

def f124 : Lean.MetaM Unit := do
  erased x := bad
  pure ()

def f125 : Lean.MetaM Unit := do
  erased x <- bad
  pure ()

def last : StateT Nat (Except String) Nat := do
  let (a, b) <- bad
  return a

example := do
  _ <- bad
  return 1

example : Nat := Id.run do
  let (a, b) <- bad
  return a

instance : Inhabited (IO Nat) where
  default := do
    let some a <- bad | return 1
    return a

#eval show IO Unit from do
  _ <- bad

theorem t : (do let (a, b) <- bad; some a) = some 1 := by
  exact do
    _ <- bad
