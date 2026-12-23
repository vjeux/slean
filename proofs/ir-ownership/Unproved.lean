import IrOwnership

open IrOwnership in
/-- `irownership FILE...`: the verdict on every function of the dumps, and the totals. -/
def main (args : List String) : IO UInt32 := do
  let mut fns : Array Fn := #[]
  let mut bad := 0
  let mut claims : Std.HashMap String Claims := {}
  let verbose := args.contains "-v"
  for f in args.filter (· != "-v") do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let line ← h.getLine
      if line.isEmpty then break
      let line := (line.dropEndWhile (· == '\n')).toString
      -- (what slean's own checker says of the function before: `Tie.lean`)
      if line.startsWith "own " then continue
      let toks := line.splitOn " "
      if toks.head? == some "claim" then
        match pClaims.run toks with
        | .ok ((n, c), _) => claims := claims.insert n c
        | .error e => bad := bad + 1; IO.println s!"UNREADABLE {e}: {(line.take 80)}"
        continue
      match pFn.run toks with
      | .ok (fn, _) =>
        if wFn fn != toks then
          bad := bad + 1
          IO.println s!"MISREAD {fn.name}"
        else fns := fns.push fn
      | .error e => bad := bad + 1; IO.println s!"UNREADABLE {e}: {(line.take 80)}"
  let all := claims
  fns := fns.map fun fn => { fn with claims := (fn.name :: fn.callees.map (·.1)).filterMap fun n => all[n]?.map ((n, ·)) }
  -- a function compiled twice the same way is checked once
  let mut seen : Std.HashSet String := {}
  let mut todo : Array (Fn × List Nat) := #[]
  for fn in fns do
    let key := " ".intercalate (wFn fn)
    unless seen.contains key do
      seen := seen.insert key
      todo := todo.push (fn, [])
  let mut byName : Std.HashMap String (List Fn) := {}
  for (fn, _) in todo do byName := byName.insert fn.name (fn :: byName.getD fn.name [])
  -- `f._boxed` takes what `f` does, boxed
  let names := byName
  todo := todo.map fun (fn, kept) =>
    match (fn.name.dropSuffix? "._boxed").bind fun n => (names[n.toString]?).bind List.head? with
    | some g => ({ fn with erased := g.params.zipIdx.filterMap fun (q, k) =>
        if q.ty == "◾" || q.ty == "void" then some k else none }, kept)
    | none => (fn, kept)
  let mut asked : Std.HashSet (String × Nat) := {}
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  let mut reasons : Std.HashMap String Nat := {}
  let mut i := 0
  while i < todo.size do
    let (fn, kept) := todo[i]!
    i := i + 1
    let (v, l) := check fn kept
    for g in l.sameReturn.eraseDups do
      unless (byName.getD g []).any fun h => h.registers == fn.registers do
        counts := counts.insert "ends in a function that returns otherwise" ((counts.getD "ends in a function that returns otherwise" (0, 0)).1 + 1, 0)
        IO.println s!"NO {fn.path} {fn.name}: it returns in registers, and ends in {g}, which does not the same way"
    for (g, k) in l.noEscape do
      unless asked.contains (g, k) do
        asked := asked.insert (g, k)
        match byName.get? g with
        | some gs => for g in gs do todo := todo.push (g, [k])
        | none =>
          counts := counts.insert "unknown callee keeps?" ((counts.getD "unknown callee keeps?" (0,0)).1 + 1, 0)
          IO.println s!"NO {fn.path} {fn.name}: an object of this frame is passed to {g}, whose code is not here"
    let n := sizeBody fn.body
    let tag := match v with | .yes [] => "yes" | .yes _ => "yes, leaks" | .no _ => "no" | .unsupported _ => "unsupported"
    let key := fn.path ++ " " ++ tag
    let (a, b) := counts.getD key (0, 0)
    counts := counts.insert key (a + 1, b + n)
    match v with
    | .yes ls => if verbose && !ls.isEmpty then IO.println s!"LEAKS {fn.path} {fn.name}: {ls.eraseDups}"
    | .no w =>
      IO.println s!"NO {fn.path} {fn.name}{if kept.isEmpty then "" else s!" (argument {kept} of a caller's frame)"}: {w}"
    | .unsupported w =>
      reasons := reasons.insert w (reasons.getD w 0 + 1)
      if verbose then IO.println s!"UNSUPPORTED {fn.path} {fn.name}: {w}"
  IO.println s!"{fns.size} functions read, {bad} not; {todo.size} checks"
  for (k, (a, b)) in counts.toList.mergeSort (fun x y => x.1 ≤ y.1) do IO.println s!"  {k}: {a} functions, {b} lines of IR"
  for (k, a) in (reasons.toList.mergeSort (fun x y => x.2 ≥ y.2)).take 15 do IO.println s!"  unsupported {a}: {k}"
  return if bad > 0 then 1 else 0
