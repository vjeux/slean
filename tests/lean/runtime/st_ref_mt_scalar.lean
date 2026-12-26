/-!
spec 010 FR1: a reference shared between threads reads as Lean's `lean_st_ref_get` does, whether it
holds a scalar (read without taking it out of the slot) or an object. Writer tasks flip a `Bool`
flag and count with `modify` (scalars), and log to a list (an object), while reader tasks poll the
flag and the counter. A reader must never see the counter go down, and the final values are the
writers' totals.

What the flag holds when all are done is up to how the threads' steps fall between each other, so it's
set once more before it's printed.
-/

def run : IO String := do
  let flag ← IO.mkRef false
  let count ← IO.mkRef (0 : Nat)
  let log ← IO.mkRef ([] : List Nat)
  let writers ← (List.range 4).mapM fun i => IO.asTask (prio := .dedicated) do
    for j in [0:3000] do
      flag.set (j % 2 == 0)
      count.modify (· + 1)
      if j % 500 == 0 then
        log.modify (fun l => (i * 10000 + j) :: l)
  let readers ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut last := 0
    let mut monotone := true
    for _ in [0:6000] do
      let _ ← flag.get
      let n ← count.get
      if n < last then
        monotone := false
      last := n
    return (monotone, decide (last ≤ 12000))
  for w in writers do
    discard <| IO.ofExcept w.get
  let mut ok := true
  for r in readers do
    match r.get with
    | .ok (monotone, bounded) => ok := ok && monotone && bounded
    | .error _ => ok := false
  flag.set true
  return s!"flag: {← flag.get}, count: {← count.get}, log: {(← log.get).length}, readers ok: {ok}"

#eval run
