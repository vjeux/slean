import Main
import Own.Same
open Own

/-! Measurement only: proposes a reuse at each `del`, and counts what the proved checker accepts. -/

abbrev P := StateM (Nat × Nat × List Nat × Bool)  -- the site looked for, the sites passed, those kept, whether one was used

def mentionsA (x : Nat) : Arg → Bool | .var y => x == y | .erased => false
def mentionsE (x : Nat) : Expr → Bool
  | .ctor _ _ ys | .call _ ys | .pap _ ys => ys.any (mentionsA x)
  | .reuse y _ ys | .ap y ys => x == y || ys.any (mentionsA x)
  | .proj _ y | .elem y | .scalar y | .any y | .isShared y => x == y
  | .const _ | .leaf | .num _ => false

/-- `rest` after `del x` was taken away, the cell written by the first constructor of size `z` on each path; `del x` where there is none. -/
partial def fill (x z : Nat) (used : Bool) : List Instr → Term → StateM Nat (List Instr × Term)
  | .vdecl y o (.ctor k true ys) :: is, t =>
    if !used && k.2 == z then do modify (· + 1); return (.vdecl y o (.reuse x k ys) :: is, t)
    else do let (is, t) ← fill x z used is t; return (.vdecl y o (.ctor k true ys) :: is, t)
  | i :: is, t => do let (is, t) ← fill x z used is t; return (i :: is, t)
  | [], .case y as => do
    let as ← as.mapM fun
      | .ctor k r b => do let (is, t) ← fill x z used b.is b.tm; return Alt.ctor k r (.mk is t)
      | .default b => do let (is, t) ← fill x z used b.is b.tm; return Alt.default (.mk is t)
    return ([], .case y as)
  | [], .unreachable => return ([], .unreachable)
  | [], t => return ([.del x], t)

partial def sizes : List Instr → Term → List Nat
  | .vdecl _ _ (.ctor k true _) :: _, _ => [k.2]
  | _ :: is, t => sizes is t
  | [], .case _ as => (as.map fun | .ctor _ _ b | .default b => sizes b.is b.tm).flatten.eraseDups
  | [], _ => []

mutual
/-- The body with its `n`-th `del` turned into a reuse of size `z`; counts the `del`s, and those with a constructor after. -/
partial def goB (n z : Nat) (b : Body) : StateM (Nat × List (List Nat)) Body := do
  let (is, t) ← goI n z b.is b.tm; return .mk is t
partial def goI (n z : Nat) : List Instr → Term → StateM (Nat × List (List Nat)) (List Instr × Term)
  | .del x :: is, t => do
    let (k, l) ← get
    set (k + 1, sizes is t :: l)
    if k == n then return ((fill x z false is t).run 0).1
    let (is, t) ← goI n z is t; return (.del x :: is, t)
  | .jdecl j ps b :: is, t => do
    let b ← goB n z b; let (is, t) ← goI n z is t; return (.jdecl j ps b :: is, t)
  | i :: is, t => do let (is, t) ← goI n z is t; return (i :: is, t)
  | [], .case y as => do
    let as ← as.mapM fun | .ctor k r b => do return Alt.ctor k r (← goB n z b) | .default b => do return Alt.default (← goB n z b)
    return ([], .case y as)
  | [], t => return ([], t)
end

def why (fn : Fn) : String := match explore fn with
  | .ok c => match certified fn c with | .ok _ => "yes" | .error e => "certificate: " ++ e
  | .error e => (e.splitOn "x_").map (fun p => (p.dropWhile Char.isDigit).toString) |> String.intercalate "x"
def ok (fn : Fn) : Bool := match explore fn with | .ok c => (certified fn c).isOk | _ => false

/-- Copies of `b` with one instruction dropped, doubled, or its first two variables swapped. -/
partial def damaged (b : Body) : List Body := (go b.is b.tm).map fun (is, t) => .mk is t where
  go : List Instr → Term → List (List Instr × Term)
    | i :: is, t =>
      let rest := (go is t).map fun (is, t) => (i :: is, t)
      let here := match i with
        | .jdecl j ps b => (damaged b).map fun b => (Instr.jdecl j ps b :: is, t)
        | .vdecl x o (.ctor k r (y :: z :: ys)) => if y == z then [] else [(.vdecl x o (.ctor k r (z :: y :: ys)) :: is, t)]
        | .vdecl x o (.reuse w k (y :: z :: ys)) => (if y == z then [] else [(.vdecl x o (.reuse w k (z :: y :: ys)) :: is, t)]) ++
            [(.vdecl x o (.ctor k true (y :: z :: ys)) :: is, t)]
        | .vdecl .. => []
        | i => [(is, t), (i :: i :: is, t)]
      here ++ rest
    | [], .case y as => (goA as).map fun as => ([], .case y as)
    | [], _ => []
  goA : List Alt → List (List Alt)
    | [] => []
    | .ctor k r b :: as => (damaged b).map (fun b => .ctor k r b :: as) ++ (goA as).map (.ctor k r b :: ·)
    | .default b :: as => (damaged b).map (fun b => .default b :: as) ++ (goA as).map (.default b :: ·)

/-- A layout of as many bytes, one object fewer and one `USize` more. -/
def other (k : Kind) : Kind := (k.1, k.2 - 2 ^ 32 + 2 ^ 16)

mutual
/-- `b` with its `n`-th new object, a reuse, made anew after freeing the cell twice: accepted only where
there never is a cell. -/
partial def twiceB (n : Nat) (b : Body) : StateM Nat Body := do
  let (is, t) ← twiceI n b.is b.tm; return .mk is t
partial def twiceI (n : Nat) : List Instr → Term → StateM Nat (List Instr × Term)
  | i :: is, t => do
    let i ← match i with
      | .vdecl _ _ (.ctor _ true _) => do modify (· + 1); pure [i]
      | .vdecl x o (.reuse y k ys) => do
        let m ← get; set (m + 1)
        pure (if m == n then [.del y, .del y, .vdecl x o (.ctor k true ys)] else [i])
      | .jdecl j ps b => return ← do let b ← twiceB n b; let (is, t) ← twiceI n is t; return (.jdecl j ps b :: is, t)
      | i => pure [i]
    let (is, t) ← twiceI n is t; return (i ++ is, t)
  | [], .case y as => do
    let as ← as.mapM fun | .ctor k r b => do return Alt.ctor k r (← twiceB n b) | .default b => do return Alt.default (← twiceB n b)
    return ([], .case y as)
  | [], t => return ([], t)
end

mutual
/-- `b` with the constructor of its `n`-th new object laid out otherwise; the state: the number met, and
whether that one was a reuse. -/
partial def relayB (n : Nat) (b : Body) : StateM (Nat × Bool) Body := do
  let (is, t) ← relayI n b.is b.tm; return .mk is t
partial def relayI (n : Nat) : List Instr → Term → StateM (Nat × Bool) (List Instr × Term)
  | i :: is, t => do
    let i ← match i with
      | .vdecl x o (.ctor k true ys) => do
        let (m, u) ← get; set (m + 1, u)
        pure (if m == n then .vdecl x o (.ctor (other k) true ys) else i)
      | .vdecl x o (.reuse y k ys) => do
        let (m, u) ← get; set (m + 1, u || m == n)
        pure (if m == n then .vdecl x o (.reuse y (other k) ys) else i)
      | .jdecl j ps b => return ← do let b ← relayB n b; let (is, t) ← relayI n is t; return (.jdecl j ps b :: is, t)
      | i => pure i
    let (is, t) ← relayI n is t; return (i :: is, t)
  | [], .case y as => do
    let as ← as.mapM fun | .ctor k r b => do return Alt.ctor k r (← relayB n b) | .default b => do return Alt.default (← relayB n b)
    return ([], .case y as)
  | [], t => return ([], t)
end

def rate (f : String) : IO Unit := do
  let h ← IO.FS.Handle.mk f .read
  let mut fns := 0; let mut withDel := 0; let mut dels := 0; let mut cand := 0; let mut yes := 0; let mut changed := 0; let mut noList : List String := []; let mut reasons : Std.HashMap String Nat := {}
  let mut same := 0; let mut bad := 0; let mut slipO := 0; let mut slipM := 0; let mut slipB := 0
  let mut lay := 0; let mut layO := 0; let mut layM := 0; let mut none_ := 0; let mut hole := 0
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    let .ok (g, _) := IrOwnership.pFn.run ((l.dropEndWhile (· == '\n')).toString.splitOn " ") | continue
    if !g.stack.isEmpty || g.registers.isSome || g.claims.length > 0 then continue
    let some fn := Dump.fn g | continue
    fns := fns + 1
    let (_, (n, ss)) := (goB 1000000 0 fn.body).run (0, [])
    if n == 0 then continue
    if !ok fn then continue
    withDel := withDel + 1; dels := dels + n
    let mut cur := fn; let mut any := false
    -- from the last: turning one away leaves those before it numbered as they were
    for (s, i) in ss.zipIdx do
      let k := n - 1 - i
      if s.isEmpty then continue
      cand := cand + 1
      let mut done := false; let mut r := ""
      for z in s do
        if done then break
        let fn' := { cur with body := ((goB k z cur.body).run (0, [])).1 }
        if ok fn' then cur := fn'; done := true else r := why fn'
      if done then yes := yes + 1; any := true else
        noList := g.name :: noList
        reasons := reasons.insert r (reasons.getD r 0 + 1)
    if any then
      changed := changed + 1
      if movedB [] fn.body cur.body then same := same + 1
      for i in List.range ((relayB 0 cur.body).run (0, false)).2.1 do
        let (new, (_, reuse)) := (relayB i cur.body).run (0, false)
        if !reuse then continue
        let old := ((relayB i fn.body).run (0, false)).1
        lay := lay + 1
        let never := ok { cur with body := ((twiceB i cur.body).run 0).1 }
        if never then none_ := none_ + 1
        if ok { cur with body := new } then layO := layO + 1; if !never then hole := hole + 1
        if movedB [] old new then layM := layM + 1
      for d in damaged cur.body do
        bad := bad + 1
        let o := ok { cur with body := d }
        let m := movedB [] fn.body d
        if o then slipO := slipO + 1
        if m then slipM := slipM + 1
        if o && m then slipB := slipB + 1
  IO.println s!"{f}: {fns} functions, {withDel} with a del; {dels} dels, {cand} followed by a constructor, {yes} accepted; {changed} functions changed"
  IO.println s!"   second check: yes to {same} of {changed}; of {bad} damaged copies, the first check alone lets {slipO} through, the second alone {slipM}, both {slipB}"
  IO.println s!"   {lay} copies with a cell of the same size and another layout, in the old code too: the first check lets {layO} through, the second {layM}; {none_} are where there never is a cell; let through elsewhere: {hole}"
  for (r, n) in reasons.toList do IO.println s!"   {n}\t{r}"
  IO.println s!"   refused, e.g. {noList.eraseDups.take 6}"

def mainRate (as : List String) : IO Unit := as.forM rate
