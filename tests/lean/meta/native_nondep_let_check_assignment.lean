/-! spec 027 FR20: the native `checkAssignment` narrows a metavariable's local context as Lean's
does, with `findLocalDeclDependsOn`'s `generalizeNondepLet := true`: a nondependent `let`'s value
is not a dependency. A `do` block's join point `__do_jp` is such a `let` whose value, the
continuation, mentions `run`. Here the default instance of `String.all`'s pattern
(`ForwardPattern (· : Char → Bool)`) is assigned to an instance metavariable abstracted over
`__do_jp`; erasing `__do_jp` with `run` made that fail, and the pattern's binder type stayed
unknown (subverso's `Highlighting/Code.lean`: "Invalid field notation: Type of x✝ is not known"
and "stuck at solving universe constraint 1 =?= imax ?u ?v"). -/
def emit (s : String) : StateM Nat Unit := modify (· + s.length)

def f (s : String) : StateM Nat Bool := do
  let run := s
  if !run.all (·.isWhitespace) then
    return false
  emit run
  return true

def g (strict : Bool) (runStart iter : String.Legacy.Iterator) : StateM Nat Bool := do
  let run := runStart.extract iter
  if strict && !run.all (·.isWhitespace) then
    return false
  emit run
  return true

#eval (f "  ").run 0
#eval (f "a b").run 0
