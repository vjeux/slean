import Lean
/-! spec 002 FR45, spec 010 FR84: names with a string that is no text, which a false proof makes. Each is another name than the
one that it reads like, in every table, and has stock Lean's hash, order and text. -/
open Lean Meta Elab
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def odd : List (List UInt8) :=
  [[0xff, 110, 100], [97, 0xff], [0xe2, 0x9c, 0x9d, 0xff, 97], [95, 104, 121, 103, 0x80], [32, 0xff], [0xff, 46, 98], [35, 0xff]]
def names : List Name := odd.map fun l => .str .anonymous (raw l)
def below : List Name := odd.map fun l => .str (.str .anonymous "x") (raw l)
def above : List Name := odd.map fun l => .str (.str .anonymous (raw l)) "x"
def alike : List Name := ["And", "aA", "✝Aa", "_hygA", " A", "A.b", "#A"].map fun s => .str .anonymous s

#eval (names.zip alike).map fun (a, b) => (a == b, a == a, hash a == hash b)
#eval names.map hash
#eval (names.zip alike).map fun (a, b) => (a.quickLt b, b.quickLt a, a.lt b, b.lt a)
#eval names.map fun n => bytes (n.toString (escape := false))
#eval below.map fun n => bytes (n.toString (escape := false))
#eval above.map fun n => bytes (n.toString (escape := false))
#eval names.map fun n => (n.hasMacroScopes, n.isInternal, n.isInternalDetail, n.isInaccessibleUserName, n.isImplementationDetail)
#eval names.map fun n => bytes n.mangle
#eval (names ++ alike).foldl (fun s n => s.insert n) ({} : NameSet) |>.size
#eval (names ++ alike).foldl (fun m n => m.insert n 1) ({} : Std.HashMap Name Nat) |>.size
#eval (names ++ alike).foldl (fun m n => m.insert n) ({} : NameHashSet) |>.size
#eval names.map fun n => (n.getRoot == n, n.getPrefix == .anonymous, n.isAtomic, (n ++ n).components.length)
#eval below.map fun n => (n.replacePrefix `x `y == n, (`x).isPrefixOf n, n.isPrefixOf n)
#eval (below.zip alike).map fun (n, r) => ((n.replacePrefix `x .anonymous) == r, (`x ++ r).isPrefixOf n)
#eval names.map fun n => bytes (Name.escapePart n.getString! (force := true) |>.getD "none")
#eval names.map fun n => (privateToUserName (`_private.M ++ Name.num .anonymous 0 ++ n) == n)

/-! What asks the environment, slean's own tables among it. -/
def aA := 5
def And.x := 6
#eval show CoreM Unit from do
  for n in names ++ above do logInfo m!"{(← getEnv).contains n} {(← getEnv).isNamespace n} {((← getEnv).find? n).isSome}"
#eval show CoreM Unit from do
  for n in names ++ above do
    match (← getEnv).evalConst Nat (← getOptions) n with
    | .ok k => logInfo m!"{k}"
    | .error e => logInfo m!"{repr (bytes e)}"
#eval show CoreM Unit from do
  for n in names do logInfo m!"{(← getEnv).getModuleIdxFor? n |>.isSome}, {isReservedName (← getEnv) n}"

/-! The orders and the equality of terms with such names and with literals. -/
def terms : List Expr := names.map (mkConst ·) ++ alike.map (mkConst ·) ++ odd.map (mkStrLit <| raw ·)
#eval terms.map fun a => String.ofList (terms.map fun b => if a == b then '=' else if a.lt b then '<' else '>')
#eval terms.map fun a => String.ofList (terms.map fun b => if a.equal b then '=' else if a.quickLt b then '<' else '>')
#eval terms.map (·.hash)
