import Lean.Server.References
/-!
What Lean's `combineIdents` makes of lists of pairs of identifiers, for the test of `server/references/classes.rs`: each line of the input is a list
of pairs `a b`, an identifier being `c12` or `v3`; each line of the output says what each identifier of the list becomes, or `-`.
The three functions are `combineIdents`' own (they are local to it), word for word.
-/
open Lean Lsp Server

def findCanonicalRepresentative (idMap : Std.HashMap RefIdent RefIdent) (id : RefIdent) : RefIdent := Id.run do
  let mut canonicalRepresentative := id
  while h : idMap.contains canonicalRepresentative do
    canonicalRepresentative := idMap[canonicalRepresentative]
  return canonicalRepresentative

def insertIdMap (idMap : Std.HashMap RefIdent RefIdent) (id baseId : RefIdent) : Std.HashMap RefIdent RefIdent :=
  let id := findCanonicalRepresentative idMap id
  let baseId := findCanonicalRepresentative idMap baseId
  if baseId != id then idMap.insert id baseId else idMap

def useConstRepresentatives (idMap : Std.HashMap RefIdent RefIdent) : Std.HashMap RefIdent RefIdent := Id.run do
  let insertIntoClass classesById id :=
    let representative := findCanonicalRepresentative idMap id
    let «class»     := classesById.getD representative ∅
    let classesById := classesById.erase representative -- make `«class»` referentially unique
    let «class»     := «class».insert id
    classesById.insert representative «class»

  -- collect equivalence classes
  let mut classesById : Std.HashMap RefIdent (Std.HashSet RefIdent) := ∅
  for ⟨id, baseId⟩ in idMap do
    classesById := insertIntoClass classesById id
    classesById := insertIntoClass classesById baseId

  let mut r := ∅
  for ⟨currentRepresentative, «class»⟩ in classesById do
    -- find best representative (ideally a const if available)
    let mut bestRepresentative := currentRepresentative
    for id in «class» do
      bestRepresentative :=
        match bestRepresentative, id with
        | .fvar ma a,  .fvar ..  => .fvar ma a
        | .fvar ..,  .const mb b => .const mb b
        | .const ma a, .fvar ..  => .const ma a
        | .const ma a, .const .. => .const ma a

    -- compress `idMap` so that all identifiers in a class point to the best representative
    for id in «class» do
      if id != bestRepresentative then
        r := r.insert id bestRepresentative
  return r

def ident (s : String) : RefIdent := if s.startsWith "c" then .const "M" s else .fvar "M" s

def main : IO Unit := do
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  for line in lines.dropLast do
    let ids := (line.splitOn " ").filter (· ≠ "")
    let mut m := ∅
    let mut rest := ids
    while rest.length ≥ 2 do
      m := insertIdMap m (ident rest[0]!) (ident rest[1]!)
      rest := rest.drop 2
    let r := useConstRepresentatives m
    let becomes (id : RefIdent) := if r.contains id then
        match findCanonicalRepresentative r id with | .const _ n | .fvar _ n => n
      else "-"
    IO.println (" ".intercalate (ids.map fun s => becomes (ident s)))
