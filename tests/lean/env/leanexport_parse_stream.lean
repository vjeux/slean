-- min-lean: 4.35.0 (`LeanExport` is new there)
import LeanExport.Parse
open Lean

/-!
`LeanExport.parseStream`, the reader of the lean4export format behind `leanchecker --from-export`
(spec 014 FR11: slean decodes each line with `slean-ndjson`, its one codec of the format, and builds
the constants Lean's reader builds): a small export's constants in order, and the errors for ids,
printed so the oracle compares them with the reference's.
-/

def hintsStr : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular h => s!"regular {h}"

def safetyStr : DefinitionSafety → String
  | .unsafe => "unsafe"
  | .safe => "safe"
  | .partial => "partial"

def describe : ConstantInfo → String
  | .axiomInfo v => s!"axiom {v.name} {v.levelParams} : {repr v.type} unsafe={v.isUnsafe}"
  | .defnInfo v =>
    s!"def {v.name} : {repr v.type} := {repr v.value} {hintsStr v.hints} {safetyStr v.safety} {v.all}"
  | .thmInfo v => s!"theorem {v.name} : {repr v.type} := {repr v.value} {v.all}"
  | .opaqueInfo v => s!"opaque {v.name} : {repr v.type} := {repr v.value} unsafe={v.isUnsafe} {v.all}"
  | .quotInfo v => s!"quot {v.name}"
  | .inductInfo v =>
    s!"inductive {v.name} {v.levelParams} : {repr v.type} params={v.numParams} indices={v.numIndices} all={v.all} ctors={v.ctors} nested={v.numNested} rec={v.isRec} unsafe={v.isUnsafe} reflexive={v.isReflexive}"
  | .ctorInfo v =>
    s!"constructor {v.name} : {repr v.type} of {v.induct} cidx={v.cidx} params={v.numParams} fields={v.numFields} unsafe={v.isUnsafe}"
  | .recInfo v =>
    s!"recursor {v.name} {v.levelParams} : {repr v.type} all={v.all} params={v.numParams} indices={v.numIndices} motives={v.numMotives} minors={v.numMinors} k={v.k} unsafe={v.isUnsafe} rules={v.rules.map fun r => (r.ctor, r.nfields, repr r.rhs)}"

/-- Reads `lines` (after a metadata line) with `LeanExport.parseStream` and prints the constants. -/
def readBack (label : String) (lines : List String) : IO Unit := do
  let (h, path) ← IO.FS.createTempFile
  h.putStr (String.intercalate "\n" ("{\"meta\":{}}" :: lines) ++ "\n")
  h.flush
  let r ← IO.FS.Handle.mk path .read
  try
    let env ← LeanExport.parseStream (IO.FS.Stream.ofHandle r)
    IO.println s!"{label}: {env.constOrder.size} constants"
    for n in env.constOrder do
      match env.constMap[n]? with
      | some c => IO.println (describe c)
      | none => IO.println s!"{n}: missing from the map"
  catch e =>
    IO.println s!"{label}: error: {e}"
  IO.FS.removeFile path

def names : List String := [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}",
  "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"u\"}}",
  "{\"in\":4,\"str\":{\"pre\":1,\"str\":\"mk\"}}",
  "{\"in\":5,\"str\":{\"pre\":1,\"str\":\"rec\"}}",
  "{\"in\":6,\"num\":{\"pre\":2,\"i\":3}}",
  "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"f\"}}",
  "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"g\"}}",
  "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"P\"}}",
  "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"p\"}}",
  "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"t\"}}"]

def levels : List String := [
  "{\"il\":1,\"succ\":0}",
  "{\"il\":2,\"param\":3}",
  "{\"il\":3,\"max\":[1,2]}",
  "{\"il\":4,\"imax\":[2,1]}"]

def exprs : List String := [
  "{\"ie\":0,\"sort\":1}",
  "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}",
  "{\"ie\":2,\"bvar\":0}",
  "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1}}",
  "{\"ie\":4,\"lam\":{\"binderInfo\":\"implicit\",\"body\":2,\"name\":6,\"type\":1}}",
  "{\"ie\":5,\"natVal\":\"18446744073709551616\"}",
  "{\"ie\":6,\"strVal\":\"h\\u00e9\\\"llo\"}",
  "{\"ie\":7,\"letE\":{\"body\":2,\"name\":2,\"nondep\":true,\"type\":1,\"value\":5}}",
  "{\"ie\":8,\"proj\":{\"idx\":0,\"struct\":2,\"typeName\":1}}",
  "{\"ie\":9,\"app\":{\"arg\":6,\"fn\":4}}",
  "{\"ie\":10,\"mdata\":{\"data\":{\"k\":{\"bool\":true}},\"expr\":9}}",
  "{\"ie\":11,\"sort\":0}",
  "{\"ie\":12,\"const\":{\"name\":9,\"us\":[]}}",
  "{\"ie\":13,\"const\":{\"name\":10,\"us\":[]}}",
  "{\"ie\":14,\"sort\":4}",
  "{\"ie\":15,\"const\":{\"name\":4,\"us\":[2,3]}}"]

def decls : List String := [
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}",
  "{\"def\":{\"all\":[7],\"hints\":{\"regular\":4294967297},\"levelParams\":[3],\"name\":7,\"safety\":\"partial\",\"type\":3,\"value\":10}}",
  "{\"opaque\":{\"all\":[8],\"levelParams\":[],\"name\":8,\"type\":3,\"value\":7}}",
  "{\"axiom\":{\"isUnsafe\":true,\"levelParams\":[],\"name\":9,\"type\":11}}",
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":10,\"type\":12}}",
  "{\"thm\":{\"all\":[11],\"levelParams\":[],\"name\":11,\"type\":12,\"value\":13}}",
  "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":4,\"numFields\":0,\"numParams\":0,\"type\":1}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":true,\"levelParams\":[3],\"name\":5,\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":4,\"nfields\":0,\"rhs\":8}],\"type\":14}],\"types\":[{\"all\":[1],\"ctors\":[4],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":15}]}}"]

-- Every kind of record; an opaque record without `isUnsafe` is safe.
#eval readBack "valid" (names ++ levels ++ exprs ++ decls.drop 1)

-- A number of a name of any size (2^64 and what is beside it), and what is no number.
def numbered (i : String) : List String := names.take 1 ++
  ["{\"in\":2,\"num\":{\"i\":" ++ i ++ ",\"pre\":1}}", "{\"ie\":0,\"sort\":0}",
   "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}"]
#eval for i in ["18446744073709551615", "18446744073709551616", "340282366920938463463374607431768211456"] do
  readBack i (numbered i)
#eval for i in ["-1", "1.5", "18446744073709551616.5", "01", "x"] do
  readBack i (numbered i)

-- The errors for ids.
#eval readBack "unknown name" ["{\"in\":1,\"str\":{\"pre\":9,\"str\":\"A\"}}"]
#eval readBack "unknown level" ["{\"il\":1,\"succ\":5}"]
#eval readBack "unknown expression" ["{\"ie\":0,\"app\":{\"arg\":0,\"fn\":3}}"]
#eval readBack "name bound twice" (names.take 1 ++ names.take 1)
#eval readBack "level bound twice" ["{\"il\":1,\"succ\":0}", "{\"il\":1,\"succ\":0}"]
#eval readBack "expression bound twice" ["{\"ie\":0,\"bvar\":0}", "{\"ie\":0,\"bvar\":1}"]
#eval readBack "declared twice" (names ++ levels ++ exprs ++ decls.take 1 ++ decls.take 1)
#eval readBack "an unknown name in a declaration"
  (names.take 1 ++ levels ++ exprs.take 1 ++ ["{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[3],\"name\":1,\"type\":0}}"])
-- Lean v4.36's reader needs `isReflexive` on an inductive type.
#eval readBack "no isReflexive" (names ++ levels ++ exprs ++
  ["{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"])
