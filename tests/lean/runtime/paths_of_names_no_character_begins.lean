/-! spec 036 FR5, spec 010 FR84: `System.FilePath` cuts a path with `String.extract`. In v4.33.1 that's still the runtime's function that takes nothing
from a place on where no character begins, and goes on to the end where the last place is one; from v4.34.1 on it takes the bytes between the two
as they are. Only `unsafe` code or a false proof makes a path whose name begins with such a byte. -/
unsafe def rawImpl (l : List UInt8) : String := String.fromUTF8 ⟨l.toArray⟩ lcProof
/-- The string of the bytes `l`. -/
@[implemented_by rawImpl, noinline] opaque raw (l : List UInt8) : String
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def path (l : List UInt8) : System.FilePath := ⟨raw l⟩
def some? (o : Option String) : String := match o with | some s => s!"some {bytes s}" | none => "none"

/-- What stands before a name (nothing, `/`, `a/`, `<FF>/`, `/<FF>/`, `/a//`), and names: `a.<FF>b`, `.<FF>`, `..<FF>`, `a<FF>.<FF>`, `a<FF>`, `<E2><82>a`. -/
def before : List (List UInt8) := [[], [0x2f], [0x61, 0x2f], [0xff, 0x2f], [0x2f, 0xff, 0x2f], [0x2f, 0x61, 0x2f, 0x2f]]
def names : List (List UInt8) := [[0x61, 0x2e, 0xff, 0x62], [0x2e, 0xff], [0x2e, 0x2e, 0xff], [0x61, 0xff, 0x2e, 0xff], [0x61, 0xff], [0xe2, 0x82, 0x61]]
/-- `<FF>a.b`, `<80>.<FF>`, `<FF>.`: names that begin with a byte that no character begins with. (`String.Slice.revFind?` doesn't come to an end where a
text begins so and it finds nothing, so each has a `.`, and something stands before it.) -/
def wrong : List (List UInt8) := [[0xff, 0x61, 0x2e, 0x62], [0x80, 0x2e, 0xff], [0xff, 0x2e]]

#eval do
  for l in before.flatMap (fun b => names.map (b ++ ·)) ++ before.tail.flatMap (fun b => wrong.map (b ++ ·)) do
    let p := path l
    IO.println s!"{l}: parent {some? (p.parent.map System.FilePath.toString)} name {some? p.fileName} stem {some? p.fileStem} \
      extension {some? p.extension} {bytes (p.withExtension "x").toString} {bytes (p.withExtension "").toString} \
      {bytes (p.addExtension "x").toString} {bytes (p.addExtension "").toString} {bytes (p.withFileName "y").toString}"
