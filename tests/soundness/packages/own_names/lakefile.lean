import Lake
open Lake DSL

/-! `Own` imports neither the module of Lean's that declares `Nat.xor` nor those of the other functions it
names, so that it may declare its own under these names. A compiler that knows Lean's functions by their
names takes these for them. The `Checks` run its functions from a library (`dynlibs`), `CheckHot`
often enough to have them compiled just in time. -/

package own_names

@[default_target]
lean_lib Own

lean_lib Checks where
  roots := #[`CheckRight, `CheckWrong]
  dynlibs := #[`+Own:dynlib]

lean_lib Hot where
  roots := #[`CheckHot]
