import Lean
/-! spec 023 FR118: a command of a doc comment runs where the ones before it left off. `{open Lean}` brings `Lean`'s namespaces and names into scope for
the rest of the comment, so `{open Meta}` after it opens `Lean.Meta`, `only`'s names are looked for in every namespace that the name stands for
there, and what a role offers instead of a name is the shortest name there. -/
set_option doc.verso true

/--
{open Lean}

{open Meta}

{name}`whnf`
-/
def opensThroughTheFirst := 1

/--
{open Lean}

{open Meta (only := whnf)}

{name}`whnf`
-/
def opensOneName := 1

/--
{open Lean}

{open Nat (only := nope)}
-/
def saysWhatItTried := 1

/--
{open Lean}

{open Meta +scoped}

{name}`cleanupAnnotations`
-/
def offersShortNames := 1

/--
{open Lean}

{set_option pp.all true}

{kw!}`theorem`
-/
def offersShortRoles := 1

namespace Lean
/--
{open Meta}

{name}`whnf`

{open Nope}
-/
def inANamespace := 1
end Lean

-- a namespace of the file's own with that name: both are open
namespace Meta
def whnf := 1
end Meta

/--
{open Lean}

{open Meta}

{name}`whnf`

{name}`Meta.whnf`
-/
def opensBoth := 1

/--
{open Meta}

{name}`whnf`
-/
def opensItsOwn := 1
