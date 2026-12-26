/-!
spec 001 FR2: the name of an instance that `deriving instance` makes for a definition is one that nothing has yet. Lean's `hasDecl`
asks for the private declaration of a name and for the public one, so a private one of that name counts, too, and so do the numbers
that follow. In a namespace, the namespace counts twice.
-/

def A := Nat
private def instInhabitedA : Nat := 1
deriving instance Inhabited for A
#print instInhabitedA_1

def B := Nat
private def instInhabitedB : Nat := 1
private def instInhabitedB_1 : Nat := 1
def instInhabitedB_2 : Nat := 1
deriving instance Inhabited for B
#print instInhabitedB_3

namespace N
def C := Nat
private def instInhabitedC : Nat := 1
deriving instance Inhabited for C
end N
open N in
#synth Inhabited N.C

def D := Nat
deriving instance Inhabited for D
#print instInhabitedD
