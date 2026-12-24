-- cannot compile a call of `byDeep`: its module `Of.Implemented` says that its function `deep` implements it, and this file declares another one. Rename one of the two.
module
import Of.Implemented
public def deep (n : Nat) : Nat := n + 1
public def calls (n : Nat) : Nat := byDeep n
