-- cannot compile a call of `byDeep`: its module `Of.Implemented` says that its function `deep` implements it, and this file declares another one. Rename one of the two.
module
meta import Of.Implemented
public meta def deep (n : Nat) : Nat := n + 1
#eval byDeep 1
