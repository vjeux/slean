-- cannot compile a call of `byDeep`: its module `Of.Implemented` says that its function `deep` implements it, and the one that this file has is of the module `Of.Other`. Rename one of the two.
module
meta import Of.Implemented
meta import Of.Other
#eval byDeep 1
