module
import Of.Deep
/-! `deep` implements `byDeep`, and whoever imports this module doesn't have it. -/
@[implemented_by deep] public def byDeep (n : Nat) : Nat := n + 1000
