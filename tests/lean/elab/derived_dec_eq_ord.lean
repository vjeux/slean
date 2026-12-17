import Lean
open Lean Lsp

/-! Derived `DecidableEq` and `Ord` instances (spec 002 FR17, phase 5): JsonNumber, Lsp's
DiagnosticSeverity / Position / Range / DiagnosticRelatedInformation, DeclarationRange. -/

def n1 : JsonNumber := ⟨5, 2⟩
def n2 : JsonNumber := ⟨5, 3⟩
#eval decide (n1 = n1)
#eval decide (n1 = n2)
#eval decide (n2 = ⟨5, 3⟩)

#eval compare DiagnosticSeverity.error DiagnosticSeverity.warning
#eval compare DiagnosticSeverity.hint DiagnosticSeverity.error
#eval compare DiagnosticSeverity.information DiagnosticSeverity.information

def p (l c : Nat) : Lsp.Position := ⟨l, c⟩
#eval compare (p 1 2) (p 1 3)
#eval compare (p 2 0) (p 1 9)
#eval compare (p 4 4) (p 4 4)

def r (a b c d : Nat) : Lsp.Range := ⟨p a b, p c d⟩
#eval compare (r 1 1 2 2) (r 1 1 2 3)
#eval compare (r 1 2 0 0) (r 1 1 9 9)

def loc (u : String) (x : Lsp.Range) : Lsp.Location := ⟨u, x⟩
def dri (u : String) (x : Lsp.Range) (m : String) : DiagnosticRelatedInformation := ⟨loc u x, m⟩
#eval compare (dri "a" (r 1 1 1 1) "m") (dri "b" (r 0 0 0 0) "m")
#eval compare (dri "a" (r 1 1 1 1) "m") (dri "a" (r 1 1 1 1) "n")
#eval compare (dri "é" (r 1 1 1 1) "m") (dri "z" (r 1 1 1 1) "m")
#eval compare (dri "a" (r 1 1 1 1) "m") (dri "a" (r 1 1 1 1) "m")

def dr (a b : Nat) : DeclarationRange := ⟨⟨a, b⟩, b, ⟨a + 1, 0⟩, 0⟩
#eval decide (dr 1 2 = dr 1 2)
#eval decide (dr 1 2 = dr 1 3)
