/-!
spec 002 FR42: `pp.privateNames` is on where `pp.all` is, unless it's set itself. What `#print` calls a private declaration goes by it in
the header as in the terms.
-/
private def hidden (n : Nat) : Nat := n
private theorem hidden_eq (n : Nat) : hidden n = n := rfl
private inductive Hidden where | one | two (n : Nat)
private structure Fields where
  field : Nat

#print hidden
#print hidden_eq
#print Hidden
#print Fields
#print sig hidden
#print axioms hidden_eq

section
set_option pp.all true
#print hidden
#print hidden_eq
#print Hidden
#print Hidden.rec
#print Fields
#print sig hidden
#check hidden
#check (hidden 1)
set_option pp.privateNames false
#print hidden
#print Hidden
#check hidden
end

section
set_option pp.fullNames true
#print hidden
set_option pp.privateNames true
#print hidden
#print Fields
#check hidden
end
