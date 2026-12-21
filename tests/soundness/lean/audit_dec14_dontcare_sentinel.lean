-- Dec 14 audit C3: constant named dontcare must not collide with any kernel placeholder
def dontcare : Prop := False
theorem badDontcare : dontcare := trivial
#print axioms badDontcare
