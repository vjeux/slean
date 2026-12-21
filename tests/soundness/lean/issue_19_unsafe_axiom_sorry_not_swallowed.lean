-- #19: unsafe-declaration rejection must never be swallowed when referenced type mentions sorryAx
def hide (_ : Prop) : Prop := False
unsafe axiom ax : hide (sorryAx Prop true)
theorem boom : False := ax
#print axioms boom
