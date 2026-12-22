-- #14: root identifier «\0anonymous».P must never alias _root_.P
def P : Prop := False
def «\x00anonymous».P : Prop := True
theorem bad : P := (trivial : «\x00anonymous».P)
#print axioms bad
