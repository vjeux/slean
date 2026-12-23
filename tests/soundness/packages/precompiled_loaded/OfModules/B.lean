module
public import OfModules.A
private def mark : IO Unit := marks.modify ("B" :: ·)
initialize mark
private def hidden : List String := marksNow 32
@[noinline] public def marksAtB (_ : Unit) : List String := hidden
