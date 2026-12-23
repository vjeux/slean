macro "asks " f:ident c:str : command => `(@[extern $c:str] opaque $f (a : UInt32) : UInt32)
macro "answers " f:ident c:ident : command => `(@[export $c:ident] def $f (a : UInt32) : UInt32 := a + 9)
