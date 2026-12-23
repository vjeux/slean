@[export same_hello] def Same.impl (_ : Unit) := "the library's own"
@[extern "same_hello"] opaque Same.get : Unit → String
def Same.hello := Same.get ()
