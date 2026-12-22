module
public import Lib.M
public meta import Lib.M

public theorem librarys : (answer 5, answers 5, said 5) = (6, [6, 6, 11], "6") := by native_decide
#print axioms librarys
