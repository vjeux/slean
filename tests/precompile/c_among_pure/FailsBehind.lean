-- calls `low` of the module `Low` by its name in C, `lp_c__among__pure_low`, and gets the function that
import Behind
import CallsLow
import Plain
#eval (viaLow 1, viaBehind 1, plain 1)
