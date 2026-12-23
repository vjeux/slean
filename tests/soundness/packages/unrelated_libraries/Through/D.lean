module
import all Through.C
public meta import Through.C
/-- And this one through `import all` and `meta import`. -/
@[noinline] public def viaAll (n : Nat) : Nat := ofC n
@[noinline] public meta def viaMeta (n : Nat) : List Nat := viaInline n
