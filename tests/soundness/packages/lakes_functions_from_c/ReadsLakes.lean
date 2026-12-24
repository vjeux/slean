module
public import Lean
public import Lake
public section

@[extern "with_c_add"] opaque addToo (a b : UInt32) : UInt32

/-! Read by this library's initializer, and set by Lake's: stock Lean has loaded Lake's library before it. -/
initialize packagesName : Lean.Name ← pure Lake.packageAttr.attr.name
