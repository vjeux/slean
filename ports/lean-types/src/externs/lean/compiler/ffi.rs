lean_obj::import! {
    /// `_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinLinkerFlags`
    #[slot]
    pub fn get_builtin_linker_flags(link_static0: bool) -> lean_obj::LString = "lean_get_linker_flags";
    /// `_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancExtraFlags`
    #[slot]
    pub fn get_leanc_extra_flags(a0: lean_obj::Obj) -> lean_obj::LString = "lean_get_leanc_extra_flags";
    /// `_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`
    #[slot]
    pub fn get_builtin_internal_linker_flags(a0: lean_obj::Obj) -> lean_obj::LString = "lean_get_internal_linker_flags";
    /// `_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancInternalFlags`
    #[slot]
    pub fn get_leanc_internal_flags(a0: lean_obj::Obj) -> lean_obj::LString = "lean_get_leanc_internal_flags";
}
