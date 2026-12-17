// Tier-2 glue lean-types calls (SAFETY.md), hand-maintained.
//! Globals of compiled Lean that lean-types reads.

lean_obj::global! {
    /// `Lean.interruptExceptionId` (an `InternalExceptionId`, represented by its index).
    pub static INTERRUPT_EXCEPTION_ID: lean_obj::Obj = "l_Lean_interruptExceptionId";
    /// `Lean.LocalContext.empty`.
    pub static LOCAL_CONTEXT_EMPTY: lean_obj::Obj = "l_Lean_LocalContext_empty";
    /// `Lean.eagerReflBoolTrue` (an `Expr`).
    pub static EAGER_REFL_BOOL_TRUE: lean_obj::Obj = "l_Lean_eagerReflBoolTrue";
}
