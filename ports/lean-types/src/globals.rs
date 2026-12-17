//! Globals of compiled Lean, read through lean-glue.

/// `Lean.interruptExceptionId`'s index (`InternalExceptionId.idx`), registered at initialization.
pub fn interrupt_exception_id() -> usize {
    lean_glue::globals::INTERRUPT_EXCEPTION_ID
        .get()
        .unbox()
        .expect("interruptExceptionId is a small index")
}
