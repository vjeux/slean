//! Port of `Lean.Compiler.IR` (`src/Lean/Compiler/IR.lean`): the IR pipeline's entry point. The
//! trace classes' registrations stay Lean's.

use crate::compiler_ir::compiler::ir::checker::check_decls;
use crate::compiler_ir::compiler::ir::compiler_m::{add_decls, log_decls};
use crate::compiler_ir::compiler::ir::meta::infer_meta;
use crate::compiler_ir::compiler::ir::sorry::update_sorry_dep;
use lean_obj::LArray;
use lean_types::lean::compiler::ir::basic::Decl;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

crate::static_name! {
    INIT = "init";
    RESULT = "result";
}

/// `Lean.IR.compile`: checks the IR of `decls`, records their `sorry` dependencies, adds them to
/// the environment and infers their `meta` closure.
#[lean_obj::lean_export("Lean.IR.compile", boxed)]
pub fn compile(m: &mut CoreM<'_>, decls: LArray<Decl>) -> Result<LArray<Decl>, Exception> {
    log_decls(m, INIT.get().clone(), decls.clone())?;
    check_decls(m, decls.clone())?;
    let decls = update_sorry_dep(m, decls)?;
    log_decls(m, RESULT.get().clone(), decls.clone())?;
    add_decls(m, &decls)?;
    infer_meta(m, &decls)?;
    Ok(decls)
}

crate::static_name! {
    COMPILER_IR = "compiler.ir";
    COMPILER_IR_INIT = "compiler.ir.init";
    COMPILER_IR_RESULT = "compiler.ir.result";
}

/// `builtin_initialize registerTraceClass `compiler.ir; …`: its `initFn` (`ref := decl_name%`, the
/// `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.0.Lean.IR.initFn._@.Lean.Compiler.IR.640659120._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::compiler_ir::hygienic_private_name(
        &["Lean", "Compiler", "IR"],
        &["Lean", "IR", "initFn"],
        640659120,
        2,
    );
    crate::data::util::trace::register_trace_class(COMPILER_IR.get().clone(), false, r.clone())?;
    crate::data::util::trace::register_trace_class(
        COMPILER_IR_INIT.get().clone(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(COMPILER_IR_RESULT.get().clone(), true, r)
}
