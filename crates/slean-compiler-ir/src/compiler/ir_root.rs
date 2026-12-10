//! Port of `Lean.Compiler.IR` (`src/Lean/Compiler/IR.lean`): the IR pipeline's entry point. The
//! trace classes' registrations stay Lean's.

use crate::compiler::ir::checker::check_decls;
use crate::compiler::ir::compiler_m::{add_decls, log_decls};
use crate::compiler::ir::meta::infer_meta;
use crate::compiler::ir::sorry::update_sorry_dep;
use lean_obj::LArray;
use lean_types::lean::compiler::ir::basic::Decl;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

slean_core::static_name! {
    INIT = "init";
    RESULT = "result";
}

/// `Lean.IR.compile`: checks the IR of `decls`, records their `sorry` dependencies, adds them to
/// the environment and infers their `meta` closure.
pub fn compile(m: &mut CoreM<'_>, decls: LArray<Decl>) -> Result<LArray<Decl>, Exception> {
    log_decls(m, INIT.get().clone(), decls.clone())?;
    check_decls(m, decls.clone())?;
    let decls = update_sorry_dep(m, decls)?;
    log_decls(m, RESULT.get().clone(), decls.clone())?;
    add_decls(m, &decls)?;
    infer_meta(m, &decls)?;
    Ok(decls)
}
