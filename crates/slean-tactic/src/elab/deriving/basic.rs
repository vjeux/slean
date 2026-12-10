//! `Lean.Elab.Deriving.Basic` (`Lean/Elab/Deriving/Basic.lean`, Copyright Microsoft Corporation,
//! Apache 2.0): the `deriving` clauses' class views (tactic-meta track, module handed over by
//! tactics).
//!
//! Not ported yet (the compiled originals run): delta deriving (`mkInst`, `processDefDeriving`,
//! `elabDefDeriving`), the handler registry (`derivingHandlersRef`, `registerDerivingHandler`,
//! `applyDerivingHandlers`, `DerivingClassView.applyHandlers`) and `elabDeriving`.

use crate::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::runtime::TacticResult;
use crate::syntax;
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::deriving::basic::{DerivingClassView, DerivingClassViewApi as _};
use lean_types::monad::CoreM;

/// `Lean.Parser.Command.derivingClass`.
fn kind_deriving_class() -> Name {
    super::dotted(&["Lean", "Parser", "Command", "derivingClass"])
}

/// `Lean.Parser.Command.optDeriving`.
fn kind_opt_deriving() -> Name {
    super::dotted(&["Lean", "Parser", "Command", "optDeriving"])
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

fn matches_null(stx: &Syntax, n: usize) -> bool {
    lean_calls::init::prelude::matches_null(stx.clone(), &lean_obj::Nat::small(n))
}

/// `DerivingClassView.ofSyntax`: `$[@[expose%$expTk?]]? $cls:term`.
pub fn deriving_class_view_of_syntax(stx: &Syntax) -> TacticResult<DerivingClassView> {
    if !is_of_kind(stx, &kind_deriving_class()) {
        return throw_unsupported_syntax();
    }
    let opt = syntax::arg(stx, 0);
    let has_expose = if syntax::is_none(&opt) {
        false
    } else if matches_null(&opt, 3) {
        true
    } else {
        return throw_unsupported_syntax();
    };
    let cls = syntax::arg(stx, 1);
    // A `TSyntax` is its syntax at runtime.
    let cls_t = TSyntax::from_obj(cls.clone().into_obj());
    Ok(DerivingClassView::mk(cls, has_expose, cls_t))
}

/// `getOptDerivingClasses optDeriving`: `deriving $[$classes],*`, or none.
pub fn get_opt_deriving_classes(stx: &Syntax) -> TacticResult<Vec<DerivingClassView>> {
    if !is_of_kind(stx, &kind_opt_deriving()) {
        return Ok(Vec::new());
    }
    let opt = syntax::arg(stx, 0);
    if !matches_null(&opt, 2) {
        return Ok(Vec::new());
    }
    syntax::sep_args(&syntax::arg(&opt, 1))
        .iter()
        .map(deriving_class_view_of_syntax)
        .collect()
}

/// `view.getClassName`: `realizeGlobalConstNoOverloadWithInfo view.cls`.
pub fn get_class_name(m: &mut CoreM<'_>, view: &DerivingClassView) -> TacticResult<Name> {
    slean_elab::info_tree::main::realize_global_const_no_overload_with_info(
        m,
        &Syntax::from_obj(view.cls().clone().into_obj()),
        None,
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `DerivingClassView.ofSyntax stx`.
    pub fn deriving_class_view_of_syntax(
        _m: &mut CoreM<'_>,
        stx: TSyntax,
    ) -> TacticResult<DerivingClassView> {
        crate::init_ports();
        super::deriving_class_view_of_syntax(&Syntax::from_obj(stx.into_obj()))
    }

    /// `getOptDerivingClasses optDeriving`.
    pub fn get_opt_deriving_classes(
        _m: &mut CoreM<'_>,
        stx: Syntax,
    ) -> TacticResult<LArray<DerivingClassView>> {
        crate::init_ports();
        super::get_opt_deriving_classes(&stx).map(LArray::from_vec)
    }

    /// `DerivingClassView.getClassName view`.
    pub fn get_class_name(m: &mut CoreM<'_>, view: DerivingClassView) -> TacticResult<Name> {
        crate::init_ports();
        super::get_class_name(m, &view)
    }
}
