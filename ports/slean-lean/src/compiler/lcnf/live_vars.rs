//! Port of `Lean.Compiler.LCNF.LiveVars` (`src/Lean/Compiler/LCNF/LiveVars.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: whether a variable is live in impure code, through
//! jumps to join points as well as syntactic uses.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::depends_on::{FVarSet, arg_dep_on, code_decl_depends_on};
use lean_types::lean::compiler::lcnf::basic::{
    CasesApi as _, Code, CodeDecl, CodeView, FunDeclApi as _, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

struct Live {
    target_set: FVarSet,
    target_id: FVarId,
    visited_jps: FxHashSet<FKey>,
}

impl Live {
    fn visit_var(&self, x: &FVarId) -> bool {
        *x == self.target_id
    }

    /// `Code.isFVarLiveIn.go c`.
    fn go(&mut self, m: &mut CompilerM<'_>, c: &Code) -> Result<bool, Exception> {
        match c.view() {
            CodeView::Let { decl, k } => {
                if code_decl_depends_on(&self.target_set, &CodeDecl::r#let(decl.clone())) {
                    return Ok(true);
                }
                self.go(m, k)
            }
            CodeView::Jp { decl, k } => {
                if self.go(m, decl.value())? {
                    return Ok(true);
                }
                self.visited_jps.insert(FKey(decl.fvar_id().clone()));
                self.go(m, k)
            }
            CodeView::Uset { fvar_id, y, k, .. } | CodeView::Sset { fvar_id, y, k, .. } => {
                Ok(self.visit_var(fvar_id) || self.visit_var(y) || self.go(m, k)?)
            }
            CodeView::Oset { fvar_id, y, k, .. } => {
                Ok(self.visit_var(fvar_id) || arg_dep_on(&self.target_set, y) || self.go(m, k)?)
            }
            CodeView::Cases { cases } => {
                if self.visit_var(cases.discr()) {
                    return Ok(true);
                }
                for alt in cases.alts().iter() {
                    if self.go(m, crate::compiler::lcnf::basic::alt_code(alt))? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            CodeView::Jmp { fvar_id, args } => {
                if args.iter().any(|a| arg_dep_on(&self.target_set, a)) {
                    return Ok(true);
                }
                if self.visited_jps.contains(&FKey(fvar_id.clone())) {
                    return Ok(false);
                }
                let found = crate::compiler::lcnf::compiler_m_ports::entries::find_fun_decl_q(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                        Purity::Impure as u8,
                    ),
                    fvar_id,
                )?;
                // `let some decl ← findFunDecl? fvarId | unreachable!`: the panic message, then `false`.
                let Some(decl) = found.get().cloned() else {
                    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                        &lean_obj::LString::new("Lean.Compiler.LCNF.LiveVars"),
                        &lean_obj::LString::new(
                            "_private.Lean.Compiler.LCNF.LiveVars.0.Lean.Compiler.LCNF.Code.isFVarLiveIn.go",
                        ),
                        lean_obj::Nat::small(76),
                        lean_obj::Nat::small(48),
                        &lean_obj::LString::new("unreachable code has been reached"),
                    );
                    let inst =
                        lean_types::init::prelude::Inhabited::<lean_types::Boxed<bool>>::from_obj(
                            lean_obj::Obj::boxed(0),
                        );
                    let b: lean_types::Boxed<bool> =
                        lean_types::externs::init::prelude::panic_core(&inst, msg);
                    use lean_types::BoxedApi as _;
                    return Ok(b.get());
                };
                self.visited_jps.insert(FKey(fvar_id.clone()));
                self.go(m, decl.value())
            }
            CodeView::Return { fvar_id } => Ok(self.visit_var(fvar_id)),
            CodeView::Unreach { .. } => Ok(false),
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::SetTag { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k, .. } => Ok(self.visit_var(fvar_id) || self.go(m, k)?),
            _ => unreachable!("`.fun` in impure code"),
        }
    }
}

/// `Code.isFVarLiveIn c fvarId`: whether `fvarId` is live in the (internalized) impure code `c`.
pub fn code_is_fvar_live_in(
    m: &mut CompilerM<'_>,
    c: &Code,
    fvar_id: &FVarId,
) -> Result<bool, Exception> {
    let mut target_set = FVarSet::default();
    target_set.insert(FKey(fvar_id.clone()));
    let mut l = Live {
        target_set,
        target_id: fvar_id.clone(),
        visited_jps: FxHashSet::default(),
    };
    l.go(m, c)
}

/// Port entries of `Lean.Compiler.LCNF.LiveVars`.
pub mod entries {
    use super::*;

    /// `Code.isFVarLiveIn`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.isFVarLiveIn", boxed)]
    pub fn code_is_fvar_live_in(
        m: &mut CompilerM<'_>,
        c: Code,
        fvar_id: FVarId,
    ) -> Result<bool, Exception> {
        super::code_is_fvar_live_in(m, &c, &fvar_id)
    }
}
