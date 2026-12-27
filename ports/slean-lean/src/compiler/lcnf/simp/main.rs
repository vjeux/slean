//! Port of the driver in `Lean/Compiler/LCNF/Simp.lean` (`Decl.simp`), on the flat arena
//! (compiler/lcnf/arena/simp_body.rs: spec 023 FR86), and of `oneExitPointQuick`
//! (`Simp/Main.lean`), which Lean code calls.

use super::*;
use crate::compiler::lcnf::arena::simp::Config;

/// `Lean.Compiler.LCNF.Decl.simp`: simplification steps until one changes nothing.
pub fn decl_simp(
    m: &mut CompilerM<'_>,
    decl: Decl,
    config: lean_types::lean::compiler::lcnf::simp::config::Config,
) -> Res<Decl> {
    let mut config = config_of(&config);
    // No eta-expansion or partial inlining in template-like code, which gets no code.
    if crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
        m.inner_mut(),
        Purity::Pure,
        decl.clone(),
    )? {
        config.eta_poly = false;
        config.inline_partial = false;
    }
    crate::compiler::lcnf::arena::simp_body::simp_loop(m, &decl, config)
}

/// The simplifier's flags of Lean's `Simp.Config`.
fn config_of(config: &lean_types::lean::compiler::lcnf::simp::config::Config) -> Config {
    use lean_types::lean::compiler::lcnf::simp::config::ConfigApi as _;
    Config {
        eta_poly: config.eta_poly(),
        inline_partial: config.inline_partial(),
        implemented_by: config.implemented_by(),
        inline_defs: config.inline_defs(),
    }
}

/// `Decl.simp.go decl config` (Simp.lean; the config already adjusted for template-like code),
/// exported.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.0.Lean.Compiler.LCNF.Decl.simp.go",
    boxed
)]
pub fn decl_simp_go(
    m: &mut CompilerM<'_>,
    decl: Decl,
    config: lean_types::lean::compiler::lcnf::simp::config::Config,
) -> Res<Decl> {
    crate::compiler::lcnf::arena::simp_body::simp_loop(m, &decl, config_of(&config))
}

/// `oneExitPointQuick`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick",
    boxed
)]
pub fn one_exit_point_quick(mut c: &Code) -> bool {
    loop {
        match c.view() {
            CodeView::Let { k, .. } | CodeView::Fun { k, .. } => c = k,
            CodeView::Cases { cases } => {
                if cases.alts().len() != 1 {
                    return false;
                }
                c = alt_code(cases.alts().iter().next().expect("one alternative"));
            }
            CodeView::Return { .. } => return true,
            _ => return false,
        }
    }
}
