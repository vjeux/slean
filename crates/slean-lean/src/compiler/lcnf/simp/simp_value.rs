//! Port of `Lean.Compiler.LCNF.Simp.SimpValue` (`src/Lean/Compiler/LCNF/Simp/SimpValue.lean`) at
//! Lean's ABI (`OptionT SimpM`, run: `SimpM (Option _)`), over Lean's simplifier state.

use crate::compiler::lcnf::simp::discr_m::{find_ctor_q, simp_ctor_discr_core_q};
use crate::core::rt::core_m::CoreOps;
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{Arg, ArgView, LetValue, LetValueView};
use lean_types::lean::compiler::lcnf::simp::config::ConfigApi;
use lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfoView;
use lean_types::lean::compiler::lcnf::simp::simp_m::ContextApi;
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::LcnfSimpM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `arg.toLetValue`.
fn arg_to_let_value(a: &Arg) -> LetValue {
    match a.view() {
        ArgView::Fvar { fvar_id } => LetValue::fvar(fvar_id.clone(), LArray::new()),
        _ => LetValue::erased(),
    }
}

fn nat(n: &lean_obj::Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// `simpProj? e`: a projection of a known constructor application, its field.
pub fn simp_proj_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
    let LetValueView::Proj { idx, r#struct, .. } = e.view() else {
        return Ok(None);
    };
    let Some(info) = find_ctor_q(s.inner_mut(), r#struct)? else {
        return Ok(None);
    };
    match info.view() {
        CtorInfoView::Ctor { val, args } => {
            let i = nat(val.num_params()).saturating_add(nat(idx));
            // `args[i]!` (in bounds for well-formed code; `default` otherwise).
            Ok(Some(match args.iter().nth(i) {
                Some(a) => arg_to_let_value(a),
                None => LetValue::erased(),
            }))
        }
        _ => Ok(None),
    }
}

/// `simpAppApp? e`: `g b` with `let g := f a` becomes `f a b`.
pub fn simp_app_app_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
    let LetValueView::Fvar { fvar_id: g, args } = e.view() else {
        return Ok(None);
    };
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
        s.inner_mut().inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        g,
    )?;
    let Some(decl) = decl.get() else {
        return Ok(None);
    };
    let concat =
        |a: &LArray<Arg>| -> LArray<Arg> { a.iter().chain(args.iter()).cloned().collect() };
    Ok(match decl.value().view() {
        LetValueView::Fvar {
            fvar_id: f,
            args: args2,
        } => {
            if args.is_empty() {
                None
            } else {
                Some(LetValue::fvar(f.clone(), concat(args2)))
            }
        }
        LetValueView::Const {
            decl_name,
            us,
            args: args2,
        } => {
            if args.is_empty() {
                None
            } else {
                Some(LetValue::r#const(
                    decl_name.clone(),
                    us.clone(),
                    concat(args2),
                ))
            }
        }
        LetValueView::Erased => Some(LetValue::erased()),
        _ => None,
    })
}

/// `simpCtorDiscr? e`: a constructor application known to equal a discriminant, that variable.
pub fn simp_ctor_discr_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
    let LetValueView::Const { decl_name, .. } = e.view() else {
        return Ok(None);
    };
    let is_ctor = {
        let env = s.inner_mut().inner_mut().inner().env().clone();
        matches!(
            crate::env::environment::find_q(env, decl_name.clone(), false)
                .get()
                .map(|c| matches!(c.view(), ConstantInfoView::CtorInfo { .. })),
            Some(true)
        )
    };
    if !is_ctor {
        return Ok(None);
    }
    let ex = crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        e.clone(),
    );
    Ok(simp_ctor_discr_core_q(s.inner_mut(), &ex)?.map(|f| LetValue::fvar(f, LArray::new())))
}

/// `applyImplementedBy? e`: `@[implemented_by]` applied (when the configuration asks for it).
pub fn apply_implemented_by_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
    if !s.ctx().config().implemented_by() {
        return Ok(None);
    }
    let LetValueView::Const {
        decl_name,
        us,
        args,
    } = e.view()
    else {
        return Ok(None);
    };
    let env = s.inner_mut().inner_mut().inner().env().clone();
    let new = crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
        env,
        decl_name.clone(),
    );
    Ok(new
        .get()
        .map(|n| LetValue::r#const(n.clone(), us.clone(), args.clone())))
}

/// `simpValue? e`: the first of the four simplifications that applies.
pub fn simp_value_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
    if let Some(v) = simp_proj_q(s, e)? {
        return Ok(Some(v));
    }
    if let Some(v) = simp_app_app_q(s, e)? {
        return Ok(Some(v));
    }
    if let Some(v) = simp_ctor_discr_q(s, e)? {
        return Ok(Some(v));
    }
    apply_implemented_by_q(s, e)
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    fn opt(v: Option<LetValue>) -> lean_types::Option<LetValue> {
        lean_types::Option::from_option(v)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpProj?", boxed, red_arg(x0 borrowed, x3 borrowed, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_proj_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<lean_types::Option<LetValue>> {
        super::simp_proj_q(s, e).map(opt)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpAppApp?", boxed, red_arg(x0 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn simp_app_app_q(
        s: &mut LcnfSimpM<'_>,
        e: &LetValue,
    ) -> Res<lean_types::Option<LetValue>> {
        super::simp_app_app_q(s, e).map(opt)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpCtorDiscr?", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_ctor_discr_q(
        s: &mut LcnfSimpM<'_>,
        e: LetValue,
    ) -> Res<lean_types::Option<LetValue>> {
        super::simp_ctor_discr_q(s, &e).map(opt)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.applyImplementedBy?", boxed, red_arg(x0, x1 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn apply_implemented_by_q(
        s: &mut LcnfSimpM<'_>,
        e: LetValue,
    ) -> Res<lean_types::Option<LetValue>> {
        super::apply_implemented_by_q(s, &e).map(opt)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpValue?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_value_q(s: &mut LcnfSimpM<'_>, e: LetValue) -> Res<lean_types::Option<LetValue>> {
        super::simp_value_q(s, &e).map(opt)
    }
}
