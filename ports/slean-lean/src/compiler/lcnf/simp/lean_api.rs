//! The entries of `Lean/Compiler/LCNF/Simp/Main.lean` in Lean's `SimpM`: each one runs the arena
//! simplifier on the simplifier of Lean's `Simp.Context`, `Simp.State` and `DiscrM.Context`
//! (compiler/lcnf/arena/lean_api.rs) and writes the state back (spec 023 FR71, FR86). The pass
//! itself (`Decl.simp`) never goes through here; these serve compiled callers.

use super::*;
use crate::compiler::lcnf::arena::Sync;
use crate::compiler::lcnf::arena::lean_api::with_simp;
use crate::compiler::lcnf::arena::simp_main::Candidate;
use lean_obj::Value;
use lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfo as LeanInlineCandidateInfo;
use lean_types::monad::LcnfSimpM;

fn some<T: Value>(o: Option<T>) -> lean_types::Option<T> {
    match o {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `decl`'s variable in the simplifier's arena (decoded as the local context holds it).
fn let_var(
    s: &mut crate::compiler::lcnf::arena::simp::ASimp,
    m: &CompilerM<'_>,
    d: &LetDecl,
) -> u32 {
    s.a.decode_let_decl(m, d, Sync::Synced, false)
        .expect("a pure declaration")
}

/// `oneExitPointQuick code`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick",
    boxed
)]
pub fn one_exit_point_quick_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}

/// `oneExitPointQuick.go code`: the same walk (the wrapper only starts it).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick.go",
    boxed
)]
pub fn one_exit_point_quick_go_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}

/// `Simp.specializePartialApp info`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.specializePartialApp", boxed)]
pub fn specialize_partial_app(
    m: &mut LcnfSimpM<'_>,
    info: LeanInlineCandidateInfo,
) -> Res<FunDecl> {
    use lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfoApi as _;
    with_simp(
        m,
        |s, m| {
            let (params, value) =
                s.a.decode_template(m, info.params(), info.value())
                    .expect("pure code");
            let args = info
                .args()
                .iter()
                .map(|a| s.a.decode_arg(m, a).expect("a pure argument"))
                .collect();
            Candidate {
                params,
                value,
                f_type: info.f_type().clone(),
                args,
                recursive: info.recursive(),
            }
        },
        |s, m, info| {
            let f = s.specialize_partial_app(m, &info)?;
            Ok(s.a.encode_fun_decl(f, &mut Default::default()))
        },
    )
}

/// `Simp.inlineJp? fvarId args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineJp?", boxed)]
pub fn inline_jp_q(
    m: &mut LcnfSimpM<'_>,
    fvar_id: &FVarId,
    args: LArray<Arg>,
) -> Res<lean_types::Option<Code>> {
    with_simp(
        m,
        |s, m| {
            let j = s.a.decode_free(m, fvar_id);
            let args: Vec<_> = args
                .iter()
                .map(|a| s.a.decode_arg(m, a).expect("a pure argument"))
                .collect();
            (j, s.a.mk_args(args))
        },
        |s, m, (j, args)| Ok(s.inline_jp(m, j, args)?.map(|c| s.a.encode_code(c))),
    )
    .map(some)
}

/// `Simp.etaPolyApp? letDecl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.etaPolyApp?", boxed)]
pub fn eta_poly_app_q(
    m: &mut LcnfSimpM<'_>,
    let_decl: LetDecl,
) -> Res<lean_types::Option<FunDecl>> {
    with_simp(
        m,
        |s, m| let_var(s, m, &let_decl),
        |s, m, v| {
            Ok(s.eta_poly_app(m, v)?
                .map(|f| s.a.encode_fun_decl(f, &mut Default::default())))
        },
    )
    .map(some)
}

/// `Simp.isReturnOf c fvarId`: `c` returns `fvarId` after the substitution.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isReturnOf", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn is_return_of(m: &mut LcnfSimpM<'_>, c: Code, fvar_id: &FVarId) -> Res<bool> {
    with_simp(
        m,
        |s, m| match c.view() {
            CodeView::Return { fvar_id: g } => Some(s.a.decode_free(m, g)),
            _ => None,
        },
        |s, _, g| {
            Ok(g.and_then(|g| s.norm_fvar(g))
                .is_some_and(|h| s.a.var(h).fvar.key_eq(fvar_id)))
        },
    )
}

/// `Simp.elimVar? value`: the variable of `value` when it is a variable without arguments.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.elimVar?", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn elim_var_q(m: &mut LcnfSimpM<'_>, value: &LetValue) -> Res<lean_types::Option<FVarId>> {
    let _ = m;
    Ok(match value.view() {
        LetValueView::Fvar { fvar_id, args } if args.is_empty() => {
            lean_types::Option::some(fvar_id.clone())
        }
        _ => lean_types::Option::none(),
    })
}

/// `Simp.inlineApp? letDecl k`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineApp?", boxed)]
pub fn inline_app_q(
    m: &mut LcnfSimpM<'_>,
    let_decl: LetDecl,
    k: Code,
) -> Res<lean_types::Option<Code>> {
    with_simp(
        m,
        |s, m| {
            let v = let_var(s, m, &let_decl);
            let k =
                s.a.decode_code(m, &k, Sync::Synced, false)
                    .expect("pure code");
            (v, k)
        },
        |s, m, (v, k)| Ok(s.inline_app(m, v, k)?.map(|c| s.a.encode_code(c))),
    )
    .map(some)
}

/// `Simp.simpFunDecl decl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpFunDecl", boxed)]
pub fn simp_fun_decl(m: &mut LcnfSimpM<'_>, decl: FunDecl) -> Res<FunDecl> {
    with_simp(
        m,
        |s, m| {
            s.a.decode_fun_decl(m, &decl, Sync::Synced, false)
                .expect("a pure declaration")
        },
        |s, m, v| {
            s.simp_fun_decl(m, v)?;
            Ok(s.a.encode_fun_decl(v, &mut Default::default()))
        },
    )
}

/// `Simp.simpCasesOnCtor? cases`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpCasesOnCtor?", boxed)]
pub fn simp_cases_on_ctor_q(m: &mut LcnfSimpM<'_>, cases: Cases) -> Res<lean_types::Option<Code>> {
    with_simp(
        m,
        |s, m| {
            let c =
                s.a.decode_code(m, &Code::cases(cases), Sync::Synced, false)
                    .expect("pure code");
            match s.a.code(c) {
                crate::compiler::lcnf::arena::CodeN::Cases(i) => *i,
                _ => unreachable!("a cases"),
            }
        },
        |s, m, i| Ok(s.simp_cases_on_ctor(m, i)?.map(|c| s.a.encode_code(c))),
    )
    .map(some)
}

/// `Simp.simp code`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simp", owned_slots = [5], boxed)]
pub fn simp(m: &mut LcnfSimpM<'_>, code: Code) -> Res<Code> {
    with_simp(
        m,
        |s, m| {
            s.a.decode_code(m, &code, Sync::Synced, false)
                .expect("pure code")
        },
        |s, m, c| {
            let c = s.simp(m, c)?;
            Ok(s.a.encode_code(c))
        },
    )
}
