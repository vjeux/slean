//! Port of `Lean.Compiler.LCNF.ExpandResetReuse` (`src/Lean/Compiler/LCNF/ExpandResetReuse.lean`):
//! each `reset`/`reuse` pair expanded into a shared-check with a fast path (the cell reused in
//! place, only the changed fields set) and a slow path (a fresh allocation). The pass structure
//! stays Lean's.

use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_alts, code_update_cont, code_update_jp, fun_decl_update, map_alts_code,
};
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltApi, Arg, ArgView, Cases, CasesApi, Code, CodeDecl, CodeDeclApi, CodeDeclView,
    CodeView, CtorInfo, CtorInfoApi, Decl, DeclApi, DeclValue, DeclValueView, FunDeclApi, LetDecl,
    LetValue, LetValueView, Param, ParamApi, Purity, SignatureApi,
};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Res<T> = Result<T, Exception>;
const IMPURE: u8 = Purity::Impure as u8;

crate::static_name! {
    UINT8_N = "UInt8";
    TOBJ_N = "tobj";
}

fn ty(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn fresh(m: &mut CompilerM<'_>, s: &str) -> Res<Name> {
    crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(
        m,
        Name::str(Name::anonymous(), LString::new(s)),
    )
}

fn attach(decls: &[CodeDecl], code: Code) -> Code {
    crate::compiler::lcnf::basic::attach_code_decls(
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        &LArray::from_vec(decls.to_vec()),
        code,
    )
}

/// `Lean.Compiler.LCNF.eraseProjIncFor`: the `inc`s of projections of `target` at the tail of
/// `ds` removed, and the mask of the fields whose `inc` was removed.
fn erase_proj_inc_for(
    n_fields: usize,
    target: &FVarId,
    ds: Vec<CodeDecl>,
) -> (Vec<CodeDecl>, Vec<Option<FVarId>>) {
    let mut ds = ds;
    let mut keep: Vec<CodeDecl> = Vec::new();
    let mut mask: Vec<Option<FVarId>> = vec![None; n_fields];
    while ds.len() >= 2 {
        let d = ds[ds.len() - 1].clone();
        match d.view() {
            CodeDeclView::Let { decl }
                if matches!(
                    decl.value().view(),
                    LetValueView::Sproj { .. } | LetValueView::Uproj { .. }
                ) =>
            {
                ds.pop();
                keep.push(d.clone());
            }
            CodeDeclView::Inc {
                fvar_id: z,
                n,
                check,
                persistent,
            } => {
                let d2 = ds[ds.len() - 2].clone();
                let CodeDeclView::Let { decl: d2l } = d2.view() else {
                    break;
                };
                let LetValueView::Oproj { i, var: x } = d2l.value().view() else {
                    break;
                };
                if !(d2l.fvar_id() == z && target == x) {
                    break;
                }
                let i = i.to_u64().unwrap_or(u64::MAX) as usize;
                let seen = match mask.get(i) {
                    Some(v) => v.is_some(),
                    None => {
                        crate::compiler_ir::array_get_bang_out_of_bounds(LOption::<FVarId>::none())
                            .get()
                            .is_some()
                    }
                };
                if seen {
                    keep.push(d.clone());
                    keep.push(d2.clone());
                    ds.pop();
                    ds.pop();
                    continue;
                }
                ds.pop();
                ds.pop();
                match mask.get_mut(i) {
                    Some(slot) => *slot = Some(z.clone()),
                    None => crate::compiler_ir::array_set_bang_out_of_bounds(),
                }
                keep.push(d2.clone());
                if *n != Nat::small(1) {
                    keep.push(CodeDecl::inc(
                        z.clone(),
                        n.sub(&Nat::small(1)),
                        check,
                        persistent,
                    ));
                }
            }
            _ => break,
        }
    }
    keep.reverse();
    ds.extend(keep);
    (ds, mask)
}

/// `Lean.Compiler.LCNF.mkIf`: `cases discr` on `Bool`'s constructor indices.
fn mk_if(discr: &FVarId, discr_type: &Expr, result_type: &Expr, t: Code, e: Code) -> Code {
    let type_name = match crate::data::vocab::expr::get_app_fn(discr_type).view() {
        lean_types::lean::expr::ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => Name::anonymous(),
    };
    let ctor = |n: &Name, cidx: u64| {
        CtorInfo::mk(
            n.clone(),
            Nat::from_u64(cidx),
            Nat::small(0),
            Nat::small(0),
            Nat::small(0),
        )
    };
    let bool_false = slean_init::core_data::init::prelude::name_append(
        Name::str(Name::anonymous(), LString::new("Bool")),
        Name::str(Name::anonymous(), LString::new("false")),
    );
    let bool_true = slean_init::core_data::init::prelude::name_append(
        Name::str(Name::anonymous(), LString::new("Bool")),
        Name::str(Name::anonymous(), LString::new("true")),
    );
    let alts = LArray::from_vec(vec![
        Alt::ctor_alt(ctor(&bool_false, 0), e),
        Alt::ctor_alt(ctor(&bool_true, 1), t),
    ]);
    Code::cases(Cases::mk(
        type_name,
        result_type.clone(),
        discr.clone(),
        alts,
    ))
}

/// `Lean.Compiler.LCNF.remapSets`.
fn remap_sets(target: &FVarId, sets: &[CodeDecl]) -> Vec<CodeDecl> {
    sets.iter()
        .map(|s| match s.view() {
            CodeDeclView::Oset { i, y, .. } => CodeDecl::oset(target.clone(), i.clone(), y.clone()),
            CodeDeclView::Sset {
                i, offset, y, ty, ..
            } => CodeDecl::sset(
                target.clone(),
                i.clone(),
                offset.clone(),
                y.clone(),
                ty.clone(),
            ),
            CodeDeclView::Uset { i, y, .. } => CodeDecl::uset(target.clone(), i.clone(), y.clone()),
            _ => s.clone(),
        })
        .collect()
}

/// `findLetValue?` of `y`.
fn let_value(m: &mut CompilerM<'_>, y: &FVarId) -> Res<Option<LetValue>> {
    Ok(
        crate::compiler::lcnf::compiler_m_ports::entries::find_let_value_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            y,
        )?
        .get()
        .cloned(),
    )
}

/// `Lean.Compiler.LCNF.isSelfOset`.
fn is_self_oset(m: &mut CompilerM<'_>, f: &FVarId, i: &Nat, y: &Arg) -> Res<bool> {
    let ArgView::Fvar { fvar_id: y } = y.view() else {
        return Ok(false);
    };
    Ok(match let_value(m, y)?.as_ref().map(|v| v.view()) {
        Some(LetValueView::Oproj { i: i2, var }) => i == i2 && f == var,
        _ => false,
    })
}

/// `Lean.Compiler.LCNF.isSelfUset`.
fn is_self_uset(m: &mut CompilerM<'_>, f: &FVarId, i: &Nat, y: &FVarId) -> Res<bool> {
    Ok(match let_value(m, y)?.as_ref().map(|v| v.view()) {
        Some(LetValueView::Uproj { i: i2, var }) => i == i2 && f == var,
        _ => false,
    })
}

/// `Lean.Compiler.LCNF.isSelfSset`.
fn is_self_sset(m: &mut CompilerM<'_>, f: &FVarId, i: &Nat, offset: &Nat, y: &FVarId) -> Res<bool> {
    Ok(match let_value(m, y)?.as_ref().map(|v| v.view()) {
        Some(LetValueView::Sproj { n, offset: o2, var }) => i == n && offset == o2 && f == var,
        _ => false,
    })
}

/// `Lean.Compiler.LCNF.partitionSelfSets`: `(selfSets, necessarySets)`.
fn partition_self_sets(
    m: &mut CompilerM<'_>,
    self_id: &FVarId,
    sets: &[CodeDecl],
) -> Res<(Vec<CodeDecl>, Vec<CodeDecl>)> {
    let mut necessary = Vec::new();
    let mut selfs = Vec::new();
    for s in sets {
        let is_self = match s.view() {
            CodeDeclView::Oset { i, y, .. } => is_self_oset(m, self_id, i, y)?,
            CodeDeclView::Uset { i, y, .. } => is_self_uset(m, self_id, i, y)?,
            CodeDeclView::Sset { i, offset, y, .. } => is_self_sset(m, self_id, i, offset, y)?,
            _ => false,
        };
        if is_self {
            selfs.push(s.clone());
        } else {
            necessary.push(s.clone());
        }
    }
    Ok((selfs, necessary))
}

/// `Lean.Compiler.LCNF.collectSucceedingSets`: the sets of `target` right after, and the rest.
fn collect_succeeding_sets(target: &FVarId, k: &Code) -> (Vec<CodeDecl>, Code) {
    let mut sets = Vec::new();
    let mut k = k.clone();
    loop {
        let next = match k.view() {
            CodeView::Oset { fvar_id, k: k2, .. }
            | CodeView::Sset { fvar_id, k: k2, .. }
            | CodeView::Uset { fvar_id, k: k2, .. } => {
                if target != fvar_id {
                    break;
                }
                Some(k2.clone())
            }
            _ => None,
        };
        match next {
            Some(k2) => {
                sets.push(
                    crate::compiler::lcnf::basic_ports::entries::code_to_code_decl_x21(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        &k,
                    ),
                );
                k = k2;
            }
            None => break,
        }
    }
    (sets, k)
}

/// `Lean.Compiler.LCNF.processResetCont`: the `reuse`/`dec` of the reset token expanded.
fn process_reset_cont(
    m: &mut CompilerM<'_>,
    token: &FVarId,
    code: &Code,
    orig: &FVarId,
    is_shared: &FVarId,
    ret: &Expr,
) -> Res<Code> {
    match code.view() {
        CodeView::Dec { fvar_id, k, .. } if fvar_id == token => {
            Ok(Code::del(token.clone(), k.clone()))
        }
        CodeView::Let { decl, k } => {
            if let LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } = decl.value().view()
            {
                if var == token {
                    let (succeeding, k) = collect_succeeding_sets(decl.fvar_id(), k);
                    let (self_sets, necessary) = partition_self_sets(m, orig, &succeeding)?;
                    let k = attach(&necessary, k);
                    let param = Param::mk(
                        decl.fvar_id().clone(),
                        decl.binder_name().clone(),
                        decl.r#type().clone(),
                        false,
                    );
                    let name = fresh(m, "reusejp")?;
                    let cont = crate::compiler::lcnf::compiler_m_ports::entries::mk_fun_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        name,
                        ret.clone(),
                        LArray::from_vec(vec![param]),
                        k,
                    )?;
                    // `mkSlowPath`.
                    let alloc_name = fresh(m, "reuseFailAlloc")?;
                    let alloc = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        alloc_name,
                        decl.r#type().clone(),
                        LetValue::ctor(i.clone(), args.clone()),
                    )?;
                    let mut slow = Code::jmp(
                        cont.fvar_id().clone(),
                        LArray::from_vec(vec![Arg::fvar(alloc.fvar_id().clone())]),
                    );
                    slow = attach(&remap_sets(alloc.fvar_id(), &self_sets), slow);
                    slow = Code::r#let(alloc, slow);
                    // `mkFastPath`.
                    let mut fast = Code::jmp(
                        cont.fvar_id().clone(),
                        LArray::from_vec(vec![Arg::fvar(token.clone())]),
                    );
                    for (idx, a) in args.iter().enumerate() {
                        let idx = Nat::from_u64(idx as u64);
                        if !is_self_oset(m, orig, &idx, a)? {
                            fast = Code::oset(token.clone(), idx, a.clone(), fast);
                        }
                    }
                    if update_header {
                        fast = Code::set_tag(token.clone(), i.view().cidx.clone(), fast);
                    }
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        decl,
                    )?;
                    let reuse = mk_if(is_shared, &ty(UINT8_N.get()), ret, slow, fast);
                    return Ok(Code::jp(cont, reuse));
                }
            }
            let k = process_reset_cont(m, token, k, orig, is_shared, ret)?;
            Ok(code_update_cont(code, k))
        }
        CodeView::Cases { cases } => {
            let rt = cases.view().result_type.clone();
            let alts = map_alts_code(m, cases.view().alts, |m, c| {
                process_reset_cont(m, token, c, orig, is_shared, &rt)
            })?;
            Ok(code_update_alts(code, alts))
        }
        CodeView::Jp { decl, k } => {
            let v = process_reset_cont(m, token, decl.value(), orig, is_shared, decl.r#type())?;
            let d = fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), v);
            let k = process_reset_cont(m, token, k, orig, is_shared, ret)?;
            Ok(code_update_jp(code, d, k))
        }
        CodeView::Dec { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Del { k, .. }
        | CodeView::Oset { k, .. } => {
            let k = process_reset_cont(m, token, k, orig, is_shared, ret)?;
            Ok(code_update_cont(code, k))
        }
        _ => Ok(code.clone()),
    }
}

/// `Lean.Compiler.LCNF.Code.expandResetReuse`: `ds` holds the instructions since the last branch.
fn code_expand_reset_reuse(
    m: &mut CompilerM<'_>,
    code: &Code,
    ds: Vec<CodeDecl>,
    ret: &Expr,
) -> Res<Code> {
    let mut ds = ds;
    let mut code = code.clone();
    loop {
        match code.view() {
            CodeView::Let { decl, k } => {
                if let LetValueView::Reset { n, var } = decl.value().view() {
                    return expand(m, ds, decl, n, var, k, ret);
                }
                ds.push(
                    crate::compiler::lcnf::basic_ports::entries::code_to_code_decl_x21(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        &code,
                    ),
                );
                code = k.clone();
            }
            CodeView::Jp { decl, k } => {
                let v = code_expand_reset_reuse(m, decl.value(), Vec::new(), decl.r#type())?;
                let d = fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), v);
                ds.push(CodeDecl::jp(d));
                code = k.clone();
            }
            CodeView::Cases { cases } => {
                let rt = cases.view().result_type.clone();
                let alts = map_alts_code(m, cases.view().alts, |m, c| {
                    code_expand_reset_reuse(m, c, Vec::new(), &rt)
                })?;
                let c = code_update_alts(&code, alts);
                return Ok(attach(&ds, c));
            }
            CodeView::Uset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::Del { k, .. }
            | CodeView::Oset { k, .. } => {
                ds.push(
                    crate::compiler::lcnf::basic_ports::entries::code_to_code_decl_x21(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        &code,
                    ),
                );
                code = k.clone();
            }
            _ => return Ok(attach(&ds, code.clone())),
        }
    }
}

/// `Code.expandResetReuse.expand`.
fn expand(
    m: &mut CompilerM<'_>,
    ds: Vec<CodeDecl>,
    decl: &LetDecl,
    n_fields: &Nat,
    orig: &FVarId,
    k: &Code,
    ret: &Expr,
) -> Res<Code> {
    let n = n_fields.to_u64().unwrap_or(0) as usize;
    let (ds, mask) = erase_proj_inc_for(n, orig, ds);
    let name = fresh(m, "isShared")?;
    let is_shared = crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        name,
        ty(UINT8_N.get()),
        false,
    )?;
    let k = process_reset_cont(m, decl.fvar_id(), k, orig, is_shared.fvar_id(), ret)?;
    let k = code_expand_reset_reuse(m, &k, Vec::new(), ret)?;
    let alloc = Param::mk(
        decl.fvar_id().clone(),
        decl.binder_name().clone(),
        ty(TOBJ_N.get()),
        false,
    );
    let name = fresh(m, "resetjp")?;
    let reset_jp = crate::compiler::lcnf::compiler_m_ports::entries::mk_fun_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        name,
        ret.clone(),
        LArray::from_vec(vec![alloc, is_shared.clone()]),
        k,
    )?;
    let name = fresh(m, "isSharedCheck")?;
    let check = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        name,
        ty(UINT8_N.get()),
        LetValue::is_shared(orig.clone()),
    )?;
    // `mkSlowPath`.
    let mut slow = Code::jmp(
        reset_jp.fvar_id().clone(),
        LArray::from_vec(vec![Arg::erased(), Arg::fvar(check.fvar_id().clone())]),
    );
    slow = Code::dec(
        orig.clone(),
        Nat::small(1),
        true,
        false,
        LOption::none(),
        slow,
    );
    for f in mask.iter().flatten() {
        slow = Code::inc(f.clone(), Nat::small(1), true, false, slow);
    }
    // `mkFastPath`.
    let mut fast = Code::jmp(
        reset_jp.fvar_id().clone(),
        LArray::from_vec(vec![
            Arg::fvar(orig.clone()),
            Arg::fvar(check.fvar_id().clone()),
        ]),
    );
    for (idx, f) in mask.iter().enumerate() {
        if f.is_some() {
            continue;
        }
        let name = fresh(m, "unused")?;
        let field = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            name,
            ty(TOBJ_N.get()),
            LetValue::oproj(Nat::from_u64(idx as u64), orig.clone()),
        )?;
        let fv = field.fvar_id().clone();
        fast = Code::r#let(
            field,
            Code::dec(fv, Nat::small(1), true, false, LOption::none(), fast),
        );
    }
    let reset = Code::r#let(
        check.clone(),
        mk_if(check.fvar_id(), &ty(UINT8_N.get()), ret, slow, fast),
    );
    crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        decl,
    )?;
    Ok(attach(&ds, Code::jp(reset_jp, reset)))
}

/// `Lean.Compiler.LCNF.Decl.expandResetReuse`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.Decl.expandResetReuse",
    boxed
)]
pub fn decl_expand_reset_reuse(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    if !m.ctx().config().reset_reuse() {
        return Ok(decl);
    }
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            let ret = decl.to_signature().r#type().clone();
            DeclValue::code(code_expand_reset_reuse(m, code, Vec::new(), &ret)?)
        }
        _ => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `def expandResetReuse : Pass := Pass.mkPerDeclaration `expandResetReuse .impure Decl.expandResetReuse` (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.expandResetReuse",
    module = "Lean.Compiler.LCNF.ExpandResetReuse"
)]
pub fn expand_reset_reuse_pass() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    static PASS: lean_obj::LeanLazy<lean_types::lean::compiler::lcnf::pass_manager::Pass> =
        lean_obj::LeanLazy::new(|| {
            crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
                crate::core::rt::names::name(&["expandResetReuse"]),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure,
                lean_obj::Value::into_obj(expand_reset_reuse_pass_run()),
                lean_obj::Nat::from_u64(0),
            )
        });
    PASS.get().clone()
}

lean_obj::import! {
    pap fn expand_reset_reuse_pass_run() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed" / 6;
}

/// `builtin_initialize registerTraceClass `Compiler.expandResetReuse (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ExpandResetReuse.2743268278._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler.expandResetReuse", true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "ExpandResetReuse"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            2743268278,
            2,
        ),
    )
}
