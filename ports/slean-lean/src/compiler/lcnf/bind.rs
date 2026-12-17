//! Port of `Lean.Compiler.LCNF.Bind` (`src/Lean/Compiler/LCNF/Bind.lean`): `Code.bind` with a
//! Rust continuation (Simp's continuations run on Simp's own state), `mkNewParams`, and
//! eta-expansion of local functions.

use crate::compiler::lcnf::basic::{FKey, alt_code};
use crate::compiler::lcnf::compiler_m::throw_error;
use lean_obj::{LArray, LString};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Cases, Code, CodeView, FunDecl, LetValue, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

type Res<T> = Result<T, Exception>;

/// `CompilerM.codeBind`: `c >>= f`, `f` applied to the variable each `return` returns. The
/// rebuilt nodes are new objects, as Lean's constructors make them; a jump to a join point not
/// declared in `c` is an error.
pub(crate) fn code_bind(
    m: &mut CompilerM<'_>,
    pu: Purity,
    c: &Code,
    f: &mut dyn FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code>,
) -> Res<Code> {
    let mut jps = FxHashSet::default();
    bind_go(m, pu, c, f, &mut jps)
}

fn bind_go(
    m: &mut CompilerM<'_>,
    pu: Purity,
    c: &Code,
    f: &mut dyn FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code>,
    jps: &mut FxHashSet<FKey>,
) -> Res<Code> {
    match c.view() {
        CodeView::Let { decl, k } => Ok(Code::r#let(decl.clone(), bind_go(m, pu, k, f, jps)?)),
        CodeView::Fun { decl, k } => Ok(Code::fun(decl.clone(), bind_go(m, pu, k, f, jps)?)),
        CodeView::Jp { decl, k } => {
            let value = bind_go(m, pu, decl.value(), f, jps)?;
            let ty = crate::compiler::lcnf::infer_type::entries::code_infer_param_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                decl.params().clone(),
                value.clone(),
            )?;
            let decl = crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_prime(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                decl.clone(),
                ty,
                value,
            )?;
            // `withReader (·.insert decl.fvarId)`.
            let key = FKey(decl.fvar_id().clone());
            let added = jps.insert(key.clone());
            let k = bind_go(m, pu, k, f, jps);
            if added {
                jps.remove(&key);
            }
            Ok(Code::jp(decl, k?))
        }
        CodeView::Cases { cases } => {
            let mut alts = Vec::with_capacity(cases.alts().len());
            for alt in cases.alts().iter() {
                let k = bind_go(m, pu, alt_code(alt), f, jps)?;
                alts.push(match alt.view() {
                    AltView::Alt {
                        ctor_name, params, ..
                    } => Alt::alt(ctor_name.clone(), params.clone(), k),
                    AltView::Default { .. } => Alt::default(k),
                    AltView::CtorAlt { info, .. } => Alt::ctor_alt(info.clone(), k),
                });
            }
            // `mapM` keeps an empty array itself.
            let alts = if alts.is_empty() {
                cases.alts().clone()
            } else {
                LArray::from_vec(alts)
            };
            if alts.is_empty() {
                return throw_error(m, "`Code.bind` failed, empty `cases` found");
            }
            let result_type = crate::compiler::lcnf::infer_type::entries::mk_cases_result_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                alts.clone(),
            )?;
            Ok(Code::cases(Cases::mk(
                cases.type_name().clone(),
                result_type,
                cases.discr().clone(),
                alts,
            )))
        }
        CodeView::Return { fvar_id } => f(m, fvar_id.clone()),
        CodeView::Jmp { fvar_id, .. } => {
            if !jps.contains(&FKey(fvar_id.clone())) {
                return throw_error(
                    m,
                    "`Code.bind` failed, it contains an out-of-scope join point",
                );
            }
            Ok(c.clone())
        }
        CodeView::Unreach { r#type } => {
            // An auxiliary parameter gives `f`'s result a type.
            let aux = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                r#type.clone(),
                false,
            )?;
            let k = f(m, aux.fvar_id().clone())?;
            let type_new = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                k.clone(),
            )?;
            crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                &k,
            )?;
            crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                &aux,
            )?;
            Ok(Code::unreach(type_new))
        }
        CodeView::Oset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::Del { k, .. }
        | CodeView::SetTag { k, .. } => {
            let k = bind_go(m, pu, k, f, jps)?;
            Ok(crate::compiler::lcnf::basic_ports::entries::update_cont_imp(pu, c.clone(), k))
        }
    }
}

/// `mkNewParams`: a parameter per arrow of `type` (head-beta-reducing the codomain).
pub(crate) fn mk_new_params(m: &mut CompilerM<'_>, pu: Purity, ty: &Expr) -> Res<Vec<Param>> {
    mk_new_params_go(m, pu, ty, Vec::new(), Vec::new())
}

/// `mkNewParams.go type xs ps`.
fn mk_new_params_go(
    m: &mut CompilerM<'_>,
    pu: Purity,
    ty: &Expr,
    xs: Vec<Expr>,
    ps: Vec<Param>,
) -> Res<Vec<Param>> {
    let mut ty = ty.clone();
    let mut xs = xs;
    let mut ps = ps;
    loop {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(xs.clone()),
            );
            let borrowed =
                crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(&d);
            let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
                d,
                borrowed,
            )?;
            xs.push(Expr::fvar(p.fvar_id().clone()));
            ps.push(p);
            let b = body.clone();
            ty = b;
            continue;
        }
        let t = slean_leanobj::instantiate::instantiate_rev(&ty, &LArray::from_vec(xs.clone()));
        let t2 = crate::data::vocab::expr2::head_beta(t.clone());
        if !slean_rt::containers::key::Key::key_eq(&t2, &t) {
            ty = t2;
            xs.clear();
            continue;
        }
        return Ok(ps);
    }
}

/// `isEtaExpandCandidateCore`.
pub(crate) fn is_eta_expand_candidate(ty: &Expr, params: &LArray<Param>) -> bool {
    let arity = crate::compiler::lcnf::types::entries::get_arrow_arity(ty.clone());
    arity.to_u64().map_or(true, |a| a as usize > params.len())
}

/// `etaExpandCore type params value`: `params` extended to `type`'s arity, `value` applied to the
/// new parameters at each `return`.
fn eta_expand_core(
    m: &mut CompilerM<'_>,
    ty: &Expr,
    params: &LArray<Param>,
    value: &Code,
) -> Res<(LArray<Param>, Code)> {
    let xs0: LArray<Expr> = params
        .iter()
        .map(|p| Expr::fvar(p.fvar_id().clone()))
        .collect();
    let value_type =
        crate::compiler::lcnf::types::entries::instantiate_forall(m.inner_mut(), ty.clone(), &xs0)?;
    let ps_new = mk_new_params(m, Purity::Pure, &value_type)?;
    let params: LArray<Param> = params
        .iter()
        .cloned()
        .chain(ps_new.iter().cloned())
        .collect();
    let xs: LArray<lean_types::lean::compiler::lcnf::basic::Arg> = ps_new
        .iter()
        .map(|p| lean_types::lean::compiler::lcnf::basic::Arg::fvar(p.fvar_id().clone()))
        .collect();
    let value = code_bind(m, Purity::Pure, value, &mut |m, fvar_id| {
        let value = LetValue::fvar(fvar_id, xs.clone());
        let aux = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
            m,
            Purity::Pure,
            value,
            eta_prefix(),
        )?;
        Ok(Code::r#let(
            aux.clone(),
            Code::r#return(aux.fvar_id().clone()),
        ))
    })?;
    Ok((params, value))
}

/// `etaExpandCore? type params value`.
fn eta_expand_core_q(
    m: &mut CompilerM<'_>,
    ty: &Expr,
    params: &LArray<Param>,
    value: &Code,
) -> Res<Option<(LArray<Param>, Code)>> {
    if is_eta_expand_candidate(ty, params) {
        Ok(Some(eta_expand_core(m, ty, params, value)?))
    } else {
        Ok(None)
    }
}

/// `FunDecl.etaExpand`.
pub(crate) fn fun_decl_eta_expand(m: &mut CompilerM<'_>, decl: FunDecl) -> Res<FunDecl> {
    let Some((params, value)) = eta_expand_core_q(m, decl.r#type(), decl.params(), decl.value())?
    else {
        return Ok(decl);
    };
    let ty = decl.r#type().clone();
    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        Purity::Pure,
        decl,
        ty,
        params,
        value,
    )
}

/// `Decl.etaExpand`.
fn decl_eta_expand(
    m: &mut CompilerM<'_>,
    decl: lean_types::lean::compiler::lcnf::basic::Decl,
) -> Res<lean_types::lean::compiler::lcnf::basic::Decl> {
    use lean_types::lean::compiler::lcnf::basic::{
        DeclApi, DeclValue, DeclValueView, SignatureApi,
    };
    let code = match decl.value().view() {
        DeclValueView::Code { code } => code.clone(),
        _ => return Ok(decl),
    };
    let sig = decl.to_signature().clone();
    let Some((params, new_code)) = eta_expand_core_q(m, sig.r#type(), sig.params(), &code)? else {
        return Ok(decl);
    };
    Ok(decl
        .with_to_signature(sig.with_params(params))
        .with_value(DeclValue::code(new_code)))
}

/// The `_x` prefix of `etaExpandCore`'s `mkAuxLetDecl`.
pub(crate) fn eta_prefix() -> lean_types::init::prelude::Name {
    crate::compiler::closed!(
        lean_types::init::prelude::Name,
        lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            LString::new("_x")
        )
    )
}

lean_obj::import! {
    pub pap fn reader_t_lam_0_pap(f: lean_obj::Obj, ctx: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0" / 3;
    pub pap fn reader_t_lam_1_pap(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed" / 5;
    pub pap fn state_ref_t_lam_0_pap(f: lean_obj::Obj, sref: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0" / 3;
    pub pap fn state_ref_t_lam_1_pap(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed" / 5;
    pub pap fn compiler_m_code_bind_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_CompilerM_codeBind___boxed" / 8;
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::lean::compiler::lcnf::basic::Decl;
    use lean_types::lean::compiler::lcnf::bind::MonadCodeBind;

    /// A Lean `FVarId → CompilerM (Code pu)` closure as the Rust continuation.
    /// `lean_cont` for this module's other entries.
    pub(crate) fn lean_cont_pub(f: Obj) -> impl FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code> {
        lean_cont(f)
    }

    fn lean_cont(f: Obj) -> impl FnMut(&mut CompilerM<'_>, FVarId) -> Res<Code> {
        move |m, fvar_id| {
            Closure::from_obj(f.clone())
                .call(m, vec![fvar_id.into_obj()])
                .map(Code::from_obj)
                .map_err(Exception::from_obj)
        }
    }

    /// `Code.bind c f`: `MonadCodeBind.codeBind c f` (the one-field class is its function).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.bind", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed, repr(x1 = u8))]
    pub fn code_bind(pu: Purity, inst: MonadCodeBind<Obj>, c: Code, f: Obj) -> Obj {
        Closure::from_obj(inst.into_obj()).apply(vec![Obj::boxed(pu as usize), c.into_obj(), f])
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.CompilerM.codeBind", boxed, repr(x0 = u8))]
    pub fn compiler_m_code_bind(m: &mut CompilerM<'_>, pu: Purity, c: Code, f: Obj) -> Res<Code> {
        super::code_bind(m, pu, &c, &mut lean_cont(f))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkNewParams", boxed, repr(x0 = u8))]
    pub fn mk_new_params(m: &mut CompilerM<'_>, pu: Purity, ty: Expr) -> Res<LArray<Param>> {
        super::mk_new_params(m, pu, &ty).map(LArray::from_vec)
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Bind.0.Lean.Compiler.LCNF.mkNewParams.go", boxed, repr(x0 = u8))]
    pub fn mk_new_params_go(
        m: &mut CompilerM<'_>,
        pu: Purity,
        ty: Expr,
        xs: LArray<Expr>,
        ps: LArray<Param>,
    ) -> Res<LArray<Param>> {
        super::mk_new_params_go(
            m,
            pu,
            &ty,
            xs.iter().cloned().collect(),
            ps.iter().cloned().collect(),
        )
        .map(LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.isEtaExpandCandidateCore", boxed)]
    pub fn is_eta_expand_candidate_core(ty: Expr, params: &LArray<Param>) -> bool {
        super::is_eta_expand_candidate(&ty, params)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.isEtaExpandCandidate", boxed)]
    pub fn fun_decl_is_eta_expand_candidate(decl: FunDecl) -> bool {
        super::is_eta_expand_candidate(decl.r#type(), decl.params())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.etaExpandCore", boxed)]
    pub fn eta_expand_core(
        m: &mut CompilerM<'_>,
        ty: Expr,
        params: LArray<Param>,
        value: Code,
    ) -> Res<lean_types::Prod<LArray<Param>, Code>> {
        let (ps, c) = super::eta_expand_core(m, &ty, &params, &value)?;
        Ok(lean_types::Prod::new(ps, c))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.etaExpandCore?", boxed)]
    pub fn eta_expand_core_q(
        m: &mut CompilerM<'_>,
        ty: Expr,
        params: LArray<Param>,
        value: Code,
    ) -> Res<lean_types::Option<lean_types::Prod<LArray<Param>, Code>>> {
        Ok(lean_types::Option::from_option(
            super::eta_expand_core_q(m, &ty, &params, &value)?
                .map(|(ps, c)| lean_types::Prod::new(ps, c)),
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.etaExpand", boxed)]
    pub fn fun_decl_eta_expand(m: &mut CompilerM<'_>, decl: FunDecl) -> Res<FunDecl> {
        super::fun_decl_eta_expand(m, decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.etaExpand", boxed)]
    pub fn decl_eta_expand(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        super::decl_eta_expand(m, decl)
    }

    /// `instMonadCodeBindReaderT`: `codeBind c f ctx := c.bind fun fvarId => f fvarId ctx`.
    /// `instMonadCodeBindCompilerM`: `CompilerM.codeBind` (a closed term).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instMonadCodeBindCompilerM",
        module = "Lean.Compiler.LCNF.Bind"
    )]
    pub fn inst_monad_code_bind_compiler_m() -> MonadCodeBind<Obj> {
        MonadCodeBind::from_obj(compiler_m_code_bind_pap().into_obj())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCodeBindReaderT", erased = [0, 1], red_arg(x2))]
    pub fn inst_monad_code_bind_reader_t(inst: MonadCodeBind<Obj>) -> MonadCodeBind<Obj> {
        MonadCodeBind::from_obj(reader_t_lam_1_pap(inst.into_obj()).into_obj())
    }

    /// `instMonadCodeBindReaderT._lam_0 f ctx fvarId`: `f fvarId ctx`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCodeBindReaderT._redArg._lam_0")]
    pub fn reader_t_lam_0(f: Obj, ctx: Obj, fvar_id: Obj) -> Obj {
        Closure::from_obj(f).apply(vec![fvar_id, ctx])
    }

    /// `instMonadCodeBindReaderT._lam_1 inst pu c f ctx`: `inst.codeBind c (fun fvarId => f fvarId ctx)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCodeBindReaderT._redArg._lam_1", boxed)]
    pub fn reader_t_lam_1(inst: Obj, pu: u8, c: Obj, f: Obj, ctx: Obj) -> Obj {
        let k = reader_t_lam_0_pap(f, ctx).into_obj();
        Closure::from_obj(inst).apply(vec![Obj::boxed(pu as usize), c, k])
    }

    /// `instMonadCodeBindStateRefT'OfSTWorld`: `codeBind c f sref := c.bind fun fvarId => f fvarId sref`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCodeBindStateRefT'OfSTWorld", erased = [0, 1, 2], red_arg(x4))]
    pub fn inst_monad_code_bind_state_ref_t(
        _w: lean_types::init::system::st::STWorld<Obj>,
        inst: MonadCodeBind<Obj>,
    ) -> MonadCodeBind<Obj> {
        MonadCodeBind::from_obj(state_ref_t_lam_1_pap(inst.into_obj()).into_obj())
    }

    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instMonadCodeBindStateRefT'OfSTWorld._redArg._lam_0"
    )]
    pub fn state_ref_t_lam_0(f: Obj, sref: Obj, fvar_id: Obj) -> Obj {
        Closure::from_obj(f).apply(vec![fvar_id, sref])
    }

    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instMonadCodeBindStateRefT'OfSTWorld._redArg._lam_1",
        boxed
    )]
    pub fn state_ref_t_lam_1(inst: Obj, pu: u8, c: Obj, f: Obj, sref: Obj) -> Obj {
        let k = state_ref_t_lam_0_pap(f, sref).into_obj();
        Closure::from_obj(inst).apply(vec![Obj::boxed(pu as usize), c, k])
    }
}

/// `CompilerM.codeBind.go pu f c` at Lean's ABI (`ReaderT FVarIdSet CompilerM`'s handle, spec 016
/// FR42): the reader's join points handed to this module's walk.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Bind.0.Lean.Compiler.LCNF.CompilerM.codeBind.go", boxed, repr(x0 = u8))]
pub fn code_bind_go_entry(
    r: &mut lean_types::monad::CodeBindM<'_>,
    pu: Purity,
    f: lean_obj::Obj,
    c: Code,
) -> Res<Code> {
    use slean_rt::containers::tree_set::TreeSetExt;
    let mut jps: FxHashSet<FKey> = r.ctx().foldl(FxHashSet::default(), |mut acc, k| {
        acc.insert(FKey(k.clone()));
        acc
    });
    let mut k = entries::lean_cont_pub(f);
    bind_go(r.inner_mut(), pu, &c, &mut k, &mut jps)
}
