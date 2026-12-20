//! Port of `Lean.Compiler.LCNF.ReduceArity` (`src/Lean/Compiler/LCNF/ReduceArity.lean`): moves a
//! declaration's body into `<name>._redArg`, which takes only the parameters the body uses, and
//! makes the declaration a call to it.

use crate::compiler::lcnf::basic::{
    FKey, FVarIdHashSet, alt_code, alt_update_code, code_update_alts, code_update_fun,
    code_update_let, map_mono_m,
};
use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::internalize::Internalize;
use crate::core::rt::message::ToMessageData;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, Decl, DeclValue, DeclValueView, LetValue, LetValueView, Param,
    Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use rustc_hash::FxHashSet;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::hash_set::HashSetExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `FindUsed`'s parameter set (`Context.params`, only queried): a Rust set for the pass, or Lean's
/// `FVarIdSet` when an entry over `FindUsedM` runs on the context it was given.
enum Params {
    Rust(FxHashSet<FKey>),
    Lean(lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>),
}

impl Params {
    fn contains(&self, f: &FVarId) -> bool {
        use slean_rt::containers::tree_set::TreeSetExt;
        match self {
            Params::Rust(s) => s.contains(&FKey(f.clone())),
            Params::Lean(s) => s.contains(
                |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
                f,
            ),
        }
    }
}

/// `FindUsed`: the parameters of `decl` its body uses. `used` is Lean's set, whose order the trace
/// shows.
struct FindUsed<'d> {
    decl: &'d Decl,
    params: Params,
    used: FVarIdHashSet,
}

impl FindUsed<'_> {
    /// `FindUsed.visitFVar`.
    fn visit_fvar(&mut self, fvar_id: &FVarId) {
        if self.params.contains(fvar_id) {
            let used = std::mem::replace(&mut self.used, FVarIdHashSet::empty());
            self.used = used.insert(fvar_id.clone());
        }
    }

    /// `FindUsed.visitArg`.
    fn visit_arg(&mut self, arg: &Arg) {
        if let ArgView::Fvar { fvar_id } = arg.view() {
            self.visit_fvar(fvar_id);
        }
    }

    /// `FindUsed.visitLetValue`.
    fn visit_let_value(&mut self, e: &LetValue) {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => {}
            LetValueView::Proj {
                r#struct: fvar_id, ..
            } => self.visit_fvar(fvar_id),
            LetValueView::Fvar { fvar_id, args } => {
                self.visit_fvar(fvar_id);
                for a in args.iter() {
                    self.visit_arg(a);
                }
            }
            LetValueView::Const {
                decl_name, args, ..
            } => {
                let params = self.decl.to_signature().params().clone();
                if decl_name.key_eq(self.decl.to_signature().name()) {
                    for (param, arg) in params.iter().zip(args.iter()) {
                        if let ArgView::Fvar { fvar_id } = arg.view()
                            && !fvar_id.key_eq(param.fvar_id())
                        {
                            self.visit_fvar(fvar_id);
                        }
                    }
                    // Over-application.
                    for arg in args.iter().skip(params.len()) {
                        self.visit_arg(arg);
                    }
                    // Partial application: the missing parameters count as used (no eta).
                    for param in params.iter().skip(args.len()) {
                        self.visit_fvar(param.fvar_id());
                    }
                } else {
                    for a in args.iter() {
                        self.visit_arg(a);
                    }
                }
            }
            _ => unreachable!("FindUsed.visitLetValue: an impure value in pure code"),
        }
    }

    /// `FindUsed.visit`: the last call of each case is a tail call.
    fn visit(&mut self, mut code: &Code) {
        loop {
            match code.view() {
                CodeView::Let { decl, k } => {
                    self.visit_let_value(decl.value());
                    code = k;
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    self.visit(decl.value());
                    code = k;
                }
                CodeView::Cases { cases } => {
                    self.visit_fvar(cases.discr());
                    for alt in cases.alts().iter() {
                        self.visit(alt_code(alt));
                    }
                    return;
                }
                CodeView::Jmp { args, .. } => {
                    for a in args.iter() {
                        self.visit_arg(a);
                    }
                    return;
                }
                CodeView::Return { fvar_id } => {
                    self.visit_fvar(fvar_id);
                    return;
                }
                CodeView::Unreach { .. } => return,
                _ => unreachable!("FindUsed.visit: impure code"),
            }
        }
    }
}

/// `Lean.Compiler.LCNF.FindUsed.collectUsedParams`.
fn collect_used_params(decl: &Decl) -> FVarIdHashSet {
    let params = decl
        .to_signature()
        .params()
        .iter()
        .map(|p| FKey(p.fvar_id().clone()))
        .collect();
    let mut f = FindUsed {
        decl,
        params: Params::Rust(params),
        used: FVarIdHashSet::empty(),
    };
    if let DeclValueView::Code { code } = decl.value().view() {
        f.visit(code);
    }
    f.used
}

/// `ReduceArity.Context`.
struct Reduce {
    decl_name: Name,
    aux_decl_name: Name,
    param_mask: Vec<bool>,
    all_unused: bool,
}

impl Reduce {
    /// `ReduceArity.reduce`. A `let`'s declaration is updated before its continuation is reduced;
    /// the spine is walked here with the pending rebuilds on a stack.
    fn reduce(&self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, lean_types::lean::compiler::lcnf::basic::LetDecl),
            Fun(Code, lean_types::lean::compiler::lcnf::basic::FunDecl),
        }
        let mut pending = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            let next = match c.view() {
                CodeView::Let { decl, k } => {
                    let decl2 = match decl.value().view() {
                        LetValueView::Const {
                            decl_name, args, ..
                        } if decl_name.key_eq(&self.decl_name) => {
                            let args_new: LArray<Arg> = if self.all_unused {
                                // `#[.erased] ++ args.drop mask.size`: over-application kept.
                                std::iter::once(Arg::erased())
                                    .chain(args.iter().skip(self.param_mask.len()).cloned())
                                    .collect()
                            } else {
                                args.iter()
                                    .enumerate()
                                    .filter(|(i, _)| {
                                        self.param_mask.get(*i).copied().unwrap_or(true)
                                    })
                                    .map(|(_, a)| a.clone())
                                    .collect()
                            };
                            let value = LetValue::r#const(
                                self.aux_decl_name.clone(),
                                List::nil(),
                                args_new,
                            );
                            crate::compiler::lcnf::compiler_m_ports::entries::let_decl_update_value(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                                decl.clone(),
                                value,
                            )?
                        }
                        _ => decl.clone(),
                    };
                    pending.push(Pending::Let(c.clone(), decl2));
                    k.clone()
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    let value = self.reduce(m, decl.value())?;
                    let decl2 =
                        crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            decl.clone(),
                            decl.r#type().clone(),
                            decl.params().clone(),
                            value,
                        )?;
                    pending.push(Pending::Fun(c.clone(), decl2));
                    k.clone()
                }
                CodeView::Cases { cases } => {
                    let alts = map_mono_m(cases.alts(), |alt| {
                        Ok(alt_update_code(alt, self.reduce(m, alt_code(alt))?))
                    })?;
                    break code_update_alts(&c, alts);
                }
                CodeView::Unreach { .. } | CodeView::Jmp { .. } | CodeView::Return { .. } => {
                    break c.clone();
                }
                _ => unreachable!("ReduceArity.reduce: impure code"),
            };
            c = next;
        };
        while let Some(p) = pending.pop() {
            k = match p {
                Pending::Let(node, decl) => code_update_let(&node, decl, k),
                Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }
}

/// `Lean.Compiler.LCNF.mkForallFVars` (InferType) over an empty `LocalContext`: the binder names
/// and types come from the LCNF local context (`LCNF.getBinderName`, `LCNF.getType`).
pub(crate) fn mk_forall_params(
    m: &mut CompilerM<'_>,
    params: &LArray<Param>,
    ty: Expr,
) -> Res<Expr> {
    let xs: LArray<Expr> = params
        .iter()
        .map(|p| Expr::fvar(p.fvar_id().clone()))
        .collect();
    let n = Nat::from_u64(xs.len() as u64);
    let mut b = slean_leanobj::abstract_::abstract_range(&ty, &n, &xs);
    let ps: Vec<Param> = params.iter().cloned().collect();
    for (i, p) in ps.iter().enumerate().rev() {
        let name = crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(
            m,
            p.fvar_id().clone(),
        )?;
        let t = crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, p.fvar_id().clone())?;
        let t = slean_leanobj::abstract_::abstract_range(&t, &Nat::from_u64(i as u64), &xs);
        b = Expr::forall_e(name, t, b, BinderInfo::Default);
    }
    Ok(b)
}

/// `Lean.Compiler.LCNF.Decl.reduceArity`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.reduceArity", boxed)]
pub fn decl_reduce_arity(m: &mut CompilerM<'_>, decl: Decl) -> Res<LArray<Decl>> {
    let code = match decl.value().view() {
        DeclValueView::Code { code } => code.clone(),
        DeclValueView::Extern { .. } => return Ok(LArray::from_vec(vec![decl])),
    };
    let sig = decl.to_signature().clone();
    if sig.params().is_empty() {
        return Ok(LArray::from_vec(vec![decl]));
    }
    let used = collect_used_params(&decl);
    // v4.33 and v4.34 also leave a declaration that uses none of its parameters alone (it would
    // become a constant); v4.35 on gives it a dummy `void` parameter instead.
    if used.size() == sig.params().len() || false {
        return Ok(LArray::from_vec(vec![decl]));
    }
    // With every parameter unused, a dummy `void` parameter keeps the declaration a function.
    let all_unused = used.is_empty();
    crate::core::rt::trace::trace(
        &mut CompilerTrace(m),
        &Name::str(
            Name::str(Name::anonymous(), LString::new("Compiler")),
            LString::new("reduceArity"),
        ),
        || {
            let fvars: Vec<MessageData> = used.fold(Vec::new(), |mut acc, k| {
                acc.push(Expr::fvar(k.clone()).to_message_data());
                acc
            });
            let list = crate::data::vocab::message::message_of_list(List::from_vec(fvars));
            crate::m!(sig.name().clone(), ", used params: ", list)
        },
    )?;
    let mask: Vec<bool> = sig
        .params()
        .iter()
        .map(|p| used.contains(p.fvar_id()))
        .collect();
    // `decl.name ++ `_redArg` (`Name.append`: before the macro scopes of a hygienic name).
    let aux_name = slean_init::core_data::init::prelude::name_append(
        sig.name().clone(),
        Name::str(Name::anonymous(), LString::new("_redArg")),
    );
    let unused_params: LArray<Param> = sig
        .params()
        .iter()
        .filter(|p| !used.contains(p.fvar_id()))
        .cloned()
        .collect();
    // `mkAuxDecl`.
    let aux_decl = {
        let params: LArray<Param> = if all_unused {
            let dummy = crate::compiler::closed!(
                Name,
                Name::str(Name::anonymous(), LString::new("_dummy"))
            );
            let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                dummy,
                crate::lean_globals::lean::compiler::lcnf::types::VOID
                    .get()
                    .clone(),
                false,
            )?;
            LArray::from_vec(vec![p])
        } else {
            sig.params()
                .iter()
                .filter(|p| used.contains(p.fvar_id()))
                .cloned()
                .collect()
        };
        let reduce = Reduce {
            decl_name: sig.name().clone(),
            aux_decl_name: aux_name.clone(),
            param_mask: mask.clone(),
            all_unused,
        };
        let value = DeclValue::code(reduce.reduce(m, &code)?);
        let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            code.clone(),
        )?;
        let ty = mk_forall_params(m, &params, ty)?;
        let aux_sig = sig
            .clone()
            .with_name(aux_name.clone())
            .with_level_params(List::nil())
            .with_type(ty)
            .with_params(params);
        let aux_decl = decl.clone().with_to_signature(aux_sig).with_value(value);
        crate::compiler::lcnf::phase_ext::decl_save_mono(m.inner_mut(), aux_decl.clone())?;
        aux_decl
    };
    // `updateDecl |>.run' {}`.
    let decl = {
        let mut i = Internalize {
            m: &mut *m,
            pu: Purity::Pure,
            subst: HashMapExt::empty(),
            unique_idents: false,
            renumber: None,
        };
        let params: LArray<Param> = sig
            .params()
            .iter()
            .map(|p| i.internalize_param(p))
            .collect();
        let args: LArray<Arg> = if all_unused {
            LArray::from_vec(vec![Arg::erased()])
        } else {
            mask.iter()
                .zip(params.iter())
                .filter(|(used, _)| **used)
                .map(|(_, p)| Arg::fvar(p.fvar_id().clone()))
                .collect()
        };
        let x = crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_x")));
        let let_decl = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            LetValue::r#const(aux_name.clone(), List::nil(), args),
            x,
        )?;
        let value = DeclValue::code(Code::r#let(
            let_decl.clone(),
            Code::r#return(let_decl.fvar_id().clone()),
        ));
        let inline = crate::compiler::closed!(
            lean_types::Option<Boxed<InlineAttributeKind>>,
            lean_types::Option::some(Boxed::new(InlineAttributeKind::Inline))
        );
        let decl = decl
            .with_to_signature(sig.clone().with_params(params))
            .with_value(value)
            .with_inline_attr_q(inline)
            .with_recursive(false);
        crate::compiler::lcnf::phase_ext::decl_save_mono(m.inner_mut(), decl.clone())?;
        decl
    };
    crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        &unused_params,
    )?;
    Ok(LArray::from_vec(vec![aux_decl, decl]))
}

/// `reduceArity.run` (`reduceArity._lam_0`): `decls.foldlM (init := #[]) fun decls decl =>
/// return decls ++ (← decl.reduceArity)`. Its first argument is the fold's initial capacity (`0`),
/// which the compiled closure fixes.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.reduceArity._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn reduce_arity_lam_0(
    m: &mut CompilerM<'_>,
    capacity: &lean_obj::Obj,
    decls: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let capacity = Nat::cast_ref(capacity).to_u64().map_or(0, |n| n as usize);
    let decls = LArray::<Decl>::cast_ref(decls);
    let mut out: Vec<Decl> = Vec::with_capacity(capacity);
    for d in decls.iter() {
        let more = decl_reduce_arity(m, d.clone())?;
        out.extend(more.iter().cloned());
    }
    Ok(LArray::from_vec(out).into_obj())
}

lean_obj::import! {
    /// `reduceArity._lam_0` as a closure over its exported entry, its capacity argument fixed
    /// (`reduceArity.run`).
    pub pap fn reduce_arity_run_closure(capacity: Nat) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_reduceArity___lam__0___boxed" / 7;
}

/// `reduceArity : Pass`: from and to the mono phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.reduceArity",
    module = "Lean.Compiler.LCNF.ReduceArity"
)]
pub fn reduce_arity() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Mono,
        Phase::Mono,
        false,
        Name::str(Name::anonymous(), LString::new("reduceArity")),
        lean_obj::Value::into_obj(reduce_arity_run_closure(Nat::small(0))),
    )
}

/// Port entries of `FindUsed`'s functions over `FindUsedM` and `ReduceArity.reduce` over
/// `ReduceArityM`, run on the context and state they are given.
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::reduce_arity::State as FindUsedState;
    use lean_types::monad::{FindUsedM, ReduceArityM};

    /// The pass on the handle's `decl` and `params` and its state's `used` set, written back.
    fn with_find_used(m: &mut FindUsedM<'_>, run: impl FnOnce(&mut FindUsed<'_>)) -> Res<()> {
        let ctx = m.ctx().clone();
        let used = m.with_state(|s| FVarIdHashSet::from_obj(lean_obj::Value::as_obj(s).clone()));
        let mut f = FindUsed {
            decl: ctx.decl(),
            params: Params::Lean(ctx.params().clone()),
            used,
        };
        run(&mut f);
        let used = f.used;
        m.state()
            .update(|_| FindUsedState::from_obj(used.into_obj()));
        Ok(())
    }

    /// `FindUsed.visitFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FindUsed.visitFVar", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn visit_fvar(m: &mut FindUsedM<'_>, fvar_id: FVarId) -> Res<()> {
        with_find_used(m, |f| f.visit_fvar(&fvar_id))
    }

    /// `FindUsed.visitArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FindUsed.visitArg", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn visit_arg(m: &mut FindUsedM<'_>, arg: Arg) -> Res<()> {
        with_find_used(m, |f| f.visit_arg(&arg))
    }

    /// `FindUsed.visitLetValue e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FindUsed.visitLetValue", boxed)]
    pub fn visit_let_value(m: &mut FindUsedM<'_>, e: LetValue) -> Res<()> {
        with_find_used(m, |f| f.visit_let_value(&e))
    }

    /// `FindUsed.visit code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FindUsed.visit", boxed)]
    pub fn visit(m: &mut FindUsedM<'_>, code: Code) -> Res<()> {
        with_find_used(m, |f| f.visit(&code))
    }

    /// `FindUsed.collectUsedParams decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FindUsed.collectUsedParams", boxed)]
    pub fn collect_used_params(_m: &mut CompilerM<'_>, decl: Decl) -> Res<FVarIdHashSet> {
        Ok(super::collect_used_params(&decl))
    }

    /// `ReduceArity.reduce code`, on the handle's `Context`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ReduceArity.reduce", boxed)]
    pub fn reduce(m: &mut ReduceArityM<'_>, code: Code) -> Res<Code> {
        let ctx = m.ctx().clone();
        let r = Reduce {
            decl_name: ctx.decl_name().clone(),
            aux_decl_name: ctx.aux_decl_name().clone(),
            param_mask: ctx.param_mask().iter().map(|b| b.get()).collect(),
            all_unused: ctx.all_unused(),
        };
        r.reduce(m.inner_mut(), &code)
    }
}
