//! Port of `Lean.Compiler.LCNF.Internalize` (`src/Lean/Compiler/LCNF/Internalize.lean`): gives
//! the free variables of code fresh ids, storing their declarations in the local context.

use crate::compiler::lcnf::basic::{
    alt_code, arg_update_type, let_value_update_args, let_value_update_box, let_value_update_fvar,
    let_value_update_is_shared, let_value_update_proj, let_value_update_reset,
    let_value_update_reuse, let_value_update_unbox,
};
use crate::compiler::lcnf::compiler_m::{
    FVarSubst, NormFVarResult, find_param, mk_fresh_fvar_id, mk_return_erased, next_idx,
    norm_arg_imp,
};
use crate::compiler::lcnf::overlay::OverlayMap;
use crate::core::rt::views::ExprUpdate;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue,
    DeclValueView, FunDecl, LetDecl, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

type Res<T> = Result<T, Exception>;

/// `InternalizeM pu := ReaderT Context (StateRefT (FVarSubst pu) CompilerM)`: the substitution is
/// the run's own (`run'` drops it), the context its `uniqueIdents`.
pub(crate) struct Internalize<'m, 'a> {
    pub(crate) m: &'m mut CompilerM<'a>,
    pub(crate) pu: Purity,
    pub(crate) subst: Subst,
    pub(crate) unique_idents: bool,
    /// `normalizeFVarIds`' run ([`normalize`]), when it is one.
    pub(crate) renumber: Option<Renumbering>,
}

/// `normalizeFVarIds`' internalization (`CompilerM.run` from an empty state, under a name
/// generator `_uniq` from 1, the caller's generator restored afterwards), done in place: the fresh
/// ids are numbered here, and the local context that run fills and drops is not filled; its one
/// reader, `findParam` of the parameters internalized, asks [`Renumbering::params`].
pub(crate) struct Renumbering {
    /// The next id's number under `_uniq`.
    next: u64,
    params: rustc_hash::FxHashSet<crate::compiler::lcnf::basic::FKey>,
    /// Binder names kept (spec 001 DEC-9, [`renumber_fvar_ids`]), not refreshed.
    keep_names: bool,
}

/// `InternalizeM`'s substitution: the caller's [`FVarSubst`] under the bindings this run adds (an
/// [`OverlayMap`]: a Rust map over the Lean one, its inserts replayed in order when the run hands
/// its substitution back to Lean, as `with_internalize_m` does).
pub(crate) type Subst = OverlayMap<Arg>;

impl OverlayMap<Arg> {
    /// `normFVarImp s fvarId (translator := true)`: one lookup, no chasing.
    fn norm_fvar(&self, fvar_id: &FVarId) -> NormFVarResult {
        match self.find(fvar_id) {
            Some(arg) => match arg.view() {
                ArgView::Fvar { fvar_id: f } => NormFVarResult::Fvar(f.clone()),
                // Types and type formers are only hints: erased in relevant positions.
                ArgView::Erased | ArgView::Type { .. } => NormFVarResult::Erased,
            },
            None => NormFVarResult::Fvar(fvar_id.clone()),
        }
    }

    /// `normArgImp s arg (translator := true)`.
    fn norm_arg(&self, arg: &Arg) -> Arg {
        match arg.view() {
            ArgView::Erased => arg.clone(),
            ArgView::Fvar { fvar_id } => match self.find(fvar_id) {
                Some(new) => new.clone(),
                None => arg.clone(),
            },
            // A type argument normalizes its expression over the whole map.
            ArgView::Type { .. } => norm_arg_imp(&self.to_lean(), arg, true),
        }
    }
}
/// A declaration of the code spine, internalized, waiting for its continuation.
enum Frame {
    Let(LetDecl),
    Fun(FunDecl),
    Jp(FunDecl),
    Sset(FVarId, Nat, Nat, FVarId, Expr),
    Uset(FVarId, Nat, FVarId),
    Oset(FVarId, Nat, Arg),
    SetTag(FVarId, Nat),
    Inc(FVarId, Nat, bool, bool),
    Dec(FVarId, Nat, bool, bool, lean_types::Option<Nat>),
    Del(FVarId),
}

impl Internalize<'_, '_> {
    /// `refreshBinderName` (private).
    fn refresh_binder_name(&mut self, binder_name: &Name) -> Name {
        if self.renumber.as_ref().is_some_and(|r| r.keep_names) {
            return binder_name.clone();
        }
        match binder_name.view() {
            NameView::Num { pre, .. } => Name::num(pre.clone(), next_idx(self.m)),
            _ if self.unique_idents => Name::num(binder_name.clone(), next_idx(self.m)),
            _ => binder_name.clone(),
        }
    }

    /// `normFVar` (translator): the substitution's variable for `fvar_id`.
    fn norm_fvar(&self, fvar_id: &FVarId) -> NormFVarResult {
        self.subst.norm_fvar(fvar_id)
    }

    /// `mkNewFVarId` (private).
    fn mk_new_fvar_id(&mut self, fvar_id: &FVarId) -> FVarId {
        let fresh = match &mut self.renumber {
            Some(r) => {
                let n = r.next;
                r.next += 1;
                FVarId::mk(Name::num(uniq(), Nat::from_u64(n)))
            }
            None => mk_fresh_fvar_id(self.m),
        };
        self.subst.add(fvar_id.clone(), Arg::fvar(fresh.clone()));
        fresh
    }

    /// `internalizeExpr.goApp`.
    fn go_app(&mut self, e: &Expr) -> Expr {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.go_app(r#fn);
                let a = self.go(arg);
                e.update_app(f, a)
            }
            _ => self.go(e),
        }
    }

    /// `internalizeExpr.go`.
    fn go(&mut self, e: &Expr) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => match self.subst.find(fvar_id).cloned() {
                Some(arg) => match arg.view() {
                    // In LCNF, types cannot depend on let-bound variables.
                    ArgView::Fvar { fvar_id: f } => {
                        let is_param = match &self.renumber {
                            Some(r) => r
                                .params
                                .contains(&crate::compiler::lcnf::basic::FKey(f.clone())),
                            None => find_param(self.m, self.pu, f).is_some(),
                        };
                        if is_param {
                            Expr::fvar(f.clone())
                        } else {
                            crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                                .get()
                                .clone()
                        }
                    }
                    ArgView::Erased => {
                        crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                            .get()
                            .clone()
                    }
                    ArgView::Type { expr } => expr.clone(),
                },
                None => e.clone(),
            },
            ExprView::Lit { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Mvar { .. }
            | ExprView::Bvar { .. } => e.clone(),
            ExprView::App { r#fn, arg } => {
                let f = self.go_app(r#fn);
                let a = self.go(arg);
                // `Expr.headBeta`, slean-data's port called in place (most applications are no
                // beta redex, and this was a Lean ABI call per application).
                crate::data::vocab::expr2::head_beta(e.update_app(f, a))
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.go(expr);
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.go(r#struct);
                e.update_proj(b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.go(binder_type);
                let b = self.go(body);
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.go(binder_type);
                let b = self.go(body);
                e.update_lambda(d, b)
            }
            ExprView::LetE { .. } => crate::compiler::panic_at(
                Expr::bvar(Nat::from_u64(0)),
                "_private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.internalizeExpr.go",
                "Lean.Compiler.LCNF.Internalize",
                88,
                20,
                "unreachable code has been reached",
            ),
        }
    }

    /// `internalizeExpr` (private): impure types have no free variables.
    pub(crate) fn internalize_expr(&mut self, e: &Expr) -> Expr {
        if self.pu == Purity::Impure {
            return e.clone();
        }
        self.go(e)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeParam`.
    pub(crate) fn internalize_param(&mut self, p: &Param) -> Param {
        let binder_name = self.refresh_binder_name(p.binder_name());
        let ty = self.internalize_expr(p.r#type());
        let fvar_id = self.mk_new_fvar_id(p.fvar_id());
        let p = Param::mk(fvar_id, binder_name, ty, p.borrow());
        match &mut self.renumber {
            Some(r) => {
                r.params
                    .insert(crate::compiler::lcnf::basic::FKey(p.fvar_id().clone()));
            }
            None => {
                let pu = self.pu;
                crate::compiler::lcnf::lctx_store::add_param(self.m, pu, p.clone());
            }
        }
        p
    }

    /// `ps.mapM internalizeParam` (`Array.mapMUnsafe`: the array itself when empty).
    fn internalize_params(&mut self, ps: &LArray<Param>) -> LArray<Param> {
        if ps.is_empty() {
            return ps.clone();
        }
        let v: Vec<Param> = ps.iter().map(|p| self.internalize_param(p)).collect();
        LArray::from_vec(v)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeArg`.
    pub(crate) fn internalize_arg(&mut self, arg: &Arg) -> Arg {
        match arg.view() {
            ArgView::Fvar { fvar_id } => match self.subst.find(fvar_id) {
                Some(new) => new.clone(),
                None => arg.clone(),
            },
            ArgView::Type { expr } => {
                let e = self.internalize_expr(expr);
                arg_update_type(arg, e)
            }
            ArgView::Erased => arg.clone(),
        }
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeArgs` (`Array.mapMUnsafe`).
    pub(crate) fn internalize_args(&mut self, args: &LArray<Arg>) -> LArray<Arg> {
        if args.is_empty() {
            return args.clone();
        }
        let v: Vec<Arg> = args.iter().map(|a| self.internalize_arg(a)).collect();
        LArray::from_vec(v)
    }

    /// `internalizeLetValue` (private).
    fn internalize_let_value(&mut self, e: &LetValue) -> LetValue {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => e.clone(),
            LetValueView::Proj {
                r#struct: fvar_id, ..
            }
            | LetValueView::Oproj { var: fvar_id, .. }
            | LetValueView::Sproj { var: fvar_id, .. }
            | LetValueView::Uproj { var: fvar_id, .. } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_proj(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Const { args, .. }
            | LetValueView::Fap { args, .. }
            | LetValueView::Pap { args, .. }
            | LetValueView::Ctor { args, .. } => {
                let args = self.internalize_args(args);
                let_value_update_args(e, args)
            }
            LetValueView::Fvar { fvar_id, args } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => {
                    let args = self.internalize_args(args);
                    let_value_update_fvar(e, f, args)
                }
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Reset { n, var } => match self.norm_fvar(var) {
                NormFVarResult::Fvar(f) => let_value_update_reset(e, n.clone(), f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => match self.norm_fvar(var) {
                NormFVarResult::Fvar(f) => {
                    let args = self.internalize_args(args);
                    let_value_update_reuse(e, f, i.clone(), update_header, args)
                }
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Unbox { fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_unbox(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::Box { ty, fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_box(e, ty.clone(), f),
                NormFVarResult::Erased => LetValue::erased(),
            },
            LetValueView::IsShared { fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => let_value_update_is_shared(e, f),
                NormFVarResult::Erased => LetValue::erased(),
            },
        }
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeLetDecl`.
    pub(crate) fn internalize_let_decl(&mut self, decl: &LetDecl) -> LetDecl {
        let binder_name = self.refresh_binder_name(decl.binder_name());
        let ty = self.internalize_expr(decl.r#type());
        let value = self.internalize_let_value(decl.value());
        let fvar_id = self.mk_new_fvar_id(decl.fvar_id());
        let decl = LetDecl::mk(fvar_id, binder_name, ty, value);
        if self.renumber.is_none() {
            let pu = self.pu;
            crate::compiler::lcnf::lctx_store::add_let_decl(self.m, pu, decl.clone());
        }
        decl
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeFunDecl`.
    pub(crate) fn internalize_fun_decl(&mut self, decl: &FunDecl) -> Res<FunDecl> {
        let ty = self.internalize_expr(decl.r#type());
        let binder_name = self.refresh_binder_name(decl.binder_name());
        let params = self.internalize_params(decl.params());
        let value = self.internalize_code(decl.value())?;
        let fvar_id = self.mk_new_fvar_id(decl.fvar_id());
        let decl = FunDecl::mk(fvar_id, binder_name, params, ty, value);
        if self.renumber.is_none() {
            let pu = self.pu;
            crate::compiler::lcnf::lctx_store::add_fun_decl(self.m, pu, decl.clone());
        }
        Ok(decl)
    }

    /// `Lean.Compiler.LCNF.Internalize.internalizeCode`. Each case internalizes its declaration
    /// before its continuation; the spine is walked here with the internalized declarations kept
    /// on a stack, and the code is rebuilt from the end.
    pub(crate) fn internalize_code(&mut self, code: &Code) -> Res<Code> {
        let mut frames: Vec<Frame> = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            let next = match c.view() {
                CodeView::Let { decl, k } => {
                    frames.push(Frame::Let(self.internalize_let_decl(decl)));
                    k.clone()
                }
                CodeView::Fun { decl, k } => {
                    frames.push(Frame::Fun(self.internalize_fun_decl(decl)?));
                    k.clone()
                }
                CodeView::Jp { decl, k } => {
                    frames.push(Frame::Jp(self.internalize_fun_decl(decl)?));
                    k.clone()
                }
                CodeView::Return { fvar_id } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => break Code::r#return(f),
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Jmp { fvar_id, args } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        let args = self.internalize_args(args);
                        break Code::jmp(f, args);
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Unreach { r#type } => break Code::unreach(self.internalize_expr(r#type)),
                CodeView::Cases { cases } => match self.norm_fvar(cases.discr()) {
                    NormFVarResult::Fvar(discr) => {
                        let result_type = self.internalize_expr(cases.result_type());
                        let alts = self.internalize_alts(cases.alts())?;
                        break Code::cases(Cases::mk(
                            cases.type_name().clone(),
                            result_type,
                            discr,
                            alts,
                        ));
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Sset {
                    fvar_id,
                    i,
                    offset,
                    y,
                    ty,
                    k,
                } => match (self.norm_fvar(fvar_id), self.norm_fvar(y)) {
                    (NormFVarResult::Fvar(f), NormFVarResult::Fvar(y)) => {
                        let ty = self.internalize_expr(ty);
                        frames.push(Frame::Sset(f, i.clone(), offset.clone(), y, ty));
                        k.clone()
                    }
                    _ => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Uset { fvar_id, i, y, k } => {
                    match (self.norm_fvar(fvar_id), self.norm_fvar(y)) {
                        (NormFVarResult::Fvar(f), NormFVarResult::Fvar(y)) => {
                            frames.push(Frame::Uset(f, i.clone(), y));
                            k.clone()
                        }
                        _ => break mk_return_erased(self.m, self.pu)?,
                    }
                }
                CodeView::Oset { fvar_id, i, y, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        let y = self.subst.norm_arg(y);
                        frames.push(Frame::Oset(f, i.clone(), y));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::SetTag { fvar_id, cidx, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::SetTag(f, cidx.clone()));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Inc {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    k,
                } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Inc(f, n.clone(), check, persistent));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Dec {
                    fvar_id,
                    n,
                    check,
                    persistent,
                    objs_q,
                    k,
                } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Dec(f, n.clone(), check, persistent, objs_q.clone()));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
                CodeView::Del { fvar_id, k } => match self.norm_fvar(fvar_id) {
                    NormFVarResult::Fvar(f) => {
                        frames.push(Frame::Del(f));
                        k.clone()
                    }
                    NormFVarResult::Erased => break mk_return_erased(self.m, self.pu)?,
                },
            };
            c = next;
        };
        while let Some(frame) = frames.pop() {
            k = match frame {
                Frame::Let(d) => Code::r#let(d, k),
                Frame::Fun(d) => Code::fun(d, k),
                Frame::Jp(d) => Code::jp(d, k),
                Frame::Sset(f, i, offset, y, ty) => Code::sset(f, i, offset, y, ty, k),
                Frame::Uset(f, i, y) => Code::uset(f, i, y, k),
                Frame::Oset(f, i, y) => Code::oset(f, i, y, k),
                Frame::SetTag(f, cidx) => Code::set_tag(f, cidx, k),
                Frame::Inc(f, n, check, persistent) => Code::inc(f, n, check, persistent, k),
                Frame::Dec(f, n, check, persistent, objs) => {
                    Code::dec(f, n, check, persistent, objs, k)
                }
                Frame::Del(f) => Code::del(f, k),
            };
        }
        Ok(k)
    }

    /// `c.alts.mapM`: every alternative rebuilt (`Array.mapMUnsafe`: the array itself when empty).
    fn internalize_alts(&mut self, alts: &LArray<Alt>) -> Res<LArray<Alt>> {
        if alts.is_empty() {
            return Ok(alts.clone());
        }
        let mut v = Vec::with_capacity(alts.len());
        for alt in alts.iter() {
            v.push(match alt.view() {
                AltView::Alt {
                    ctor_name, params, ..
                } => {
                    let params = self.internalize_params(params);
                    let k = self.internalize_code(alt_code(alt))?;
                    Alt::alt(ctor_name.clone(), params, k)
                }
                AltView::Default { code } => Alt::default(self.internalize_code(code)?),
                AltView::CtorAlt { info, code } => {
                    Alt::ctor_alt(info.clone(), self.internalize_code(code)?)
                }
            });
        }
        Ok(LArray::from_vec(v))
    }

    /// `Decl.internalize.go`.
    pub(crate) fn internalize_decl(&mut self, decl: &Decl) -> Res<Decl> {
        let sig = decl.to_signature();
        let ty = self.internalize_expr(sig.r#type());
        let params = self.internalize_params(sig.params());
        let value = match decl.value().view() {
            DeclValueView::Code { code } => DeclValue::code(self.internalize_code(code)?),
            DeclValueView::Extern { .. } => decl.value().clone(),
        };
        let sig = sig.clone().with_type(ty).with_params(params);
        Ok(decl.clone().with_to_signature(sig).with_value(value))
    }

    /// `internalizeCodeDecl` for the declarations of pure code (`let`, `fun`, `jp`).
    pub(crate) fn internalize_code_decl(&mut self, d: &CodeDecl) -> Res<CodeDecl> {
        Ok(match d.view() {
            CodeDeclView::Let { decl } => CodeDecl::r#let(self.internalize_let_decl(decl)),
            CodeDeclView::Fun { decl } => CodeDecl::fun(self.internalize_fun_decl(decl)?),
            CodeDeclView::Jp { decl } => CodeDecl::jp(self.internalize_fun_decl(decl)?),
            _ => unreachable!("internalizeCodeDecl: an impure declaration in pure code"),
        })
    }
}

/// `Lean.Compiler.LCNF.Code.internalize`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.internalize", boxed, repr(x0 = u8))]
pub fn code_internalize(
    m: &mut CompilerM<'_>,
    pu: Purity,
    code: Code,
    s: lean_obj::Obj,
    unique_idents: bool,
) -> Res<Code> {
    let mut i = Internalize {
        m,
        pu,
        subst: Subst::over(FVarSubst::from_obj(s)),
        unique_idents,
        renumber: None,
    };
    i.internalize_code(&code)
}

/// `Lean.Compiler.LCNF.Decl.internalize`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.internalize", boxed, repr(x0 = u8))]
pub fn decl_internalize(
    m: &mut CompilerM<'_>,
    pu: Purity,
    decl: Decl,
    s: lean_obj::Obj,
    unique_idents: bool,
) -> Res<Decl> {
    let mut i = Internalize {
        m,
        pu,
        subst: Subst::over(FVarSubst::from_obj(s)),
        unique_idents,
        renumber: None,
    };
    i.internalize_decl(&decl)
}

/// `Lean.Compiler.LCNF.normalizeFVarIds decl` (`CoreM`): `decl` internalized (`CompilerM.run`, from
/// an empty state in the base phase) under a fresh name generator (`{}`: `_uniq` from 1); the
/// caller's generator is restored afterwards, as Lean's `try … finally` does.
#[lean_obj::lean_export("Lean.Compiler.LCNF.normalizeFVarIds", boxed, repr(x0 = u8))]
pub fn normalize_fvar_ids(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    decl: Decl,
) -> Res<Decl> {
    normalize(m, pu, decl, false)
}

/// spec 001 DEC-9: `decl`'s free variables numbered from the start, as [`normalize_fvar_ids`]
/// numbers them, its binder names (`_x.<N>`) kept: what slean saves where Lean saves a declaration
/// with the fresh ids it was made with (`Decl.saveBase`/`saveMono`/`saveImpure` from
/// `extractClosed`, `reduceArity`, `toMono`, `specialize`). Those ids follow everything the
/// module's elaboration drew from the name generator, which differs from run to run in slean;
/// the binder names follow the compiler's own count and are Lean's: renumbering them too made 303
/// slean-tests' `monoExt` entries differ from the reference's (`_x.1` for Lean's `_x.3`).
pub(crate) fn renumber_fvar_ids(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    decl: Decl,
) -> Res<Decl> {
    normalize(m, pu, decl, true)
}

/// `_uniq`, the empty name generator's prefix.
fn uniq() -> Name {
    crate::compiler::closed!(
        Name,
        Name::str(Name::anonymous(), lean_obj::LString::new("_uniq"))
    )
}

/// `normalizeFVarIds`' body: `Decl.internalize` in `CompilerM.run` from an empty state in the base
/// phase, under a fresh name generator, as a [`Renumbering`] (binder names kept when
/// `keep_names`). The caller's name generator is never touched, as Lean's `try … finally`
/// restores it.
fn normalize(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    decl: Decl,
    keep_names: bool,
) -> Res<Decl> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::compiler::lcnf::compiler_m::{Context, ContextApi as _, Phase, State};
    let config = crate::compiler::lcnf::config_options::to_config_options(m.options());
    let ctx = Context::mk(Phase::Base, config);
    let st = State::mk(
        crate::lean_globals::lean::compiler::lcnf::l_ctx::DEFAULT
            .get()
            .clone(),
        Nat::small(1),
    );
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |cm| {
        let mut cm = cm.reborrow();
        let mut i = Internalize {
            m: &mut cm,
            pu,
            subst: Subst::over(HashMapExt::empty()),
            unique_idents: false,
            renumber: Some(Renumbering {
                next: 1,
                params: rustc_hash::FxHashSet::default(),
                keep_names,
            }),
        };
        i.internalize_decl(&decl)
    });
    r
}

/// Runs `f` on an [`Internalize`] over `InternalizeM`'s layers: the `uniqueIdents` context and
/// the substitution cell, written back afterwards (a `StateRefT` cell keeps its updates when
/// `f` throws).
fn with_internalize_m<R>(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    f: impl FnOnce(&mut Internalize<'_, '_>) -> Res<R>,
) -> Res<R> {
    let unique_idents = m.val() != 0;
    let st = m.inner_mut();
    let subst: FVarSubst = st.with_state(|s| s.clone());
    let (r, subst) = {
        let mut i = Internalize {
            m: st.inner_mut(),
            pu,
            subst: Subst::over(subst),
            unique_idents,
            renumber: None,
        };
        let r = f(&mut i);
        (r, i.subst.into_lean())
    };
    st.state().update(|_| subst);
    r
}

/// `Lean.Compiler.LCNF.Internalize.internalizeParam`'s C entry (`InternalizeM`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Internalize.internalizeParam", boxed, repr(x0 = u8))]
pub fn entry_internalize_param(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    p: Param,
) -> Res<Param> {
    with_internalize_m(m, pu, |i| Ok(i.internalize_param(&p)))
}

/// `Lean.Compiler.LCNF.Internalize.internalizeCode`'s C entry (`InternalizeM`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Internalize.internalizeCode", boxed, repr(x0 = u8))]
pub fn entry_internalize_code(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    code: Code,
) -> Res<Code> {
    with_internalize_m(m, pu, |i| i.internalize_code(&code))
}

/// `Lean.Compiler.LCNF.Internalize.internalizeCodeDecl`'s C entry (`InternalizeM`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Internalize.internalizeCodeDecl", boxed, repr(x0 = u8))]
pub fn entry_internalize_code_decl(
    m: &mut lean_types::monad::InternalizeM<'_>,
    pu: Purity,
    decl: CodeDecl,
) -> Res<CodeDecl> {
    with_internalize_m(m, pu, |i| i.internalize_code_decl(&decl))
}
