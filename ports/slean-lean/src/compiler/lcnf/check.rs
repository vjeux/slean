//! Port of `Lean.Compiler.LCNF.Check` (`src/Lean/Compiler/LCNF/Check.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the type and structure checker of pure LCNF code, which the
//! pipeline's `init`/`saveBase`/`saveMono` passes always run (`Decl.check`).

use crate::compiler::lcnf::basic::{FKey, alt_code};
use crate::compiler::lcnf::depends_on::FVarSet;
use crate::compiler::lcnf::infer_type::empty_lctx;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, Cases, CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValueView, FunDecl,
    FunDeclApi as _, LetDecl, LetDeclApi as _, LetValue, LetValueView, Param, ParamApi as _,
    Purity, SignatureApi as _,
};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    fn param_beq(pu: u8, a: &Param, b: &Param) -> bool = "l_Lean_Compiler_LCNF_instBEqParam_beq";
    fn let_decl_beq(pu: u8, a: &LetDecl, b: &LetDecl) -> bool = "l_Lean_Compiler_LCNF_instBEqLetDecl_beq";
    fn fun_decl_beq(pu: u8, a: &FunDecl, b: &FunDecl) -> bool = "l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_eqFunDecl";
    fn fun_decl_get_arity(pu: u8, d: &FunDecl) -> Nat = "l_Lean_Compiler_LCNF_FunDecl_getArity";
    fn get_binder_name(m: &mut CompilerM<'_>, f: FVarId) -> Result<Name, Exception> = "l_Lean_Compiler_LCNF_getBinderName"(f, m..4);
}

use crate::core::rt::monad_env::get_const_info;

const PU: u8 = Purity::Pure as u8;

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn indent_expr(e: Expr) -> MessageData {
    crate::data::vocab::message_format::indent_expr_port(e)
}

fn of_expr(e: Expr) -> MessageData {
    crate::data::vocab::message_format::of_expr_port(e)
}

fn of_name(n: &Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n.clone())
}

fn of_nat(n: &Nat) -> MessageData {
    // `ofFormat (format n)`.
    crate::core::rt::message::of_format(lean_types::init::data::format::basic::Format::text(
        LString::new(&n.to_string()),
    ))
}

fn cat(parts: impl IntoIterator<Item = MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap();
    it.fold(first, MessageData::compose)
}

fn throw<T>(m: &mut CompilerM<'_>, msg: MessageData) -> Res<T> {
    crate::compiler::lcnf::compiler_m::throw_error(m, msg)
}

fn arg_to_expr(a: &Arg) -> Expr {
    crate::compiler::lcnf::basic::arg_to_expr(
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        a.clone(),
    )
}

/// `CheckM`'s context and state.
struct Check {
    jps: FVarSet,
    vars: FVarSet,
    all: FVarSet,
    check_types: bool,
    /// The variables `addFVarId` adds, in order (for a Lean `State` to replay them).
    log: Option<Vec<FVarId>>,
}

/// `checkJpInScope`'s error.
fn throw_out_of_scope_jp(m: &mut CompilerM<'_>, jp: &FVarId) -> Res<()> {
    throw(
        m,
        cat([
            s("invalid jump to out of scope join point `"),
            of_expr(Expr::fvar(jp.clone())),
            s("`"),
        ]),
    )
}

/// `addFVarId`'s error.
fn throw_not_unique(m: &mut CompilerM<'_>, f: &FVarId) -> Res<()> {
    throw(
        m,
        cat([
            s("invalid LCNF, free variables are not unique `"),
            of_name(f.name()),
            s("`"),
        ]),
    )
}

/// `checkParam param`.
fn check_param(m: &mut CompilerM<'_>, p: &Param) -> Res<()> {
    let lp = crate::compiler::lcnf::compiler_m_ports::entries::get_param(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        p.fvar_id().clone(),
    )?;
    if !param_beq(PU, p, &lp) {
        return throw(
            m,
            cat([
                s("LCNF parameter mismatch at `"),
                of_name(p.binder_name()),
                s("`, does not match value in local context"),
            ]),
        );
    }
    Ok(())
}

impl Check {
    /// `checkFVar fvarId`.
    fn fvar(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<()> {
        if !self.vars.contains(&FKey(f.clone())) {
            let n = get_binder_name(m, f.clone())?;
            return throw(
                m,
                cat([s("invalid out of scope free variable "), of_name(&n)]),
            );
        }
        Ok(())
    }

    /// `checkAppArgs f args`.
    fn app_args(&mut self, m: &mut CompilerM<'_>, f: &Expr, args: &LArray<Arg>) -> Res<()> {
        let lctx = empty_lctx();
        let mut f_type = crate::compiler::lcnf::infer_type::infer_type_in(m, &lctx, f)?;
        let mut j = 0usize;
        let args_v: Vec<Arg> = args.iter().cloned().collect();
        for (i, arg) in args_v.iter().enumerate() {
            if crate::compiler::lcnf::types::is_erased(&f_type) {
                return Ok(());
            }
            f_type = crate::data::vocab::expr2::head_beta(f_type);
            let (d, b) = match f_type.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                } => (binder_type.clone(), body.clone()),
                _ => {
                    f_type = crate::data::vocab::expr2::head_beta(
                        crate::compiler::lcnf::basic::instantiate_rev_range_args(
                            Purity::Pure,
                            &f_type,
                            &Nat::small(j),
                            &Nat::small(i),
                            args.clone(),
                        ),
                    );
                    match f_type.view() {
                        ExprView::ForallE {
                            binder_type, body, ..
                        } => {
                            j = i;
                            (binder_type.clone(), body.clone())
                        }
                        _ => return Ok(()),
                    }
                }
            };
            let expected = crate::compiler::lcnf::basic::instantiate_rev_range_args(
                Purity::Pure,
                &d,
                &Nat::small(j),
                &Nat::small(i),
                args.clone(),
            );
            if self.check_types {
                let arg_type = crate::compiler::lcnf::infer_type::arg_infer_type(m, arg)?;
                if !crate::compiler::lcnf::compatible_types::compatible_types(
                    m, &lctx, &arg_type, &expected,
                )? {
                    let app = args_v
                        .iter()
                        .fold(f.clone(), |acc, a| Expr::app(acc, arg_to_expr(a)));
                    let msg = cat([
                        s("type mismatch at LCNF application"),
                        indent_expr(app),
                        s("\nargument "),
                        of_expr(arg_to_expr(arg)),
                        s(" has type"),
                        indent_expr(arg_type),
                        s("\nbut is expected to have type"),
                        indent_expr(expected),
                    ]);
                    return throw(m, msg);
                }
            }
            f_type = b;
        }
        Ok(())
    }

    /// `checkLetValue e`.
    fn let_value(&mut self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<()> {
        match e.view() {
            LetValueView::Lit { .. } | LetValueView::Erased => Ok(()),
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => self.app_args(m, &Expr::r#const(decl_name.clone(), us.clone()), args),
            LetValueView::Fvar { fvar_id, args } => {
                self.fvar(m, fvar_id)?;
                self.app_args(m, &Expr::fvar(fvar_id.clone()), args)
            }
            LetValueView::Proj { r#struct, .. } => self.fvar(m, r#struct),
            _ => unreachable!("impure `LetValue` in pure code"),
        }
    }

    /// `checkJpInScope jp`.
    fn jp_in_scope(&mut self, m: &mut CompilerM<'_>, jp: &FVarId) -> Res<()> {
        if self.jps.contains(&FKey(jp.clone())) {
            Ok(())
        } else {
            throw_out_of_scope_jp(m, jp)
        }
    }

    fn params(&mut self, m: &mut CompilerM<'_>, ps: &LArray<Param>) -> Res<()> {
        for p in ps.iter() {
            check_param(m, p)?;
        }
        Ok(())
    }

    /// `checkLetDecl letDecl`.
    fn let_decl(&mut self, m: &mut CompilerM<'_>, d: &LetDecl) -> Res<()> {
        self.let_value(m, d.value())?;
        if self.check_types {
            let value_type = crate::compiler::lcnf::infer_type::let_value_infer_type(m, d.value())?;
            if !crate::compiler::lcnf::compatible_types::compatible_types(
                m,
                &empty_lctx(),
                d.r#type(),
                &value_type,
            )? {
                let msg = cat([
                    s("type mismatch at `"),
                    of_name(d.binder_name()),
                    s("`, value has type"),
                    indent_expr(value_type),
                    s("\nbut is expected to have type"),
                    indent_expr(d.r#type().clone()),
                ]);
                return throw(m, msg);
            }
        }
        let ld = crate::compiler::lcnf::compiler_m_ports::entries::get_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            d.fvar_id().clone(),
        )?;
        if !let_decl_beq(PU, d, &ld) {
            return throw(
                m,
                cat([
                    s("LCNF let declaration mismatch at `"),
                    of_name(d.binder_name()),
                    s("`, does not match value in local context"),
                ]),
            );
        }
        Ok(())
    }

    /// `addFVarId fvarId`.
    fn add_fvar_id(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<()> {
        if self.all.contains(&FKey(f.clone())) {
            return throw_not_unique(m, f);
        }
        self.all.insert(FKey(f.clone()));
        if let Some(log) = &mut self.log {
            log.push(f.clone());
        }
        Ok(())
    }

    /// `withFVarId fvarId x`: `fvarId` joins `vars` for `x`, then leaves it (an undo trail: Lean's
    /// set is persistent, and a copy of this one per binder made checking a chain of N `let`s
    /// quadratic in time and memory, every enclosing binder's copy alive at once).
    fn with_fvar_id(
        &mut self,
        m: &mut CompilerM<'_>,
        f: &FVarId,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<()>,
    ) -> Res<()> {
        self.add_fvar_id(m, f)?;
        let k = FKey(f.clone());
        let added = self.vars.insert(k.clone());
        let r = x(self, m);
        if added {
            self.vars.remove(&k);
        }
        r
    }

    /// `withJp fvarId x`: as [`Self::with_fvar_id`], for `jps`.
    fn with_jp(
        &mut self,
        m: &mut CompilerM<'_>,
        f: &FVarId,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<()>,
    ) -> Res<()> {
        self.add_fvar_id(m, f)?;
        let k = FKey(f.clone());
        let added = self.jps.insert(k.clone());
        let r = x(self, m);
        if added {
            self.jps.remove(&k);
        }
        r
    }

    /// `withParams params x`.
    fn with_params(
        &mut self,
        m: &mut CompilerM<'_>,
        ps: &LArray<Param>,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<()>,
    ) -> Res<()> {
        for p in ps.iter() {
            self.add_fvar_id(m, p.fvar_id())?;
        }
        let added: Vec<FKey> = ps
            .iter()
            .map(|p| FKey(p.fvar_id().clone()))
            .filter(|k| self.vars.insert(k.clone()))
            .collect();
        let r = x(self, m);
        for k in &added {
            self.vars.remove(k);
        }
        r
    }

    /// `checkFunDeclCore declName params type value`.
    fn fun_decl_core(
        &mut self,
        m: &mut CompilerM<'_>,
        decl_name: &Name,
        ps: &LArray<Param>,
        ty: &Expr,
        value: &Code,
    ) -> Res<()> {
        self.params(m, ps)?;
        self.with_params(m, ps, |c, m| {
            c.code(m, value)?;
            if c.check_types {
                let code_ty = crate::compiler::lcnf::infer_type::code_infer_type(m, value)?;
                let value_type =
                    crate::compiler::lcnf::infer_type::mk_forall_params(m, ps, code_ty)?;
                if !crate::compiler::lcnf::compatible_types::compatible_types(
                    m,
                    &empty_lctx(),
                    ty,
                    &value_type,
                )? {
                    let msg = cat([
                        s("type mismatch at `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false,
                        ),
                        s("`, value has type"),
                        indent_expr(value_type),
                        s("\nbut is expected to have type"),
                        indent_expr(ty.clone()),
                    ]);
                    return throw(m, msg);
                }
            }
            Ok(())
        })
    }

    /// `checkFunDecl funDecl`.
    fn fun_decl(&mut self, m: &mut CompilerM<'_>, fd: &FunDecl) -> Res<()> {
        self.fun_decl_core(m, fd.binder_name(), fd.params(), fd.r#type(), fd.value())?;
        let decl = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            fd.fvar_id().clone(),
        )?;
        if decl.binder_name() != fd.binder_name() {
            let msg = cat([
                s("LCNF local function declaration mismatch at `"),
                of_name(fd.binder_name()),
                s("`, binder name in local context `"),
                of_name(decl.binder_name()),
                s("`"),
            ]);
            return throw(m, msg);
        }
        if !slean_leanobj::expr_eq::expr_eqv(decl.r#type(), fd.r#type()) {
            let msg = cat([
                s("LCNF local function declaration mismatch at `"),
                of_name(fd.binder_name()),
                s("`, type in local context"),
                indent_expr(decl.r#type().clone()),
                s("\nexpected"),
                indent_expr(fd.r#type().clone()),
            ]);
            return throw(m, msg);
        }
        let decl2 = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            fd.fvar_id().clone(),
        )?;
        if !fun_decl_beq(PU, &decl2, fd) {
            let msg = cat([
                s("LCNF local function declaration mismatch at `"),
                of_name(fd.binder_name()),
                s("`, declaration in local context does not match"),
            ]);
            return throw(m, msg);
        }
        Ok(())
    }

    /// `checkCases c`.
    fn cases(&mut self, m: &mut CompilerM<'_>, c: &Cases) -> Res<()> {
        let mut ctor_names: Vec<Name> = Vec::new();
        self.fvar(m, c.discr())?;
        for alt in c.alts().iter() {
            match alt.view() {
                AltView::Default { code } => self.code(m, code)?,
                AltView::Alt {
                    ctor_name,
                    params,
                    code,
                    ..
                } => {
                    self.params(m, params)?;
                    if ctor_names.contains(ctor_name) {
                        let msg = cat([
                            s("invalid LCNF `cases`, alternative `"),
                            of_name(ctor_name),
                            s("` occurs more than once"),
                        ]);
                        return throw(m, msg);
                    }
                    ctor_names.push(ctor_name.clone());
                    let info = get_const_info(m.inner_mut(), ctor_name.clone())?;
                    let ConstantInfoView::CtorInfo { val } = info.view() else {
                        let msg = cat([
                            s("invalid LCNF `cases`, `"),
                            of_name(ctor_name),
                            s("` is not a constructor name"),
                        ]);
                        return throw(m, msg);
                    };
                    if val.induct() != c.type_name() {
                        let msg = cat([
                            s("invalid LCNF `cases`, `"),
                            of_name(ctor_name),
                            s("` is not a constructor of `"),
                            of_name(c.type_name()),
                            s("`"),
                        ]);
                        return throw(m, msg);
                    }
                    if Nat::small(params.len()) != *val.num_fields() {
                        let msg = cat([
                            s("invalid LCNF `cases`, `"),
                            of_name(ctor_name),
                            s("` has # "),
                            of_nat(val.num_fields()),
                            s(" fields, but alternative has # "),
                            of_nat(&Nat::small(params.len())),
                            s(" parameters"),
                        ]);
                        return throw(m, msg);
                    }
                    let (params, code) = (params.clone(), code.clone());
                    self.with_params(m, &params, |ck, m| ck.code(m, &code))?;
                }
                AltView::CtorAlt { code, .. } => self.code(m, code)?,
            }
        }
        Ok(())
    }

    /// `check code`.
    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        crate::env::core_m_ops::check_system(m.inner_mut(), LString::new("LCNF check"))?;
        match code.view() {
            CodeView::Let { decl, k } => {
                self.let_decl(m, decl)?;
                let k = k.clone();
                self.with_fvar_id(m, decl.fvar_id(), |c, m| c.code(m, &k))
            }
            CodeView::Fun { decl, k, .. } => {
                let saved = std::mem::take(&mut self.jps);
                let r = self.fun_decl(m, decl);
                self.jps = saved;
                r?;
                let k = k.clone();
                self.with_fvar_id(m, decl.fvar_id(), |c, m| c.code(m, &k))
            }
            CodeView::Jp { decl, k } => {
                self.fun_decl(m, decl)?;
                let k = k.clone();
                self.with_jp(m, decl.fvar_id(), |c, m| c.code(m, &k))
            }
            CodeView::Cases { cases } => self.cases(m, cases),
            CodeView::Jmp { fvar_id, args } => {
                self.jp_in_scope(m, fvar_id)?;
                let decl = crate::compiler::lcnf::compiler_m_ports::entries::get_fun_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    fvar_id.clone(),
                )?;
                let arity = fun_decl_get_arity(PU, &decl);
                if arity != Nat::small(args.len()) {
                    let msg = cat([
                        s("invalid LCNF `goto`, join point "),
                        of_name(decl.binder_name()),
                        s(" has #"),
                        of_nat(&arity),
                        s(" parameters, but #"),
                        of_nat(&Nat::small(args.len())),
                        s(" were provided"),
                    ]);
                    return throw(m, msg);
                }
                self.app_args(m, &Expr::fvar(fvar_id.clone()), args)
            }
            CodeView::Return { fvar_id } => self.fvar(m, fvar_id),
            CodeView::Unreach { .. } => Ok(()),
            _ => unreachable!("impure code in the pure checker"),
        }
    }
}

/// `Check.Pure.isCtorParam f i`.
pub fn is_ctor_param(m: &mut CoreM<'_>, f: &Expr, i: &Nat) -> Res<bool> {
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::CtorInfo { val } = info.view() else {
        return Ok(false);
    };
    Ok(*i < *val.num_params())
}

/// `Decl.check decl`.
pub fn decl_check(m: &mut CompilerM<'_>, pu: Purity, decl: &Decl) -> Res<()> {
    if pu == Purity::Impure {
        return Ok(());
    }
    use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
    let check_types =
        crate::compiler::lcnf::compiler_m_ports::entries::get_config(m)?.check_types();
    let mut c = Check {
        jps: FVarSet::default(),
        vars: FVarSet::default(),
        all: FVarSet::default(),
        check_types,
        log: None,
    };
    let sig = decl.to_signature();
    match decl.value().view() {
        DeclValueView::Code { code } => {
            c.fun_decl_core(m, sig.name(), sig.params(), sig.r#type(), code)
        }
        DeclValueView::Extern { .. } => Ok(()),
    }
}

/// Port entries of `Lean.Compiler.LCNF.Check`.
pub mod entries {
    use super::*;

    /// `Decl.check`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.check", boxed, repr(x0 = u8))]
    pub fn decl_check(m: &mut CompilerM<'_>, pu: Purity, decl: Decl) -> Res<()> {
        super::decl_check(m, pu, &decl)
    }
    /// `Check.Pure.isCtorParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.isCtorParam", boxed)]
    pub fn is_ctor_param(m: &mut CoreM<'_>, f: Expr, i: &Nat) -> Res<bool> {
        super::is_ctor_param(m, &f, i)
    }
    #[allow(dead_code)]
    fn _a(c: &Code) -> &Code {
        let _ = alt_code;
        c
    }
}

/// `Check.Pure`'s `CheckM` functions at Lean's ABI. Each runs this module's checker from Lean's
/// `Context` (the scopes) and `State` (the variables seen), then adds the variables it saw to the
/// Lean state in the order it saw them (also on errors); `withFVarId`, `withJp` and `withParams`
/// run their continuation under Lean's extended context.
pub mod check_m_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    use lean_types::lean::compiler::lcnf::basic::{Cases, FunDecl};
    use lean_types::lean::compiler::lcnf::check::{Context, ContextApi, State, StateApi};
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::monad::LcnfCheckM;
    use slean_rt::containers::hash_set::HashSetExt;
    use slean_rt::containers::tree_set::TreeSetExt;

    fn fcmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    fn to_set(t: &TreeSet<FVarId>) -> FVarSet {
        t.foldl(FVarSet::default(), |mut acc, k| {
            acc.insert(FKey(k.clone()));
            acc
        })
    }

    fn compiler<'a, 'b>(c: &'a mut LcnfCheckM<'b>) -> &'a mut CompilerM<'b> {
        c.inner_mut().inner_mut()
    }

    fn with_check<R>(
        c: &mut LcnfCheckM<'_>,
        f: impl FnOnce(&mut Check, &mut CompilerM<'_>) -> Res<R>,
    ) -> Res<R> {
        use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
        let ctx = c.ctx().clone();
        let all = c.with_state(|s| {
            s.all().fold(FVarSet::default(), |mut acc, k| {
                acc.insert(FKey(k.clone()));
                acc
            })
        });
        let check_types =
            crate::compiler::lcnf::compiler_m_ports::entries::get_config(compiler(c))?
                .check_types();
        let mut chk = Check {
            jps: to_set(ctx.jps()),
            vars: to_set(ctx.vars()),
            all,
            check_types,
            log: Some(Vec::new()),
        };
        let r = f(&mut chk, compiler(c));
        let log = chk.log.take().unwrap_or_default();
        if !log.is_empty() {
            c.state().update(|s| {
                let mut a = s.into_all();
                for f in log {
                    a = a.insert(f);
                }
                State::mk(a)
            });
        }
        r
    }

    fn run(c: &mut LcnfCheckM<'_>, ctx: &Context, x: Obj) -> Res<Obj> {
        c.with_ctx(ctx, |c| {
            Closure::from_obj(x)
                .into_call(c, vec![])
                .map_err(Exception::from_obj)
        })
    }

    /// `Check.Pure.run x`: `x |>.run {} |>.run' {} |>.run {}` from `CompilerM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn run_entry(m: &mut CompilerM<'_>, x: Obj) -> Res<Obj> {
        use lean_obj::monad::MonadHandle as _;
        let lctx = crate::compiler::lcnf::infer_type::empty_lctx();
        let mut r = lean_obj::monad::ReaderLayer::new(&lctx, m.reborrow());
        let ctx = Context::mk(TreeSet::empty(), TreeSet::empty());
        let st = State::mk(lean_types::lean_std::data::hash_set::basic::HashSet::empty());
        let (res, _) = lean_obj::monad::Layer::run(&ctx, st, r.reborrow(), |c| {
            let mut c = c.reborrow();
            Closure::from_obj(x)
                .into_call(&mut c, vec![])
                .map_err(Exception::from_obj)
        });
        res
    }

    /// `checkTypes`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkTypes", boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
    pub fn check_types(c: &mut LcnfCheckM<'_>) -> Res<bool> {
        use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
        Ok(
            crate::compiler::lcnf::compiler_m_ports::entries::get_config(compiler(c))?
                .check_types(),
        )
    }

    /// `checkFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkFVar", boxed)]
    pub fn check_fvar(c: &mut LcnfCheckM<'_>, f: FVarId) -> Res<()> {
        with_check(c, |k, m| k.fvar(m, &f))
    }

    /// `checkAppArgs f args`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkAppArgs", boxed)]
    pub fn check_app_args(c: &mut LcnfCheckM<'_>, f: Expr, args: LArray<Arg>) -> Res<()> {
        with_check(c, |k, m| k.app_args(m, &f, &args))
    }

    /// `checkLetValue e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkLetValue", boxed)]
    pub fn check_let_value(c: &mut LcnfCheckM<'_>, e: LetValue) -> Res<()> {
        with_check(c, |k, m| k.let_value(m, &e))
    }

    /// `checkJpInScope jp`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkJpInScope", boxed, red_arg(x0, x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn check_jp_in_scope(c: &mut LcnfCheckM<'_>, jp: FVarId) -> Res<()> {
        // (`_redArg` has no state)
        if c.ctx().jps().contains(fcmp, &jp) {
            Ok(())
        } else {
            throw_out_of_scope_jp(compiler(c), &jp)
        }
    }

    /// `checkParam param`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkParam", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn check_param(c: &mut LcnfCheckM<'_>, p: Param) -> Res<()> {
        super::check_param(compiler(c), &p)
    }

    /// `checkParams params`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkParams", boxed)]
    pub fn check_params(c: &mut LcnfCheckM<'_>, ps: &LArray<Param>) -> Res<()> {
        with_check(c, |k, m| k.params(m, ps))
    }

    /// `checkLetDecl letDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkLetDecl", boxed)]
    pub fn check_let_decl(c: &mut LcnfCheckM<'_>, d: LetDecl) -> Res<()> {
        with_check(c, |k, m| k.let_decl(m, &d))
    }

    /// `addFVarId fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.addFVarId", boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn add_fvar_id(c: &mut LcnfCheckM<'_>, f: FVarId) -> Res<()> {
        // (`_redArg` has no context)
        if c.with_state(|s| s.all().contains(&f)) {
            return throw_not_unique(compiler(c), &f);
        }
        c.state().update(|s| State::mk(s.into_all().insert(f)));
        Ok(())
    }

    /// `withFVarId fvarId x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.withFVarId", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_fvar_id(c: &mut LcnfCheckM<'_>, f: FVarId, x: Obj) -> Res<Obj> {
        add_fvar_id(c, f.clone())?;
        let ctx = c.ctx().clone();
        let ctx = Context::mk(ctx.jps().clone(), ctx.vars().clone().insert(fcmp, f));
        run(c, &ctx, x)
    }

    /// `withJp fvarId x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.withJp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_jp(c: &mut LcnfCheckM<'_>, f: FVarId, x: Obj) -> Res<Obj> {
        add_fvar_id(c, f.clone())?;
        let ctx = c.ctx().clone();
        let ctx = Context::mk(ctx.jps().clone().insert(fcmp, f), ctx.vars().clone());
        run(c, &ctx, x)
    }

    /// `withParams params x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.withParams", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_params(c: &mut LcnfCheckM<'_>, ps: LArray<Param>, x: Obj) -> Res<Obj> {
        for p in ps.iter() {
            add_fvar_id(c, p.fvar_id().clone())?;
        }
        let ctx = c.ctx().clone();
        let vars = ps.iter().fold(ctx.vars().clone(), |v, p| {
            v.insert(fcmp, p.fvar_id().clone())
        });
        let ctx = Context::mk(ctx.jps().clone(), vars);
        run(c, &ctx, x)
    }

    /// `checkFunDeclCore declName params type value`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkFunDeclCore", boxed)]
    pub fn check_fun_decl_core(
        c: &mut LcnfCheckM<'_>,
        n: Name,
        ps: LArray<Param>,
        ty: Expr,
        value: Code,
    ) -> Res<()> {
        with_check(c, |k, m| k.fun_decl_core(m, &n, &ps, &ty, &value))
    }

    /// `checkFunDecl funDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkFunDecl", boxed)]
    pub fn check_fun_decl(c: &mut LcnfCheckM<'_>, d: FunDecl) -> Res<()> {
        with_check(c, |k, m| k.fun_decl(m, &d))
    }

    /// `checkCases c`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.checkCases", boxed)]
    pub fn check_cases(c: &mut LcnfCheckM<'_>, cs: Cases) -> Res<()> {
        with_check(c, |k, m| k.cases(m, &cs))
    }

    /// `check code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Check.Pure.check", owned_slots = [0], boxed)]
    pub fn check(c: &mut LcnfCheckM<'_>, code: Code) -> Res<()> {
        with_check(c, |k, m| k.code(m, &code))
    }
}
