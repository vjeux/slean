//! Port of `Lean.Compiler.LCNF.Closure` (`src/Lean/Compiler/LCNF/Closure.lean`): the dependency
//! collector of specialization and lambda lifting. The variables a piece of code uses from its
//! scope become parameters, or (when not `abstract`) declarations copied along. The visited set
//! is Rust; the parameters and declarations come out in Lean's visiting order.

use crate::compiler::lcnf::basic::{FKey, alt_code};
use crate::compiler::lcnf::compiler_m::find_param;
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, FunDecl, LetValue, LetValueView,
    Param, ParamApi, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `ClosureM`'s context and state.
pub(crate) struct Closure<'f> {
    in_scope: &'f dyn Fn(&FVarId) -> bool,
    abstract_: &'f dyn Fn(&FVarId) -> bool,
    visited: FxHashSet<FKey>,
    params: Vec<Param>,
    decls: Vec<CodeDecl>,
}

/// `FunDecl.toParam`.
fn fun_decl_to_param(d: &FunDecl, borrow: bool) -> Param {
    Param::mk(
        d.fvar_id().clone(),
        d.binder_name().clone(),
        d.r#type().clone(),
        borrow,
    )
}

impl Closure<'_> {
    /// `collectParams`.
    pub(crate) fn collect_params(&mut self, m: &mut CompilerM<'_>, ps: &LArray<Param>) -> Res<()> {
        for p in ps.iter() {
            self.collect_type(m, p.r#type())?;
        }
        Ok(())
    }

    /// `collectArg`.
    pub(crate) fn collect_arg(&mut self, m: &mut CompilerM<'_>, a: &Arg) -> Res<()> {
        match a.view() {
            ArgView::Erased => Ok(()),
            ArgView::Type { expr } => self.collect_type(m, expr),
            ArgView::Fvar { fvar_id } => self.collect_fvar(m, fvar_id),
        }
    }

    /// `collectLetValue`.
    fn collect_let_value(&mut self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<()> {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => Ok(()),
            LetValueView::Proj { r#struct, .. } => self.collect_fvar(m, r#struct),
            LetValueView::Const { args, .. } => {
                for a in args.iter() {
                    self.collect_arg(m, a)?;
                }
                Ok(())
            }
            LetValueView::Fvar { fvar_id, args } => {
                self.collect_fvar(m, fvar_id)?;
                for a in args.iter() {
                    self.collect_arg(m, a)?;
                }
                Ok(())
            }
            _ => unreachable!("Closure.collectLetValue: an impure value"),
        }
    }

    /// `collectCode`.
    pub(crate) fn collect_code(&mut self, m: &mut CompilerM<'_>, mut c: &Code) -> Res<()> {
        loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    self.collect_type(m, decl.r#type())?;
                    self.collect_let_value(m, decl.value())?;
                    c = k;
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    self.collect_fun_decl(m, decl)?;
                    c = k;
                }
                CodeView::Cases { cases } => {
                    self.collect_type(m, cases.result_type())?;
                    self.collect_fvar(m, cases.discr())?;
                    for alt in cases.alts().iter() {
                        if let AltView::Alt { params, .. } = alt.view() {
                            self.collect_params(m, params)?;
                        }
                        self.collect_code(m, alt_code(alt))?;
                    }
                    return Ok(());
                }
                CodeView::Jmp { args, .. } => {
                    for a in args.iter() {
                        self.collect_arg(m, a)?;
                    }
                    return Ok(());
                }
                CodeView::Unreach { r#type } => return self.collect_type(m, r#type),
                CodeView::Return { fvar_id } => return self.collect_fvar(m, fvar_id),
                _ => unreachable!("Closure.collectCode: impure code"),
            }
        }
    }

    /// `collectFunDecl`.
    pub(crate) fn collect_fun_decl(&mut self, m: &mut CompilerM<'_>, d: &FunDecl) -> Res<()> {
        self.collect_type(m, d.r#type())?;
        self.collect_params(m, d.params())?;
        self.collect_code(m, d.value())
    }

    /// `collectFVar`: a variable of the scope is collected once, its dependencies first.
    pub(crate) fn collect_fvar(&mut self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<()> {
        if !self.visited.insert(FKey(f.clone())) {
            return Ok(());
        }
        if !(self.in_scope)(f) {
            return Ok(());
        }
        if let Some(fd) = crate::compiler::lcnf::compiler_m_ports::entries::find_fun_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            f,
        )?
        .get()
        .cloned()
        {
            if (self.abstract_)(fd.fvar_id()) {
                self.params.push(fun_decl_to_param(&fd, false));
            } else {
                self.collect_fun_decl(m, &fd)?;
                self.decls.push(CodeDecl::fun(fd));
            }
        } else if let Some(p) = find_param(m, Purity::Pure, f) {
            self.collect_type(m, p.r#type())?;
            self.params.push(p);
        } else if let Some(ld) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            f,
        )?
        .get()
        .cloned()
        {
            self.collect_type(m, ld.r#type())?;
            if (self.abstract_)(ld.fvar_id()) {
                // `{ letDecl with borrow := false }`.
                self.params.push(Param::mk(
                    ld.fvar_id().clone(),
                    ld.binder_name().clone(),
                    ld.r#type().clone(),
                    false,
                ));
            } else {
                self.collect_let_value(m, ld.value())?;
                self.decls.push(CodeDecl::r#let(ld));
            }
        } else {
            // (a variable of the scope without a declaration)
            crate::compiler::unreachable_unit(
                "Lean.Compiler.LCNF.Closure.collectFVar",
                "Lean.Compiler.LCNF.Closure",
                149,
                10,
            );
        }
        Ok(())
    }

    /// `collectType`: `type.forEachWhere Expr.isFVar`, a pre-order walk (`f` before the
    /// children: a binder's domain before its body, a function before its argument).
    fn collect_type(&mut self, m: &mut CompilerM<'_>, e: &Expr) -> Res<()> {
        if !e.has_fvar() {
            return Ok(());
        }
        let mut stack = vec![e.clone()];
        while let Some(e) = stack.pop() {
            if !e.has_fvar() {
                continue;
            }
            match e.view() {
                ExprView::Fvar { fvar_id } => self.collect_fvar(m, fvar_id)?,
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(binder_type.clone());
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    stack.push(body.clone());
                    stack.push(value.clone());
                    stack.push(r#type.clone());
                }
                ExprView::App { r#fn, arg } => {
                    stack.push(arg.clone());
                    stack.push(r#fn.clone());
                }
                ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                    stack.push(expr.clone())
                }
                _ => {}
            }
        }
        Ok(())
    }
}

/// `Closure.run`: `x`'s parameters and declarations, without the declarations of variables that
/// became parameters.
pub(crate) fn run(
    m: &mut CompilerM<'_>,
    in_scope: &dyn Fn(&FVarId) -> bool,
    abstract_: &dyn Fn(&FVarId) -> bool,
    x: impl FnOnce(&mut Closure<'_>, &mut CompilerM<'_>) -> Res<()>,
) -> Res<(Vec<Param>, Vec<CodeDecl>)> {
    let mut c = Closure {
        in_scope,
        abstract_,
        visited: FxHashSet::default(),
        params: Vec::new(),
        decls: Vec::new(),
    };
    x(&mut c, m)?;
    let param_fvars: FxHashSet<FKey> = c.params.iter().map(|p| FKey(p.fvar_id().clone())).collect();
    let decls = c
        .decls
        .into_iter()
        .filter(|d| !param_fvars.contains(&FKey(code_decl_fvar_id(d))))
        .collect();
    Ok((c.params, decls))
}

/// `Closure.run`'s parameters as the array Lean returns: the module's `#[]` (`State.params`'
/// default) when none was collected.
pub(crate) fn params_array(params: Vec<Param>) -> LArray<Param> {
    if params.is_empty() {
        crate::compiler::closed!(LArray<Param>, LArray::new())
    } else {
        LArray::from_vec(params)
    }
}

/// `CodeDecl.fvarId` (pure declarations).
fn code_decl_fvar_id(d: &CodeDecl) -> FVarId {
    match d.view() {
        CodeDeclView::Let { decl } => decl.fvar_id().clone(),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => decl.fvar_id().clone(),
        _ => unreachable!("Closure: an impure declaration"),
    }
}

/// `ClosureM`'s operations at Lean's ABI, over Lean's `Closure.Context` and `Closure.State`
/// (the `ClosureM` handle): the same walk as [`Closure`]'s, for compiled callers that run their
/// own `ClosureM` computations.
pub mod entries {
    use super::*;
    use lean_obj::closure::Closure as LClosure;
    use lean_obj::monad::MonadHandle as _;
    use lean_obj::{Obj, Value};
    use lean_types::Prod;
    use lean_types::lean::compiler::lcnf::closure::{
        Context as LCtx, ContextApi, State as LState, StateApi,
    };
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use lean_types::monad::ClosureM;
    use slean_rt::containers::hash_set::HashSetExt;

    fn compiler<'a, 'b>(c: &'a mut ClosureM<'b>) -> &'a mut CompilerM<'b> {
        c.inner_mut()
    }

    fn holds(f: &Obj, x: &FVarId) -> bool {
        LClosure::cast_ref(f).apply1(x.clone().into_obj()).unbox() != Some(0)
    }

    fn push_param(c: &mut ClosureM<'_>, p: Param) {
        c.state().update(|s| s.update_params(|ps| ps.push(p)))
    }

    fn push_decl(c: &mut ClosureM<'_>, d: CodeDecl) {
        c.state().update(|s| s.update_decls(|ds| ds.push(d)))
    }

    /// `markVisited fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.markVisited", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn mark_visited(c: &mut ClosureM<'_>, fvar_id: FVarId) -> Res<()> {
        c.state()
            .update(|s| s.update_visited(|v| v.insert(fvar_id)));
        Ok(())
    }

    /// `collectParams params`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectParams", boxed)]
    pub fn collect_params(c: &mut ClosureM<'_>, ps: &LArray<Param>) -> Res<()> {
        for p in ps.iter() {
            collect_type(c, p.r#type().clone())?;
        }
        Ok(())
    }

    /// `collectArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectArg", boxed)]
    pub fn collect_arg(c: &mut ClosureM<'_>, a: Arg) -> Res<()> {
        match a.view() {
            ArgView::Erased => Ok(()),
            ArgView::Type { expr } => collect_type(c, expr.clone()),
            ArgView::Fvar { fvar_id } => collect_fvar(c, fvar_id.clone()),
        }
    }

    /// `collectLetValue e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectLetValue", boxed)]
    pub fn collect_let_value(c: &mut ClosureM<'_>, e: LetValue) -> Res<()> {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => Ok(()),
            LetValueView::Proj { r#struct, .. } => collect_fvar(c, r#struct.clone()),
            LetValueView::Const { args, .. } => {
                for a in args.iter() {
                    collect_arg(c, a.clone())?;
                }
                Ok(())
            }
            LetValueView::Fvar { fvar_id, args } => {
                collect_fvar(c, fvar_id.clone())?;
                for a in args.iter() {
                    collect_arg(c, a.clone())?;
                }
                Ok(())
            }
            _ => unreachable!("Closure.collectLetValue: an impure value"),
        }
    }

    /// `collectCode c`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectCode", boxed)]
    pub fn collect_code(c: &mut ClosureM<'_>, code: Code) -> Res<()> {
        let mut code = code;
        loop {
            let next = match code.view() {
                CodeView::Let { decl, k } => {
                    collect_type(c, decl.r#type().clone())?;
                    collect_let_value(c, decl.value().clone())?;
                    k.clone()
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    collect_fun_decl(c, decl.clone())?;
                    k.clone()
                }
                CodeView::Cases { cases } => {
                    collect_type(c, cases.result_type().clone())?;
                    collect_fvar(c, cases.discr().clone())?;
                    for alt in cases.alts().iter() {
                        if let AltView::Alt { params, .. } = alt.view() {
                            collect_params(c, params)?;
                        }
                        collect_code(c, alt_code(alt).clone())?;
                    }
                    return Ok(());
                }
                CodeView::Jmp { args, .. } => {
                    for a in args.iter() {
                        collect_arg(c, a.clone())?;
                    }
                    return Ok(());
                }
                CodeView::Unreach { r#type } => return collect_type(c, r#type.clone()),
                CodeView::Return { fvar_id } => return collect_fvar(c, fvar_id.clone()),
                _ => unreachable!("Closure.collectCode: impure code"),
            };
            code = next;
        }
    }

    /// `collectFunDecl decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectFunDecl", boxed)]
    pub fn collect_fun_decl(c: &mut ClosureM<'_>, d: FunDecl) -> Res<()> {
        collect_type(c, d.r#type().clone())?;
        collect_params(c, d.params())?;
        collect_code(c, d.value().clone())
    }

    /// `collectFVar fvarId`: a variable of the scope is collected once, its dependencies first.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectFVar", boxed)]
    pub fn collect_fvar(c: &mut ClosureM<'_>, f: FVarId) -> Res<()> {
        if c.with_state(|s| s.visited().contains(&f)) {
            return Ok(());
        }
        mark_visited(c, f.clone())?;
        let ctx: LCtx = c.ctx().clone();
        if !holds(ctx.in_scope(), &f) {
            return Ok(());
        }
        if let Some(fd) = crate::compiler::lcnf::compiler_m_ports::entries::find_fun_decl_q(
            compiler(c),
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &f,
        )?
        .get()
        .cloned()
        {
            if holds(ctx.r#abstract(), fd.fvar_id()) {
                push_param(c, fun_decl_to_param(&fd, false));
            } else {
                collect_fun_decl(c, fd.clone())?;
                push_decl(c, CodeDecl::fun(fd));
            }
        } else if let Some(p) = find_param(compiler(c), Purity::Pure, &f) {
            collect_type(c, p.r#type().clone())?;
            push_param(c, p);
        } else if let Some(ld) = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
            compiler(c),
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &f,
        )?
        .get()
        .cloned()
        {
            collect_type(c, ld.r#type().clone())?;
            if holds(ctx.r#abstract(), ld.fvar_id()) {
                // `{ letDecl with borrow := false }`.
                push_param(
                    c,
                    Param::mk(
                        ld.fvar_id().clone(),
                        ld.binder_name().clone(),
                        ld.r#type().clone(),
                        false,
                    ),
                );
            } else {
                collect_let_value(c, ld.value().clone())?;
                push_decl(c, CodeDecl::r#let(ld));
            }
        } else {
            // (a variable of the scope without a declaration)
            crate::compiler::unreachable_unit(
                "Lean.Compiler.LCNF.Closure.collectFVar",
                "Lean.Compiler.LCNF.Closure",
                149,
                10,
            );
        }
        Ok(())
    }

    /// `collectType type`: `type.forEachWhere Expr.isFVar`, a pre-order walk.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.collectType", boxed)]
    pub fn collect_type(c: &mut ClosureM<'_>, e: Expr) -> Res<()> {
        if !e.has_fvar() {
            return Ok(());
        }
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !e.has_fvar() {
                continue;
            }
            match e.view() {
                ExprView::Fvar { fvar_id } => collect_fvar(c, fvar_id.clone())?,
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(binder_type.clone());
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    stack.push(body.clone());
                    stack.push(value.clone());
                    stack.push(r#type.clone());
                }
                ExprView::App { r#fn, arg } => {
                    stack.push(arg.clone());
                    stack.push(r#fn.clone());
                }
                ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                    stack.push(expr.clone())
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// `Closure.run x inScope abstract`: `x` run with that context from the empty state, then its
    /// parameters and its declarations without those of variables that became parameters.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Closure.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn run(
        m: &mut CompilerM<'_>,
        x: Obj,
        in_scope: Obj,
        r#abstract: Obj,
    ) -> Res<Prod<Obj, Prod<LArray<Param>, LArray<CodeDecl>>>> {
        let ctx = LCtx::mk(in_scope, r#abstract);
        let init = LState::mk(HashSet::empty(), LArray::new(), LArray::new());
        let (a, s) = lean_obj::monad::Layer::run(&ctx, init, m.reborrow(), |cl| {
            LClosure::from_obj(x)
                .into_call(cl, vec![])
                .map_err(Exception::from_obj)
        });
        let a = a?;
        let param_fvars: FxHashSet<FKey> = s
            .params()
            .iter()
            .map(|p| FKey(p.fvar_id().clone()))
            .collect();
        let decls: LArray<CodeDecl> = s
            .decls()
            .iter()
            .filter(|d| !param_fvars.contains(&FKey(code_decl_fvar_id(d))))
            .cloned()
            .collect();
        Ok(Prod::new(a, Prod::new(s.params().clone(), decls)))
    }
}
