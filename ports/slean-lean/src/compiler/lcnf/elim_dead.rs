//! Port of `Lean.Compiler.LCNF.ElimDead` (`src/Lean/Compiler/LCNF/ElimDead.lean`): dead variable
//! elimination for both purities. `UsedLocalDecls` (`FVarIdSet`, only inserted into and
//! queried) is a Rust set.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, code_update_alts, code_update_cont, code_update_fun,
    map_mono_m,
};
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetValue, LetValueView,
    Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

type Res<T> = Result<T, Exception>;

/// `UsedLocalDecls`: the pass's Rust set, or Lean's `FVarIdSet` when an entry over `ElimDeadM`
/// runs the pass on the state it was given.
enum Used {
    Rust(FxHashSet<FKey>),
    Lean(lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>),
}

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

struct ElimDead {
    pu: Purity,
    used: Used,
}

/// `LetValue.safeToElim`.
fn safe_to_elim(pu: Purity, v: &LetValue) -> bool {
    if matches!(pu, Purity::Pure) {
        return true;
    }
    match v.view() {
        LetValueView::Fap { args, .. } => args.is_empty(),
        LetValueView::Fvar { .. } => false,
        _ => true,
    }
}

impl ElimDead {
    fn fvar(&mut self, f: &FVarId) {
        use slean_rt::containers::tree_set::TreeSetExt;
        match &mut self.used {
            Used::Rust(s) => {
                s.insert(FKey(f.clone()));
            }
            Used::Lean(s) => {
                let t = std::mem::replace(s, TreeSetExt::empty());
                *s = t.insert(fvar_cmp, f.clone());
            }
        }
    }

    /// `collectLocalDeclsArg`.
    fn arg(&mut self, a: &Arg) {
        if let ArgView::Fvar { fvar_id } = a.view() {
            self.fvar(fvar_id);
        }
    }

    fn args(&mut self, args: &LArray<Arg>) {
        for a in args.iter() {
            self.arg(a);
        }
    }

    /// `collectLocalDeclsLetValue`.
    fn let_value(&mut self, e: &LetValue) {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => {}
            LetValueView::Proj { r#struct: f, .. }
            | LetValueView::Reset { var: f, .. }
            | LetValueView::Sproj { var: f, .. }
            | LetValueView::Uproj { var: f, .. }
            | LetValueView::Oproj { var: f, .. }
            | LetValueView::Box { fvar_id: f, .. }
            | LetValueView::Unbox { fvar_id: f }
            | LetValueView::IsShared { fvar_id: f } => self.fvar(f),
            LetValueView::Const { args, .. } => self.args(args),
            LetValueView::Fvar { fvar_id: f, args } | LetValueView::Reuse { var: f, args, .. } => {
                self.fvar(f);
                self.args(args);
            }
            LetValueView::Fap { args, .. }
            | LetValueView::Pap { args, .. }
            | LetValueView::Ctor { args, .. } => self.args(args),
        }
    }

    fn is_used(&self, f: &FVarId) -> bool {
        use slean_rt::containers::tree_set::TreeSetExt;
        match &self.used {
            Used::Rust(s) => s.contains(&FKey(f.clone())),
            Used::Lean(s) => s.contains(fvar_cmp, f),
        }
    }

    /// `Code.elimDead`: a node's continuation is processed first, so the walk goes down the
    /// spine and decides on the way back up.
    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        let pu = self.pu as u8;
        let mut spine: Vec<Code> = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            match c.view() {
                CodeView::Let { k, .. }
                | CodeView::Fun { k, .. }
                | CodeView::Jp { k, .. }
                | CodeView::Oset { k, .. }
                | CodeView::Uset { k, .. }
                | CodeView::Sset { k, .. }
                | CodeView::Inc { k, .. }
                | CodeView::Dec { k, .. }
                | CodeView::SetTag { k, .. }
                | CodeView::Del { k, .. } => {
                    spine.push(c.clone());
                    let k = k.clone();
                    c = k;
                }
                CodeView::Cases { cases } => {
                    let alts = map_mono_m(cases.alts(), |alt| {
                        Ok(alt_update_code(alt, self.code(m, alt_code(alt))?))
                    })?;
                    self.fvar(cases.discr());
                    break code_update_alts(&c, alts);
                }
                CodeView::Return { fvar_id } => {
                    self.fvar(fvar_id);
                    break c.clone();
                }
                CodeView::Jmp { fvar_id, args } => {
                    self.fvar(fvar_id);
                    self.args(args);
                    break c.clone();
                }
                CodeView::Unreach { .. } => break c.clone(),
            }
        };
        while let Some(node) = spine.pop() {
            k = match node.view() {
                CodeView::Let { decl, .. } => {
                    if self.is_used(decl.fvar_id()) || !safe_to_elim(self.pu, decl.value()) {
                        // LCNF local declarations do not occur in types: the type is not collected.
                        self.let_value(decl.value());
                        code_update_cont(&node, k)
                    } else {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            decl,
                        )?;
                        k
                    }
                }
                CodeView::Fun { decl, .. } | CodeView::Jp { decl, .. } => {
                    if self.is_used(decl.fvar_id()) {
                        let decl = self.fun_decl(m, decl)?;
                        code_update_fun(&node, decl, k)
                    } else {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            decl,
                            true,
                        )?;
                        k
                    }
                }
                CodeView::Oset { fvar_id, y, .. } => {
                    if self.is_used(fvar_id) {
                        self.arg(y);
                        code_update_cont(&node, k)
                    } else {
                        k
                    }
                }
                CodeView::Uset { fvar_id, y, .. } | CodeView::Sset { fvar_id, y, .. } => {
                    if self.is_used(fvar_id) {
                        self.fvar(y);
                        code_update_cont(&node, k)
                    } else {
                        k
                    }
                }
                CodeView::Inc { fvar_id, .. }
                | CodeView::Dec { fvar_id, .. }
                | CodeView::SetTag { fvar_id, .. }
                | CodeView::Del { fvar_id, .. } => {
                    self.fvar(fvar_id);
                    code_update_cont(&node, k)
                }
                _ => unreachable!("Code.elimDead: not a spine node"),
            };
        }
        Ok(k)
    }

    /// `visitFunDecl`.
    fn fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<FunDecl> {
        let value = self.code(m, decl.value())?;
        let (ty, params) = (decl.r#type().clone(), decl.params().clone());
        crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(self.pu as u8),
            decl.clone(),
            ty,
            params,
            value,
        )
    }
}

/// `Lean.Compiler.LCNF.Decl.elimDeadVars`: each code value with a fresh used set.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.elimDeadVars", boxed, repr(x0 = u8))]
pub fn decl_elim_dead_vars(m: &mut CompilerM<'_>, pu: Purity, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            let mut e = ElimDead {
                pu,
                used: Used::Rust(FxHashSet::default()),
            };
            DeclValue::code(e.code(m, code)?)
        }
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// Port entries of ElimDead's pure functions, over Lean's `UsedLocalDecls` (an `FVarIdSet`).
pub mod entries {
    use super::*;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::tree_set::TreeSetExt;

    /// `FVarIdSet`'s order: `Name.quickCmp` of the names.
    fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    /// `collectLocalDeclsArg s arg`: a variable argument is used; types and erased ones are not.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectLocalDeclsArg", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn collect_local_decls_arg(_pu: Purity, s: TreeSet<FVarId>, arg: Arg) -> TreeSet<FVarId> {
        match arg.view() {
            ArgView::Fvar { fvar_id } => s.insert(fvar_cmp, fvar_id.clone()),
            _ => s,
        }
    }

    /// `collectLocalDeclsArgs s args`: the arguments in order.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectLocalDeclsArgs", boxed, repr(x0 = u8))]
    pub fn collect_local_decls_args(
        pu: Purity,
        s: TreeSet<FVarId>,
        args: &LArray<Arg>,
    ) -> TreeSet<FVarId> {
        args.iter()
            .fold(s, |s, a| collect_local_decls_arg(pu, s, a.clone()))
    }

    /// `collectLocalDeclsLetValue s e`: the variables `e` reads, a head variable before its
    /// arguments.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectLocalDeclsLetValue", boxed, repr(x0 = u8))]
    pub fn collect_local_decls_let_value(
        pu: Purity,
        s: TreeSet<FVarId>,
        e: LetValue,
    ) -> TreeSet<FVarId> {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => s,
            LetValueView::Proj { r#struct: f, .. }
            | LetValueView::Reset { var: f, .. }
            | LetValueView::Sproj { var: f, .. }
            | LetValueView::Uproj { var: f, .. }
            | LetValueView::Oproj { var: f, .. }
            | LetValueView::Box { fvar_id: f, .. }
            | LetValueView::Unbox { fvar_id: f }
            | LetValueView::IsShared { fvar_id: f } => s.insert(fvar_cmp, f.clone()),
            LetValueView::Const { args, .. } => collect_local_decls_args(pu, s, args),
            LetValueView::Fvar { fvar_id: f, args } | LetValueView::Reuse { var: f, args, .. } => {
                collect_local_decls_args(pu, s.insert(fvar_cmp, f.clone()), args)
            }
            LetValueView::Fap { args, .. }
            | LetValueView::Pap { args, .. }
            | LetValueView::Ctor { args, .. } => collect_local_decls_args(pu, s, args),
        }
    }

    /// `LetValue.safeToElim`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.LetValue.safeToElim", boxed, repr(x0 = u8))]
    pub fn let_value_safe_to_elim(pu: Purity, v: &LetValue) -> bool {
        super::safe_to_elim(pu, v)
    }

    /// The pass run on `m`'s used set, written back afterwards (also after an error: a `StateRefT`
    /// cell keeps its writes).
    fn with_used<T>(
        m: &mut lean_types::monad::ElimDeadM<'_>,
        pu: Purity,
        run: impl FnOnce(&mut ElimDead, &mut CompilerM<'_>) -> Res<T>,
    ) -> Res<T> {
        let set = m.with_state(|s| s.clone());
        let mut e = ElimDead {
            pu,
            used: Used::Lean(set),
        };
        let r = run(&mut e, m.inner_mut());
        if let Used::Lean(set) = e.used {
            m.state().update(|_| set);
        }
        r
    }

    /// `collectArgM arg`: `modify (collectLocalDeclsArg · arg)`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectArgM", boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn collect_arg_m(
        m: &mut lean_types::monad::ElimDeadM<'_>,
        pu: Purity,
        arg: Arg,
    ) -> Res<()> {
        m.state().update(|s| collect_local_decls_arg(pu, s, arg));
        Ok(())
    }

    /// `collectLetValueM e`: `modify (collectLocalDeclsLetValue · e)`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectLetValueM", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn collect_let_value_m(
        m: &mut lean_types::monad::ElimDeadM<'_>,
        pu: Purity,
        e: LetValue,
    ) -> Res<()> {
        m.state()
            .update(|s| collect_local_decls_let_value(pu, s, e));
        Ok(())
    }

    /// `collectFVarM fvarId`: `modify (·.insert fvarId)`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.collectFVarM", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn collect_fvar_m(m: &mut lean_types::monad::ElimDeadM<'_>, fvar_id: FVarId) -> Res<()> {
        m.state().update(|s| s.insert(fvar_cmp, fvar_id));
        Ok(())
    }

    /// `visitFunDecl funDecl`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.visitFunDecl", boxed, repr(x0 = u8))]
    pub fn visit_fun_decl(
        m: &mut lean_types::monad::ElimDeadM<'_>,
        pu: Purity,
        decl: FunDecl,
    ) -> Res<FunDecl> {
        with_used(m, pu, |e, cm| e.fun_decl(cm, &decl))
    }

    /// `Code.elimDead code`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ElimDead.0.Lean.Compiler.LCNF.Code.elimDead", boxed, repr(x0 = u8))]
    pub fn code_elim_dead(
        m: &mut lean_types::monad::ElimDeadM<'_>,
        pu: Purity,
        code: Code,
    ) -> Res<Code> {
        with_used(m, pu, |e, cm| e.code(cm, &code))
    }
}
