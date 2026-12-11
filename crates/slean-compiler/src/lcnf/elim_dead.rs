//! Port of `Lean.Compiler.LCNF.ElimDead` (`src/Lean/Compiler/LCNF/ElimDead.lean`): dead variable
//! elimination for both purities. `UsedLocalDecls` (`FVarIdSet`, only inserted into and
//! queried) is a Rust set.

use crate::lcnf::basic::{
    FKey, alt_code, alt_update_code, code_update_alts, code_update_cont, code_update_fun,
    map_mono_m,
};
use lean_calls::lean::compiler::lcnf::compiler_m;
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

struct ElimDead {
    pu: Purity,
    used: FxHashSet<FKey>,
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
        self.used.insert(FKey(f.clone()));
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
        self.used.contains(&FKey(f.clone()))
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
                        compiler_m::erase_let_decl(m, pu, decl)?;
                        k
                    }
                }
                CodeView::Fun { decl, .. } | CodeView::Jp { decl, .. } => {
                    if self.is_used(decl.fvar_id()) {
                        let decl = self.fun_decl(m, decl)?;
                        code_update_fun(&node, decl, k)
                    } else {
                        compiler_m::erase_fun_decl(m, pu, decl, true)?;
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
        compiler_m::update_fun_decl_imp(m, self.pu as u8, decl.clone(), ty, params, value)
    }
}

/// `Lean.Compiler.LCNF.Decl.elimDeadVars`: each code value with a fresh used set.
pub fn decl_elim_dead_vars(m: &mut CompilerM<'_>, pu: Purity, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            let mut e = ElimDead {
                pu,
                used: FxHashSet::default(),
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
    use lean_containers::tree_set::TreeSetExt;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;

    /// `FVarIdSet`'s order: `Name.quickCmp` of the names.
    fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        lean_containers::name::quick_cmp(a.name(), b.name())
    }

    /// `collectLocalDeclsArg s arg`: a variable argument is used; types and erased ones are not.
    pub fn collect_local_decls_arg(_pu: Purity, s: TreeSet<FVarId>, arg: Arg) -> TreeSet<FVarId> {
        match arg.view() {
            ArgView::Fvar { fvar_id } => s.insert(fvar_cmp, fvar_id.clone()),
            _ => s,
        }
    }

    /// `collectLocalDeclsArgs s args`: the arguments in order.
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
    pub fn let_value_safe_to_elim(pu: Purity, v: &LetValue) -> bool {
        super::safe_to_elim(pu, v)
    }
}
