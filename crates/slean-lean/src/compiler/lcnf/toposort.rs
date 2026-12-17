//! Port of `Lean.Compiler.LCNF.Toposort` (`src/Lean/Compiler/LCNF/Toposort.lean`, Copyright Lean
//! FRO, Apache 2.0) on lean-obj's safe API: an SCC's declarations in reverse topological order of
//! their constant references (and initializers), as EmitC's closed-term emission expects.

use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Code, CodeView, Decl, DeclApi as _, DeclValueView, LetDeclApi as _, LetValueView,
    SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use std::collections::{HashMap, HashSet};

/// `Code.forM c f`: `f` on `c`, then on its continuations, local function bodies and alternatives,
/// in Lean's order.
pub(crate) fn code_for_each(c: &Code, f: &mut dyn FnMut(&Code)) {
    use lean_types::lean::compiler::lcnf::basic::{CasesApi as _, FunDeclApi as _};
    f(c);
    match c.view() {
        CodeView::Let { k, .. }
        | CodeView::Oset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Del { k, .. } => code_for_each(k, f),
        CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
            code_for_each(decl.value(), f);
            code_for_each(k, f);
        }
        CodeView::Cases { cases } => {
            for alt in cases.alts().iter() {
                code_for_each(crate::compiler::lcnf::basic::alt_code(alt), f);
            }
        }
        _ => {}
    }
}

/// The constant a `let` calls (`.const`, `.fap` or `.pap`), if any.
pub(crate) fn let_called_const(c: &Code) -> Option<Name> {
    let CodeView::Let { decl, .. } = c.view() else {
        return None;
    };
    match decl.value().view() {
        LetValueView::Const { decl_name, .. } => Some(decl_name.clone()),
        LetValueView::Fap { r#fn, .. } | LetValueView::Pap { r#fn, .. } => Some(r#fn.clone()),
        _ => None,
    }
}

fn decl_name(d: &Decl) -> Name {
    d.to_signature().name().clone()
}

struct Topo<'d> {
    decls_map: HashMap<Name, &'d Decl>,
    seen: HashSet<Name>,
    order: Vec<Decl>,
    env: lean_types::lean::environment::LeanEnvironment,
}

impl<'d> Topo<'d> {
    /// `toposort.process decl`.
    fn process(&mut self, decl: &'d Decl) {
        let n = decl_name(decl);
        if self.seen.contains(&n) {
            return;
        }
        self.seen.insert(n.clone());
        if let DeclValueView::Code { code } = decl.value().view() {
            let mut called = Vec::new();
            code_for_each(code, &mut |c| {
                if let Some(n) = let_called_const(c) {
                    called.push(n);
                }
            });
            for c in called {
                self.visit_const(&c);
            }
        }
        let init = crate::compiler_ir::compiler::init_attr::get_builtin_init_fn_name_for_q(
            self.env.clone(),
            n.clone(),
        );
        let init = match init.get() {
            Some(i) => Some(i.clone()),
            None => crate::compiler_ir::compiler::init_attr::get_init_fn_name_for_q(
                self.env.clone(),
                n.clone(),
            )
            .get()
            .cloned(),
        };
        if let Some(i) = init {
            self.visit_const(&i);
        }
        self.order.push(decl.clone());
    }

    /// `toposort.visitConst declName`.
    fn visit_const(&mut self, n: &Name) {
        if let Some(d) = self.decls_map.get(n).copied() {
            self.process(d);
        }
    }
}

/// `toposort decls`.
pub fn toposort(m: &mut CompilerM<'_>, decls: &[Decl]) -> Vec<Decl> {
    use crate::core::rt::core_m::CoreOps;
    // `Std.HashMap.ofArray`: a later declaration of the same name replaces an earlier one.
    let mut decls_map = HashMap::new();
    for d in decls {
        decls_map.insert(decl_name(d), d);
    }
    let mut t = Topo {
        decls_map,
        seen: HashSet::new(),
        order: Vec::with_capacity(decls.len()),
        env: m.inner().env(),
    };
    for d in decls {
        t.process(d);
    }
    t.order
}

/// Port entries of `Lean.Compiler.LCNF.Toposort`.
pub mod entries {
    use super::*;

    /// `toposortDecls` (the pass's `run`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.toposortDecls", boxed, repr(x0 = u8))]
    pub fn toposort_decls(
        m: &mut CompilerM<'_>,
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decls: LArray<Decl>,
    ) -> Result<LArray<Decl>, Exception> {
        let v: Vec<Decl> = decls.iter().cloned().collect();
        Ok(LArray::from_vec(super::toposort(m, &v)))
    }

    /// `toposortPass`'s `run` (its `_lam_0`, LCNF/Toposort.lean): `toposortDecls` over the
    /// purity and the declarations as compiled code passes them. FR46's `toposortPass` object
    /// closes over it.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.toposortPass._lam_0",
        via = "Lean.Compiler.LCNF.CompilerM",
        boxed
    )]
    pub fn toposort_pass_lam_0(
        m: &mut CompilerM<'_>,
        pu: u8,
        decls: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, Exception> {
        use lean_obj::Value as _;
        let pu = if pu == 0 {
            lean_types::lean::compiler::lcnf::basic::Purity::Pure
        } else {
            lean_types::lean::compiler::lcnf::basic::Purity::Impure
        };
        Ok(toposort_decls(m, pu, LArray::from_obj(decls))?.into_obj())
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_compiler_lcnf_phase_topurity(a0: u8) -> u8 = "l_Lean_Compiler_LCNF_Phase_toPurity";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_toposortpass_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_toposortPass___lam__0___boxed" / 7;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.toposortPass", module = "Lean.Compiler.LCNF.Toposort")] pub c_l_lean_compiler_lcnf_toposortpass "Lean.Compiler.LCNF.toposortPass" = {
        let v99_x_1 = 2u8;
        let v100_x_1 = f_l_lean_compiler_lcnf_phase_topurity(v99_x_1);
        let v100_x_2 = boxed(v100_x_1 as usize);
        let v101_x_1 = obj(p_l_lean_compiler_lcnf_toposortpass_lam_0_boxed_1(v100_x_2.clone()));
        let v98_x_1 = s("toposort");
        let v101_x_2 = f_l_lean_name_mkstr1(v98_x_1.clone());
        let v101_x_3 = 0u8;
        let v101_x_4 = 2u8;
        let v101_x_5 = nat(0);
        ctor(0, [v101_x_5.clone(), v101_x_2.clone(), v101_x_1.clone()], 3).u8(0, v101_x_4).u8(1, v101_x_4).u8(2, v101_x_3).finish()
    } }
}
