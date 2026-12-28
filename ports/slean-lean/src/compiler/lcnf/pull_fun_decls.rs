//! Port of `Lean.Compiler.LCNF.PullFunDecls` (`src/Lean/Compiler/LCNF/PullFunDecls.lean`): pulls
//! local function declarations and join points out as far as their free variables allow.

use crate::compiler::lcnf::basic::{
    FKey, FVarIdHashSet, IdSet, alt_update_code, code_update_alts, code_update_let, fun_decl_fvars,
    map_mono_m,
};
use crate::compiler_ir::array_get_bang_out_of_bounds as out_of_bounds;
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetDecl, Param, Purity,
};
use lean_types::lean::compiler::lcnf::pull_fun_decls::ToPullApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_set::HashSetExt;
use std::collections::VecDeque;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `PullFunDecls.ToPull`: a local function declaration (`is_fun`) or join point being pulled.
struct ToPull {
    is_fun: bool,
    decl: FunDecl,
    used: Used,
}

/// `ToPull.used` (`decl.collectUsed {}`), only asked which variables are in it.
#[derive(Default)]
struct Used {
    ids: slean_base::hash::table::FxHashSet<FKey>,
}

impl Used {
    /// `decl.collectUsed {}`.
    fn of_decl(decl: &FunDecl) -> Used {
        let mut k = IdSet::default();
        fun_decl_fvars(decl, &mut k);
        Used { ids: k.0 }
    }

    /// Lean's set `s`.
    fn of_lean(s: &FVarIdHashSet) -> Used {
        Used {
            ids: s.fold(
                slean_base::hash::table::FxHashSet::default(),
                |mut acc, x| {
                    acc.insert(FKey(x.clone()));
                    acc
                },
            ),
        }
    }

    /// `s.contains x`.
    fn contains(&self, x: &FVarId) -> bool {
        self.ids.contains(&FKey(x.clone()))
    }
}

/// `PullM`'s state, the `List ToPull` with its head first, and how many of the declarations being
/// pulled (in the list, or in an enclosing `addToPull`'s saved one) use each variable: a variable
/// none uses has no dependents, found without asking each declaration (a long run of `let`s asked
/// every pending declaration at each `let`). Pass-internal (spec 023 FR71).
#[derive(Default)]
struct PullState {
    list: Vec<ToPull>,
    uses: slean_base::hash::table::FxHashMap<FVarId, u32>,
}

impl PullState {
    /// `p`'s variables counted as used by a declaration being pulled.
    fn count(&mut self, p: &ToPull) {
        for x in &p.used.ids {
            *self.uses.entry(x.0.clone()).or_insert(0) += 1;
        }
    }

    /// `p`, out of the state, no longer counted.
    fn uncount(&mut self, p: &ToPull) {
        for x in &p.used.ids {
            if let Some(n) = self.uses.get_mut(&x.0) {
                *n -= 1;
                if *n == 0 {
                    self.uses.remove(&x.0);
                }
            }
        }
    }
}

/// `PullFunDecls.findFVarDirectDeps`: takes out of the state the declarations that use
/// `fvar_id`. Lean's `go` prepends, so both the kept state and the result come out reversed.
fn find_fvar_direct_deps(st: &mut PullState, fvar_id: &FVarId) -> Vec<ToPull> {
    if !st.uses.contains_key(fvar_id) || !st.list.iter().any(|info| info.used.contains(fvar_id)) {
        return Vec::new();
    }
    let (mut dep, mut keep): (Vec<ToPull>, Vec<ToPull>) = std::mem::take(&mut st.list)
        .into_iter()
        .partition(|a| a.used.contains(fvar_id));
    keep.reverse();
    dep.reverse();
    st.list = keep;
    for p in &dep {
        st.uncount(p);
    }
    dep
}

/// `PullFunDecls.findFVarDepsFixpoint`.
fn find_fvar_deps_fixpoint(st: &mut PullState, todo: Vec<ToPull>) -> Vec<ToPull> {
    let mut todo: VecDeque<ToPull> = todo.into();
    let mut acc = Vec::new();
    while let Some(p) = todo.pop_front() {
        let ps_new = find_fvar_direct_deps(st, p.decl.fvar_id());
        // `psNew ++ ps`.
        for x in ps_new.into_iter().rev() {
            todo.push_front(x);
        }
        acc.push(p);
    }
    acc
}

/// `PullFunDecls.findFVarDeps`.
fn find_fvar_deps(st: &mut PullState, fvar_id: &FVarId) -> Vec<ToPull> {
    let ps = find_fvar_direct_deps(st, fvar_id);
    find_fvar_deps_fixpoint(st, ps)
}

/// `PullFunDecls.findParamsDeps`.
fn find_params_deps(st: &mut PullState, params: &LArray<Param>) -> Vec<ToPull> {
    let mut acc = Vec::new();
    for param in params.iter() {
        acc.extend(find_fvar_deps(st, param.fvar_id()));
    }
    acc
}

/// `PullFunDecls.ToPull.attach`.
fn to_pull_attach(p: &ToPull, k: Code) -> Code {
    if p.is_fun {
        Code::fun(p.decl.clone(), k)
    } else {
        Code::jp(p.decl.clone(), k)
    }
}

impl ToPull {
    /// `ToPull`'s `Inhabited` default.
    fn none() -> ToPull {
        ToPull {
            is_fun: false,
            decl: FunDecl::from_obj(
                crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_fun_decl(
                    Purity::Pure as u8,
                ),
            ),
            used: Default::default(),
        }
    }
}

/// `PullFunDecls.attach.visit i`: declaration `i` goes above the unvisited ones that use it.
fn attach_visit(ps: &[ToPull], visited: &mut [bool], k: &mut Code, i: usize) {
    if visited
        .get(i)
        .copied()
        .unwrap_or_else(|| out_of_bounds(false))
    {
        return;
    }
    match visited.get_mut(i) {
        Some(v) => *v = true,
        None => out_of_bounds(()),
    }
    let none;
    let pi = match ps.get(i) {
        Some(p) => p,
        None => {
            none = out_of_bounds(ToPull::none());
            &none
        }
    };
    for j in 0..ps.len() {
        // (`visited` can be another state's, with fewer.)
        let visited_j = visited.get(j).copied();
        if !visited_j.unwrap_or_else(|| out_of_bounds(false))
            && ps[j].used.contains(pi.decl.fvar_id())
        {
            attach_visit(ps, visited, k, j);
        }
    }
    *k = to_pull_attach(pi, k.clone());
}

/// `PullFunDecls.attach`: each declaration goes above the ones that use it.
fn attach(ps: &[ToPull], k: Code) -> Code {
    let mut visited = vec![false; ps.len()];
    let mut k = k;
    for i in 0..ps.len() {
        attach_visit(ps, &mut visited, &mut k, i);
    }
    k
}

/// `PullFunDecls.attachFVarDeps`.
fn attach_fvar_deps(st: &mut PullState, fvar_id: &FVarId, k: Code) -> Code {
    let ps = find_fvar_deps(st, fvar_id);
    attach(&ps, k)
}

/// `PullFunDecls.attachParamsDeps`.
fn attach_params_deps(st: &mut PullState, params: &LArray<Param>, k: Code) -> Code {
    let ps = find_params_deps(st, params);
    attach(&ps, k)
}

/// `PullFunDecls.attachJps`.
fn attach_jps(st: &mut PullState, k: Code) -> Code {
    let (funs, jps): (Vec<ToPull>, Vec<ToPull>) = std::mem::take(&mut st.list)
        .into_iter()
        .partition(|info| info.is_fun);
    st.list = funs;
    for p in &jps {
        st.uncount(p);
    }
    let jps = find_fvar_deps_fixpoint(st, jps);
    attach(&jps, k)
}

/// `PullFunDecls.addToPull`.
fn add_to_pull(m: &mut CompilerM<'_>, st: &mut PullState, is_fun: bool, decl: &FunDecl) -> Res<()> {
    // The saved declarations stay counted: a variable of the code below is none of theirs.
    let saved = std::mem::take(&mut st.list);
    let mut value = pull(m, st, decl.value())?;
    value = attach_params_deps(st, decl.params(), value);
    if is_fun {
        // A local function cannot jump to join points declared outside of it.
        value = attach_jps(st, value);
    }
    // `decl.update' decl.type value`.
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        decl.clone(),
        decl.r#type().clone(),
        decl.params().clone(),
        value,
    )?;
    let used = Used::of_decl(&decl);
    // `{ isFun, decl, used } :: s ++ saved`.
    let p = ToPull { is_fun, decl, used };
    st.count(&p);
    let mut new = vec![p];
    new.append(&mut st.list);
    new.extend(saved);
    st.list = new;
    Ok(())
}

/// `PullFunDecls.pull`. A `let`'s continuation is pulled before the `let` is rebuilt; the spine
/// of `let`s, `fun`s and join points is walked here with the pending `let`s kept on a stack.
fn pull(m: &mut CompilerM<'_>, st: &mut PullState, code: &Code) -> Res<Code> {
    let mut lets: Vec<(Code, LetDecl)> = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                lets.push((c.clone(), decl.clone()));
                k.clone()
            }
            CodeView::Fun { decl, k } => {
                add_to_pull(m, st, true, decl)?;
                k.clone()
            }
            CodeView::Jp { decl, k } => {
                add_to_pull(m, st, false, decl)?;
                k.clone()
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                    AltView::Default { code: k } => Ok(alt_update_code(alt, pull(m, st, k)?)),
                    AltView::Alt {
                        params, code: k, ..
                    } => {
                        let k = pull(m, st, k)?;
                        let k = attach_params_deps(st, params, k);
                        Ok(alt_update_code(alt, k))
                    }
                    AltView::CtorAlt { .. } => unreachable!("pure LCNF code has no `ctorAlt`"),
                })?;
                break code_update_alts(&c, alts);
            }
            CodeView::Return { .. } | CodeView::Unreach { .. } | CodeView::Jmp { .. } => {
                break c.clone();
            }
            _ => unreachable!("PullFunDecls.pull: impure code"),
        };
        c = next;
    };
    while let Some((node, decl)) = lets.pop() {
        k = attach_fvar_deps(st, decl.fvar_id(), k);
        k = code_update_let(&node, decl, k);
    }
    Ok(k)
}

/// `Lean.Compiler.LCNF.Decl.pullFunDecls`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.pullFunDecls", boxed)]
pub fn decl_pull_fun_decls(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut st = PullState::default();
    let value = match decl.value().view() {
        // `mapCodeM pull` then `mapCode (attach ps.toArray)`.
        DeclValueView::Code { code } => {
            let c = pull(m, &mut st, code)?;
            DeclValue::code(attach(&st.list, c))
        }
        // `mapCode` rebuilds an extern value.
        DeclValueView::Extern { extern_attr_data } => DeclValue::r#extern(extern_attr_data.clone()),
    };
    Ok(decl.with_value(value))
}

lean_obj::import! {
    /// `Decl.pullFunDecls` as a closure over its exported entry.
    pub pap fn decl_pull_fun_decls_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Decl_pullFunDecls___boxed" / 6;
}

/// `pullFunDecls : Pass := .mkPerDeclaration `pullFunDecls .base Decl.pullFunDecls`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.pullFunDecls",
    module = "Lean.Compiler.LCNF.PullFunDecls"
)]
pub fn pull_fun_decls() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::init::prelude::Name;
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        Name::str(Name::anonymous(), lean_obj::LString::new("pullFunDecls")),
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Base as u8,
        ),
        lean_obj::Value::into_obj(decl_pull_fun_decls_closure()),
        lean_obj::Nat::small(0),
    )
}

/// Port entries of PullFunDecls' functions: those over `PullFunDeclsM` on its `List ToPull` state
/// (the port's state, head first, converted in and back, also after an error), the others on
/// Lean's values.
pub mod entries {
    use super::*;
    use lean_obj::Obj;
    use lean_types::lean::compiler::lcnf::pull_fun_decls::ToPull as LToPull;

    use lean_types::{Boxed, Prod};

    fn from_lean(p: &LToPull) -> ToPull {
        ToPull {
            is_fun: p.is_fun(),
            decl: p.decl().clone(),
            used: Used::of_lean(p.used()),
        }
    }

    type AttachState = Prod<Code, LArray<Boxed<bool>>>;

    fn attach_state(s: &AttachState) -> (Code, Vec<bool>) {
        (s.fst().clone(), s.snd().iter().map(|b| b.get()).collect())
    }

    /// `StateM`'s `((), s)`.
    fn unit_result(k: Code, visited: Vec<bool>) -> Obj {
        let s: AttachState = Prod::new(
            k,
            LArray::from_vec(visited.into_iter().map(Boxed::new).collect()),
        );
        Prod::<Obj, AttachState>::new(Obj::boxed(0), s).into_obj()
    }

    fn index(i: &lean_obj::Nat) -> usize {
        i.to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or(usize::MAX)
    }

    /// `attach.go`: `visit i` for every declaration in order.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.PullFunDecls.0.Lean.Compiler.LCNF.PullFunDecls.attach.go",
        boxed
    )]
    pub fn attach_go(ps: &LArray<LToPull>, s: AttachState) -> Obj {
        let ps: Vec<ToPull> = ps.iter().map(from_lean).collect();
        let (mut k, mut visited) = attach_state(&s);
        for i in 0..ps.len() {
            super::attach_visit(&ps, &mut visited, &mut k, i);
        }
        unit_result(k, visited)
    }

    /// `attach.visit i`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.PullFunDecls.0.Lean.Compiler.LCNF.PullFunDecls.attach.visit",
        boxed
    )]
    pub fn attach_visit(ps: &LArray<LToPull>, i: &lean_obj::Nat, s: AttachState) -> Obj {
        let ps: Vec<ToPull> = ps.iter().map(from_lean).collect();
        let (mut k, mut visited) = attach_state(&s);
        super::attach_visit(&ps, &mut visited, &mut k, index(i));
        unit_result(k, visited)
    }

    /// `attach.visited i`: `(← get).2[i]!`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.PullFunDecls.0.Lean.Compiler.LCNF.PullFunDecls.attach.visited",
        boxed
    )]
    pub fn attach_visited(i: &lean_obj::Nat, s: AttachState) -> Obj {
        let v = s.snd().get(index(i)).map(|b| b.get());
        let v = v.unwrap_or_else(|| super::out_of_bounds(false));
        Prod::<Boxed<bool>, AttachState>::new(Boxed::new(v), s).into_obj()
    }
}
