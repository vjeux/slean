//! The entries of `Lean/Compiler/LCNF/Simp/Main.lean` in Lean's `SimpM`: each one builds the
//! Rust simplifier from `Simp.Context`, `Simp.State` and `DiscrM.Context`, runs the Rust
//! function, and writes the state back (spec 023 FR71: the simplifier's state is a Rust struct).
//! The Rust pass itself (`Decl.simp`) never goes through here; these serve compiled callers.

use super::*;
use lean_obj::{Obj, Value};
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

use slean_rt::containers::tree_set::TreeSetExt;

use lean_types::lean::compiler::lcnf::simp::discr_m::{self, CtorInfoView};
use lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfo as LeanInlineCandidateInfo;
use lean_types::lean::compiler::lcnf::simp::simp_m;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::LcnfSimpM;

/// `Name.quickCmp` on the variables' names: the order of `FVarIdMap` and `FVarIdSet`.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    use lean_types::lean::expr::FVarIdApi as _;
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX)
}

impl Simp {
    /// The simplifier of `ctx`, `st` and the discriminant context `discr`.
    fn of_lean(ctx: &simp_m::Context, st: &simp_m::State, discr: &discr_m::Context) -> Simp {
        let c = ctx.config();
        let mut s = Simp::new(Config {
            eta_poly: c.eta_poly(),
            inline_partial: c.inline_partial(),
            implemented_by: c.implemented_by(),
            inline_defs: c.inline_defs(),
        });
        let mut stack: Vec<Name> = ctx.inline_stack().iter().cloned().collect();
        stack.reverse();
        s.inline_stack = stack;
        let occs =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::from_obj(
                ctx.inline_stack_occs().clone(),
            );
        s.inline_stack_occs = occs.foldl(FxHashMap::default(), |mut acc, k, v| {
            acc.insert(NameKey(k.clone()), nat_usize(v));
            acc
        });
        let ctors = TreeMap::<FVarId, Obj>::from_obj(discr.discr_ctor_map().clone());
        s.discr.discr_ctor_map = ctors.foldl(FxHashMap::default(), |mut acc, k, v| {
            let info = match lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo::cast_ref(v)
                .view()
            {
                CtorInfoView::Ctor { val, args } => CtorInfo::Ctor {
                    val: val.clone(),
                    args: args.clone(),
                },
                CtorInfoView::NatVal { n } => CtorInfo::NatVal(n.clone()),
            };
            acc.insert(FKey(k.clone()), info);
            acc
        });
        let discrs = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Expr, FVarId>::from_obj(
            discr.ctor_discr_map().clone(),
        );
        s.discr.ctor_discr_map = discrs.foldl(FxHashMap::default(), |mut acc, k, v| {
            acc.insert(ExprKey(k.clone()), v.clone());
            acc
        });
        for k in s.discr.ctor_discr_map.keys() {
            let f = crate::data::vocab::expr::get_app_fn(&k.0);
            if let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() {
                *s.discr
                    .ctor_heads
                    .entry(NameKey(decl_name.clone()))
                    .or_insert(0) += 1;
            }
        }
        s.subst = HashMap::from_obj(st.subst().clone());
        s.used = st.used().foldl(FxHashSet::default(), |mut acc, k| {
            acc.insert(FKey(k.clone()));
            acc
        });
        s.binder_renaming = TreeMap::from_obj(st.binder_renaming().clone());
        s.fun_decl_info =
            crate::compiler::lcnf::overlay::OverlayMap::over(st.fun_decl_info_map().map().clone());
        s.simplified = st.simplified();
        s.visited = nat_usize(st.visited());
        s.inline = nat_usize(st.inline());
        s.inline_local = nat_usize(st.inline_local());
        s
    }

    /// `Simp.State` of the simplifier, `used` extended from `orig`'s (a set ordered by name, so
    /// the insertion order is not observable).
    fn lean_state(&self, orig: &simp_m::State) -> simp_m::State {
        let mut used: TreeSet<FVarId> = orig.used().clone();
        for k in &self.used {
            if !used.contains(fvar_cmp, &k.0) {
                used = used.insert(fvar_cmp, k.0.clone());
            }
        }
        let n = |v: usize| Nat::from_u64(v as u64);
        simp_m::State::mk(
            self.subst.clone().into_obj(),
            used,
            self.binder_renaming.clone().into_obj(),
            FunDeclInfoMap::mk(self.fun_decl_info.to_lean()),
            self.simplified,
            n(self.visited),
            n(self.inline),
            n(self.inline_local),
        )
    }
}

/// `f` on the simplifier of `m`'s context and state, the state written back afterwards, also
/// when `f` fails (`StateRefT` keeps the updates before an exception).
fn with_simp<T>(
    m: &mut LcnfSimpM<'_>,
    f: impl FnOnce(&mut Simp, &mut CompilerM<'_>) -> Res<T>,
) -> Res<T> {
    let ctx = m.ctx().clone();
    let st = m.get_state();
    let discr = m.inner().ctx().clone();
    let mut s = Simp::of_lean(&ctx, &st, &discr);
    let r = f(&mut s, m.inner_mut().inner_mut());
    let new = s.lean_state(&st);
    m.state().set(new);
    r
}

fn some<T: Value>(o: Option<T>) -> lean_types::Option<T> {
    match o {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `oneExitPointQuick code`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick",
    boxed
)]
pub fn one_exit_point_quick_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}

/// `oneExitPointQuick.go code`: the same walk (the wrapper only starts it).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.Main.0.Lean.Compiler.LCNF.Simp.oneExitPointQuick.go",
    boxed
)]
pub fn one_exit_point_quick_go_entry(code: &Code) -> bool {
    super::main::one_exit_point_quick(code)
}

/// `Simp.specializePartialApp info`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.specializePartialApp", boxed)]
pub fn specialize_partial_app(
    m: &mut LcnfSimpM<'_>,
    info: LeanInlineCandidateInfo,
) -> Res<FunDecl> {
    let info = InlineCandidateInfo {
        params: info.params().clone(),
        value: info.value().clone(),
        f_type: info.f_type().clone(),
        args: info.args().clone(),
        recursive: info.recursive(),
    };
    with_simp(m, |s, cm| s.specialize_partial_app(cm, &info))
}

/// `Simp.inlineJp? fvarId args`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineJp?", boxed)]
pub fn inline_jp_q(
    m: &mut LcnfSimpM<'_>,
    fvar_id: &FVarId,
    args: LArray<Arg>,
) -> Res<lean_types::Option<Code>> {
    with_simp(m, |s, cm| s.inline_jp(cm, fvar_id, &args)).map(some)
}

/// `Simp.etaPolyApp? letDecl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.etaPolyApp?", boxed)]
pub fn eta_poly_app_q(
    m: &mut LcnfSimpM<'_>,
    let_decl: LetDecl,
) -> Res<lean_types::Option<FunDecl>> {
    with_simp(m, |s, cm| s.eta_poly_app(cm, &let_decl)).map(some)
}

/// `Simp.isReturnOf c fvarId`: `c` returns `fvarId` after the substitution.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isReturnOf", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn is_return_of(m: &mut LcnfSimpM<'_>, c: Code, fvar_id: &FVarId) -> Res<bool> {
    with_simp(m, |s, _| {
        Ok(match c.view() {
            CodeView::Return { fvar_id: g } => match s.norm_fvar(g) {
                NormFVarResult::Fvar(h) => h.key_eq(fvar_id),
                NormFVarResult::Erased => false,
            },
            _ => false,
        })
    })
}

/// `Simp.elimVar? value`: the variable of `value` when it is a variable without arguments.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.elimVar?", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn elim_var_q(m: &mut LcnfSimpM<'_>, value: &LetValue) -> Res<lean_types::Option<FVarId>> {
    let _ = m;
    Ok(match value.view() {
        LetValueView::Fvar { fvar_id, args } if args.is_empty() => {
            lean_types::Option::some(fvar_id.clone())
        }
        _ => lean_types::Option::none(),
    })
}

/// `Simp.inlineApp? letDecl k`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineApp?", boxed)]
pub fn inline_app_q(
    m: &mut LcnfSimpM<'_>,
    let_decl: LetDecl,
    k: Code,
) -> Res<lean_types::Option<Code>> {
    with_simp(m, |s, cm| s.inline_app(cm, &let_decl, &k)).map(some)
}

/// `Simp.simpFunDecl decl`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpFunDecl", boxed)]
pub fn simp_fun_decl(m: &mut LcnfSimpM<'_>, decl: FunDecl) -> Res<FunDecl> {
    with_simp(m, |s, cm| s.simp_fun_decl(cm, &decl))
}

/// `Simp.simpCasesOnCtor? cases`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpCasesOnCtor?", boxed)]
pub fn simp_cases_on_ctor_q(m: &mut LcnfSimpM<'_>, cases: Cases) -> Res<lean_types::Option<Code>> {
    with_simp(m, |s, cm| s.simp_cases_on_ctor(cm, &cases)).map(some)
}

/// `Simp.simp code`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simp", owned_slots = [5], boxed)]
pub fn simp(m: &mut LcnfSimpM<'_>, code: Code) -> Res<Code> {
    with_simp(m, |s, cm| s.simp(cm, &code))
}
