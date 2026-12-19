//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Homomorphism.lean`: the homomorphism
//! solver's hooks (`internalize`, `processNewEq`, `processNewDiseq`), `init` and the state getters,
//! `markSourceTerm`, `firePreds`, `maskOnesZeros?`, the `Nat` term builders and the two simprocs
//! (`andMaskSimproc`, `mulLargeCoeffSimproc`), with `Structural.isInstHAndNat` and
//! `isInstHModNat` (`NatInstTesters.lean`) as local helpers. `mkRewriter` and `applyHomo?` (which
//! build the rewriting closures and run `Sym.Simp`) stay Lean's.
//!
//! Safe code over the `GoalM` / `SimpM` handles, lean-types views and lean-containers; entries
//! from export!.

use crate::grind::handles::Res;
use crate::name;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

name! {
    EQ = "Eq",
    HEQ_FORBIDDEN = "HEq",
    NAT = "Nat",
    HAND_HAND = "HAnd.hAnd",
    HMOD_HMOD = "HMod.hMod",
    HMUL_HMUL = "HMul.hMul",
    HDIV_HDIV = "HDiv.hDiv",
    EQ_REFL = "Eq.refl",
    NOT = "Not",
    ONES_AND_EQ_MOD = "Lean.Grind.Nat.ones_and_eq_mod",
    AND_EQ_MOD = "Lean.Grind.Nat.and_eq_mod",
    ONES_ZEROS_AND_EQ_DIV_MOD_MUL = "Lean.Grind.Nat.ones_zeros_and_eq_div_mod_mul",
    AND_EQ_DIV_MOD_MUL = "Lean.Grind.Nat.and_eq_div_mod_mul",
    MUL_MOD_EQ_SUB_MUL_MOD_PRIME = "Lean.Grind.Nat.mul_mod_eq_sub_mul_mod'",
    MUL_MOD_EQ_SUB_MUL_MOD = "Lean.Grind.Nat.mul_mod_eq_sub_mul_mod",
    INST_H_AND_OF_AND_OP = "instHAndOfAndOp",
    NAT_INST_AND_OP = "Nat.instAndOp",
    INST_H_MOD = "instHMod",
    NAT_INST_MOD = "Nat.instMod",
}

/// `maskOnesZeros? c`: `(n, k)` when `c`'s bits are `n` ones followed by `k` zeros.
pub fn mask_ones_zeros_q(c: &Nat) -> Option<(Nat, Nat)> {
    if *c == Nat::small(0) {
        return None;
    }
    let k = log2(&c.lxor(&c.sub(&Nat::small(1))));
    let c = c.shiftr(&k);
    let n = log2(&c).add(&Nat::small(1));
    if c.add(&Nat::small(1)) != Nat::small(1).shiftl(&n) {
        return None;
    }
    Some((n, k))
}

/// `Nat.log2 n` (`0` for `0`).
fn log2(n: &Nat) -> Nat {
    let mut r = 0u64;
    let mut x = n.clone();
    let two = Nat::small(2);
    while x >= two {
        x = x.shiftr(&Nat::small(1));
        r += 1;
    }
    Nat::from_u64(r)
}

fn nat_ty() -> Expr {
    Expr::r#const(NAT.get().clone(), List::nil())
}

fn levels(n: usize) -> List<lean_types::lean::level::Level> {
    List::from_vec(vec![lean_types::lean::level::Level::zero(); n])
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

/// `mkNatDiv a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.mkNatDiv"
)]
pub fn mk_nat_div(a: Expr, b: Expr) -> Expr {
    let inst = crate::lean_globals::lean::expr::NAT_MK_INST_H_DIV
        .get()
        .clone();
    app_n(
        Expr::r#const(HDIV_HDIV.get().clone(), levels(3)),
        &[nat_ty(), nat_ty(), nat_ty(), inst, a, b],
    )
}

/// `mkNatMod a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.mkNatMod"
)]
pub fn mk_nat_mod(a: Expr, b: Expr) -> Expr {
    let inst = crate::lean_globals::lean::expr::NAT_MK_INST_H_MOD
        .get()
        .clone();
    app_n(
        Expr::r#const(HMOD_HMOD.get().clone(), levels(3)),
        &[nat_ty(), nat_ty(), nat_ty(), inst, a, b],
    )
}

/// `mkNatEqRefl a` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.mkNatEqRefl"
)]
pub fn mk_nat_eq_refl(a: Expr) -> Expr {
    let one = lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero());
    app_n(
        Expr::r#const(EQ_REFL.get().clone(), List::from_vec(vec![one])),
        &[nat_ty(), a],
    )
}

fn nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `let_expr n args… := e` (`e.cleanupAnnotations`, then the spine).
fn app_of(e: &Expr, n: &Name, arity: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args(e, n, arity)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn rfl() -> SResult {
    crate::sym::simp::simp_m::mk_rfl_result(false, false)
}

fn step(e: Expr, h: Expr) -> SResult {
    SResult::step(e, h, false, false)
}

fn simp_meta<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    crate::sym::simp::simp_m::meta(d)
}

/// `andMaskSimproc e` (private): `x &&& c` with `c` a mask of ones (and zeros) as `%`/`/`/`*`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.andMaskSimproc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn and_mask_simproc(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let Some(args) = app_of(&e, HAND_HAND.get(), 6) else {
        return Ok(rfl());
    };
    let (alpha, inst, a, b) = (&args[0], &args[3], &args[4], &args[5]);
    if !is_const_of(alpha, NAT.get()) {
        return Ok(rfl());
    }
    if !structural_is_inst_h_and_nat(simp_meta(d), inst) {
        return Ok(rfl());
    }
    let (x, c, c_val, flipped) = if let Some(v) = crate::sym::lit_values::get_nat_value(b) {
        (a.clone(), b.clone(), v, false)
    } else if let Some(v) = crate::sym::lit_values::get_nat_value(a) {
        (b.clone(), a.clone(), v, true)
    } else {
        return Ok(rfl());
    };
    let Some((n, k)) = mask_ones_zeros_q(&c_val) else {
        return Ok(rfl());
    };
    let n_e = nat_lit(&n);
    let q = nat_lit(&Nat::small(1).shiftl(&n));
    if k == Nat::small(0) {
        let e2 = crate::sym::sym_m::share(
            crate::sym::simp::simp_m::sym(d),
            mk_nat_mod(x.clone(), q.clone()),
        )?;
        let thm = if flipped {
            ONES_AND_EQ_MOD.get()
        } else {
            AND_EQ_MOD.get()
        };
        let h = app_n(
            Expr::r#const(thm.clone(), List::nil()),
            &[
                x,
                c.clone(),
                q.clone(),
                n_e,
                mk_nat_eq_refl(c),
                mk_nat_eq_refl(q),
            ],
        );
        Ok(step(e2, h))
    } else {
        let k_e = nat_lit(&k);
        let p = nat_lit(&Nat::small(1).shiftl(&k));
        let mul = crate::data::vocab::expr3::mk_nat_mul(
            mk_nat_mod(mk_nat_div(x.clone(), p.clone()), q.clone()),
            p.clone(),
        );
        let e2 = crate::sym::sym_m::share(crate::sym::simp::simp_m::sym(d), mul)?;
        let thm = if flipped {
            ONES_ZEROS_AND_EQ_DIV_MOD_MUL.get()
        } else {
            AND_EQ_DIV_MOD_MUL.get()
        };
        let h = app_n(
            Expr::r#const(thm.clone(), List::nil()),
            &[
                x,
                c.clone(),
                p.clone(),
                q.clone(),
                k_e,
                n_e,
                mk_nat_eq_refl(c),
                mk_nat_eq_refl(p),
                mk_nat_eq_refl(q),
            ],
        );
        Ok(step(e2, h))
    }
}

/// `mulLargeCoeffSimproc e` (private): `(c * x) % m` with `c < m < 2c` as `(m - ((m - c) * x) % m) % m`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.mulLargeCoeffSimproc", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn mul_large_coeff_simproc(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let Some(args) = app_of(&e, HMOD_HMOD.get(), 6) else {
        return Ok(rfl());
    };
    let (alpha, inst_mod, p, m_e) = (&args[0], &args[3], &args[4], &args[5]);
    if !is_const_of(alpha, NAT.get()) {
        return Ok(rfl());
    }
    if !structural_is_inst_h_mod_nat(simp_meta(d), inst_mod) {
        return Ok(rfl());
    }
    let Some(m) = crate::sym::lit_values::get_nat_value(m_e) else {
        return Ok(rfl());
    };
    let Some(pargs) = app_of(p, HMUL_HMUL.get(), 6) else {
        return Ok(rfl());
    };
    let (inst_mul, a, b) = (&pargs[3], &pargs[4], &pargs[5]);
    if !crate::meta::inst_testers::exports::nat_s_is_inst_h_mul_nat(simp_meta(d), inst_mul.clone())?
    {
        return Ok(rfl());
    }
    let (x, c_e, c, flipped) = if let Some(c) = crate::sym::lit_values::get_nat_value(a) {
        (b.clone(), a.clone(), c, false)
    } else if let Some(c) = crate::sym::lit_values::get_nat_value(b) {
        (a.clone(), b.clone(), c, true)
    } else {
        return Ok(rfl());
    };
    if !(c < m && m < Nat::small(2).mul(&c)) {
        return Ok(rfl());
    }
    let c2_e = nat_lit(&m.sub(&c));
    let inner = mk_nat_mod(
        crate::data::vocab::expr3::mk_nat_mul(c2_e.clone(), x.clone()),
        m_e.clone(),
    );
    let e2 = mk_nat_mod(
        crate::data::vocab::expr3::mk_nat_sub(m_e.clone(), inner),
        m_e.clone(),
    );
    let e2 = crate::sym::sym_m::share(crate::sym::simp::simp_m::sym(d), e2)?;
    let thm = if flipped {
        MUL_MOD_EQ_SUB_MUL_MOD_PRIME.get()
    } else {
        MUL_MOD_EQ_SUB_MUL_MOD.get()
    };
    let h = app_n(
        Expr::r#const(thm.clone(), List::nil()),
        &[x, c_e, c2_e, m_e.clone(), mk_nat_eq_refl(m_e.clone())],
    );
    Ok(step(e2, h))
}

// C entry signatures (owned arguments where the compiled code passes them owned).
/// `maskOnesZeros?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.maskOnesZeros?",
    boxed
)]
pub fn entry_mask_ones_zeros_q(c: &Nat) -> lean_types::Option<Prod<Nat, Nat>> {
    lean_types::Option::from_option(mask_ones_zeros_q(c).map(|(n, k)| Prod::new(n, k)))
}

/// `Structural.isInstHAndNat e` (`NatInstTesters.lean`): `instHAndOfAndOp _ Nat.instAndOp`.
pub fn structural_is_inst_h_and_nat(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> bool {
    use crate::meta::expr_match::safe::app_args_m;
    let Some(args) = app_args_m(m, e, INST_H_AND_OF_AND_OP.get(), 2) else {
        return false;
    };
    app_args_m(m, &args[1], NAT_INST_AND_OP.get(), 0).is_some()
}

/// `Structural.isInstHModNat e` (`NatInstTesters.lean`): `instHMod _ Nat.instMod`.
pub fn structural_is_inst_h_mod_nat(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> bool {
    use crate::meta::expr_match::safe::app_args_m;
    let Some(args) = app_args_m(m, e, INST_H_MOD.get(), 2) else {
        return false;
    };
    app_args_m(m, &args[1], NAT_INST_MOD.get(), 0).is_some()
}

use crate::m;
use lean_obj::{Obj, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::homomorphism::{State, StateApi};
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, GoalApi, GoalStateApi, SplitSource,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::GoalM;
use slean_rt::containers::phash_set::PersistentHashSetExt;
use slean_rt::containers::tree_set::TreeSetExt;

crate::name! {
    CLS_HOM = "grind.hom",
    CLS_HOM_PRED = "grind.hom.pred",
}

fn ext_id() -> usize {
    use lean_types::lean::meta::tactic::grind::types::SolverExtensionApi;
    crate::lean_globals::lean::meta::tactic::grind::homomorphism::HOM_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `homExt.getState`.
fn get_state(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        ),
    }
}

/// `homExt.modifyState f`.
fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `init` (private): the homomorphism theorems, predicate theorems and source types, loaded once.
fn init(g: &mut GoalM<'_>) -> Res<()> {
    if get_state(g)?.initialized() {
        return Ok(());
    }
    let core = crate::grind::handles::core(g);
    let thms = crate::grind::homomorphism::get_homo_theorems(core)?;
    let preds = crate::grind::homomorphism::get_homo_pred_theorems(core)?;
    let source_types = crate::grind::homomorphism::get_homo_source_types(core)?;
    modify_with(g, move |s| {
        s.with_initialized(true)
            .with_thms(thms)
            .with_preds(preds)
            .with_source_types(source_types)
    });
    Ok(())
}

/// `getPreds` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.getPreds", boxed, red_arg(x0 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_preds(g: &mut GoalM<'_>) -> Res<Obj> {
    init(g)?;
    Ok(get_state(g)?.preds().clone())
}

/// `getSourceTypes` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.getSourceTypes", boxed, red_arg(x0 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_source_types(g: &mut GoalM<'_>) -> Res<TreeSet<Name>> {
    init(g)?;
    Ok(get_state(g)?.source_types().clone())
}

fn quick_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `(e.getAppFn).constName?`.
fn const_head(e: &Expr) -> Option<&Name> {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    match f.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

/// `markSourceTerm e` (private): `e` marked when its type's head is a source type.
fn mark_source_term(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let tys = get_source_types(g)?;
    if tys.is_empty() {
        return Ok(());
    }
    let ty = crate::sym::infer_type::infer_type(crate::grind::handles::sym(g), e.clone())?;
    let Some(f) = const_head(&ty) else {
        return Ok(());
    };
    if tys.contains(quick_cmp, f) {
        let ext = crate::lean_globals::lean::meta::tactic::grind::homomorphism::HOM_EXT
            .get()
            .as_obj()
            .clone();
        let ext =
            lean_types::lean::meta::tactic::grind::types::SolverExtension::<Obj>::from_obj(ext);
        crate::grind::solver_ext::solver_extension_mark_term(g, &ext, e.clone())?;
    }
    Ok(())
}

/// `firePreds e generation` (private): the predicate theorems instantiated for `e`.
fn fire_preds(g: &mut GoalM<'_>, e: &Expr, generation: &Nat) -> Res<()> {
    let Some(decl_name) = const_head(e).cloned() else {
        return Ok(());
    };
    let preds = get_preds(g)?;
    let cmp = |a: &Obj, b: &Obj| quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    if slean_rt::containers::tree_map::raw::get_entry(&cmp, &preds, decl_name.obj()).is_none() {
        return Ok(());
    }
    let insts = mk_homo_pred_instances(crate::grind::handles::meta(g), &e)?;
    for (proof, prop) in insts {
        let p = prop.clone();
        crate::grind::handles::trace_goal(g, CLS_HOM_PRED.get(), |_| Ok(m!(p)))?;
        crate::grind::goal_limits::add_new_raw_fact(
            g,
            proof,
            prop,
            generation.clone(),
            SplitSource::input(),
            EMatchDiagSource::other(),
        )?;
    }
    Ok(())
}

/// `isForbidden e` (private, v4.37): equalities (translated by `processNewEq` when classes merge,
/// #15859), heterogeneous ones too from v4.37, and raw `Nat` literals (#15857, v4.37) are not
/// internalized. Before v4.37 only `Eq` applications are skipped.
fn is_forbidden(e: &Expr) -> bool {
    const_head(e).is_some_and(|h| h == EQ.get())
}

/// `internalize e parent?`: `e` rewritten by the homomorphism theorems (the result asserted equal
/// to it), or the predicate theorems fired on it.
pub fn internalize(g: &mut GoalM<'_>, e: Expr, _parent: &lean_types::Option<Expr>) -> Res<()> {
    if !crate::grind::handles::config(g).hom() {
        return Ok(());
    }
    if is_forbidden(&e) {
        return Ok(());
    }
    match crate::grind::egraph_store::hom_mark_internalized(g, &e) {
        Some(false) => return Ok(()),
        Some(true) => {}
        None => {
            let key = ExprPtr::mk(e.clone());
            let internalized =
                PersistentHashSet::<ExprPtr>::from_obj(get_state(g)?.internalized().clone());
            if internalized.contains(&key) {
                return Ok(());
            }
            modify_with(g, |s| {
                let set = PersistentHashSet::<ExprPtr>::from_obj(s.internalized().clone());
                let s = s.with_internalized(Obj::boxed(0));
                s.with_internalized(set.insert(key).into_obj())
            });
        }
    }
    mark_source_term(g, &e)?;
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    let r = apply_homo_q(g, e.clone())?;
    if let Some(p) = r.get() {
        use lean_types::lean::meta::tactic::simp::types::ResultApi;
        let (e1, h1) = (p.fst().clone(), p.snd().clone());
        let r = crate::grind::simp::preprocess_impl(g, e1)?;
        let rp = crate::simp::types::exports::result_get_proof(
            crate::grind::handles::meta(g),
            r.clone(),
        )?;
        let h =
            crate::meta::app_builder::exports::mk_eq_trans(crate::grind::handles::meta(g), h1, rp)?;
        let rexpr = r.expr().clone();
        crate::grind::internalize::internalize_impl(
            g,
            rexpr.clone(),
            generation,
            lean_types::Option::none(),
        )?;
        let (a, b) = (e.clone(), rexpr.clone());
        crate::grind::handles::trace_goal(g, CLS_HOM.get(), |_| Ok(m!(a, "\n===>\n", b)))?;
        // v4.37: ground evaluation steps proved by `Eq.refl` may only type check at default
        // transparency (#15867): the proof carries the expected proposition.
        let h = h;
        crate::grind::goal_types::push_eq(g, e, rexpr, h)
    } else {
        fire_preds(g, &e, &generation)
    }
}

/// `max (← getGeneration a) (← getGeneration b)`.
fn max_generation(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<Nat> {
    let ga = crate::grind::goal_types::get_generation(g, a)?;
    let gb = crate::grind::goal_types::get_generation(g, b)?;
    Ok(if ga >= gb { ga } else { gb })
}

/// The equality `a = b` shared and rewritten by the homomorphism theorems.
fn rewrite_eq(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<Option<(Expr, Expr, Expr)>> {
    if !crate::grind::handles::config(g).hom() {
        return Ok(None);
    }
    // v4.37 dropped this check: the solver framework only sends equalities between terms whose
    // types pass `hasSameTypeI`.

    if !crate::grind::goal_types::has_same_type(
        crate::grind::handles::meta(g),
        a.clone(),
        b.clone(),
    )? {
        return Ok(None);
    }

    let eq = crate::grind::meta_calls::mk_eq(crate::grind::handles::meta(g), a.clone(), b.clone())?;
    let eq = crate::sym::sym_m::share_common(crate::grind::handles::sym(g), eq)?;
    let r = apply_homo_q(g, eq.clone())?;
    Ok(r.get().map(|p| (eq, p.fst().clone(), p.snd().clone())))
}

/// `processNewEq a b`: the rewritten equality asserted.
#[lean_obj::lean_export("Lean.Meta.Grind.Homo.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    // v4.37's dropped `hasSameType` check is gated in `rewrite_eq` (`if_lt_4_37!`).
    let Some((eq, t, h_eq_prop)) = rewrite_eq(g, &a, &b)? else {
        return Ok(());
    };
    let pf = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
    let fact = crate::meta::app_builder::exports::mk_eq_mp_core(
        crate::grind::handles::meta(g),
        eq.clone(),
        t.clone(),
        h_eq_prop,
        pf,
    )?;
    let generation = max_generation(g, &a, &b)?;
    let (x, y) = (eq, t.clone());
    crate::grind::handles::trace_goal(g, CLS_HOM.get(), |_| Ok(m!(x, "\n===>\n", y)))?;
    crate::grind::goal_limits::add_new_raw_fact(
        g,
        fact,
        t,
        generation,
        SplitSource::input(),
        EMatchDiagSource::other(),
    )
}

/// `processNewDiseq a b`: the rewritten disequality asserted.
#[lean_obj::lean_export("Lean.Meta.Grind.Homo.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    // v4.37's dropped `hasSameType` check is gated in `rewrite_eq` (`if_lt_4_37!`).
    let Some((eq, t, h_eq_prop)) = rewrite_eq(g, &a, &b)? else {
        return Ok(());
    };
    let hne = crate::grind::diseq::mk_diseq_proof(g, a.clone(), b.clone())?;
    let not_c = Expr::r#const(NOT.get().clone(), List::nil());
    let not_eq = Expr::app(not_c.clone(), eq);
    let not_t = Expr::app(not_c.clone(), t);
    let cong = crate::meta::app_builder::exports::mk_congr_arg(
        crate::grind::handles::meta(g),
        not_c,
        h_eq_prop,
    )?;
    let fact = crate::meta::app_builder::exports::mk_eq_mp_core(
        crate::grind::handles::meta(g),
        not_eq.clone(),
        not_t.clone(),
        cong,
        hne,
    )?;
    let generation = max_generation(g, &a, &b)?;
    let (x, y) = (not_eq, not_t.clone());
    crate::grind::handles::trace_goal(g, CLS_HOM.get(), |_| Ok(m!(x, "\n===>\n", y)))?;
    crate::grind::goal_limits::add_new_raw_fact(
        g,
        fact,
        not_t,
        generation,
        SplitSource::input(),
        EMatchDiagSource::other(),
    )
}

/// `internalize`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Homo.internalize", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_internalize(g: &mut GoalM<'_>, e: Expr, parent: &lean_types::Option<Expr>) -> Res<()> {
    // v4.37's change is gated in `internalize` (`if_else_ge_4_37!`).
    internalize(g, e, parent)
}

/// `init`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.init", boxed, red_arg(x0 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_init(g: &mut GoalM<'_>) -> Res<()> {
    init(g)
}

/// `markSourceTerm`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.markSourceTerm",
    boxed
)]
pub fn entry_mark_source_term(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    mark_source_term(g, &e)
}

/// `firePreds`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.firePreds",
    boxed
)]
pub fn entry_fire_preds(g: &mut GoalM<'_>, e: Expr, generation: Nat) -> Res<()> {
    fire_preds(g, &e, &generation)
}

/// `mkHomoPredInstances e` (`Homo.lean`): the `[grind hom_pred]` theorems of `e`'s head, each
/// applied to `e`'s trailing arguments (those that fail to elaborate skipped), with their types.
pub fn mk_homo_pred_instances(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &Expr,
) -> Res<Vec<(Expr, Expr)>> {
    use lean_types::lean::meta::tactic::grind::homo::{HomoPredTheorem, HomoPredTheoremApi};
    let mut f = e;
    let mut args = Vec::new();
    while let lean_types::lean::expr::ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(Vec::new());
    };
    let preds = crate::grind::homomorphism::get_homo_pred_theorems(m.inner_mut())?;
    let cmp = |a: &Obj, b: &Obj| quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    let Some((_, thms)) =
        slean_rt::containers::tree_map::raw::get_entry(&cmp, &preds, decl_name.obj())
    else {
        return Ok(Vec::new());
    };
    let thms: Vec<HomoPredTheorem> = lean_types::List::<HomoPredTheorem>::cast_ref(thms)
        .iter()
        .cloned()
        .collect();
    let mut result = Vec::new();
    for thm in thms {
        let Some(arity) = thm.arity().to_small() else {
            continue;
        };
        if args.len() < arity {
            continue;
        }
        let xs = lean_obj::LArray::from_vec(args[args.len() - arity..].to_vec());
        let r = crate::meta::app_builder::exports::mk_app_m(m, thm.decl_name().clone(), xs)
            .and_then(|proof| {
                let ty = crate::grind::meta_calls::infer_type(m, proof.clone())?;
                Ok((proof, ty))
            });
        match r {
            Ok(p) => result.push(p),
            // `try … catch _ => pure ()`: interrupts and runtime exceptions propagate.
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
            }
        }
    }
    Ok(result)
}

/// `mkHomoPredInstances`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkHomoPredInstances", boxed)]
pub fn entry_mk_homo_pred_instances(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_obj::LArray<lean_types::Prod<Expr, Expr>>> {
    Ok(mk_homo_pred_instances(m, &e)?
        .into_iter()
        .map(|(a, b)| lean_types::Prod::new(a, b))
        .collect())
}

crate::name! {
    VH_EQ = "Eq",
    VH_IFF = "Iff",
    VH_NOT = "Not",
}

/// `validateHomoTheorem declName` (`Homo.lean`): every non-instance parameter of a `[grind hom]`
/// theorem is determined by its left-hand side (occurs in it, or in the type of a parameter that
/// does), else the rule is rejected.
pub fn validate_homo_theorem(m: &mut lean_types::monad::MetaM<'_>, decl_name: &Name) -> Res<()> {
    use crate::core::rt::trace::TraceM;
    use crate::meta::basic::MetaOps;
    use crate::meta::expr_match::safe::app_args;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let dn = decl_name.clone();
    m.forall_telescope(ty, false, move |m, xs, concl| {
        let lhs = if let Some(a) = app_args(&concl, VH_EQ.get(), 3) {
            a[1].clone()
        } else if let Some(a) = app_args(&concl, VH_IFF.get(), 2) {
            a[0].clone()
        } else if let Some(a) = app_args(&concl, VH_NOT.get(), 1) {
            a[0].clone()
        } else {
            concl.clone()
        };
        let fvar_of = |x: &Expr| match x.view() {
            lean_types::lean::expr::ExprView::Fvar { fvar_id } => fvar_id.clone(),
            _ => unreachable!("forallTelescope's binders are free variables"),
        };
        let mut covered = vec![false; xs.len()];
        for (i, x) in xs.iter().enumerate() {
            if crate::data::vocab::expr2::contains_fvar(&lhs, &fvar_of(x)) {
                covered[i] = true;
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for i in 0..xs.len() {
                if covered[i] {
                    continue;
                }
                for j in 0..xs.len() {
                    if covered[j] {
                        let ty_y = crate::grind::meta_calls::infer_type(m, xs[j].clone())?;
                        if crate::data::vocab::expr2::contains_fvar(&ty_y, &fvar_of(&xs[i])) {
                            covered[i] = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
        for (i, x) in xs.iter().enumerate() {
            let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(m, x)?;
            // `binderInfo matches .instImplicit` (constructor index 3).
            if (crate::data::vocab::local_context::binder_info(&decl) as u8) == 3 {
                continue;
            }
            if covered[i] {
                continue;
            }
            let x_ty = crate::grind::meta_calls::infer_type(m, x.clone())?;
            let msg = if crate::grind::meta_calls::is_prop(m, x_ty.clone())? {
                crate::m!(
                    "invalid `[grind hom]` theorem, `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is conditional: hypothesis",
                    crate::core::rt::message::indent_expr(&x_ty),
                    "\nis not determined by the left-hand side and would have to be discharged when the rule is applied. Homomorphism rules must be unconditional; use E-matching attributes such as `[grind =]` or `[grind →]` for conditional theorems"
                )
            } else {
                crate::m!(
                    "invalid `[grind hom]` theorem, parameter `",
                    x.clone(),
                    "` of `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is not determined by the left-hand side of the rule"
                )
            };
            let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
            let msg = m.add_message_context(msg)?;
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
        Ok(())
    })
}

/// `validateHomoTheorem`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.validateHomoTheorem", boxed)]
pub fn entry_validate_homo_theorem(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> Res<()> {
    validate_homo_theorem(m, &decl_name)
}

/// `checkEqInjection? declName` (private, `Homo.lean`): for an `=`-injection rule (left-hand side
/// `Eq τ _ _`), the head constant of its source type `τ` (else the not-headed-by-a-constant error).
pub fn check_eq_injection_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
) -> Res<Option<Name>> {
    use crate::core::rt::trace::TraceM;
    use crate::meta::basic::MetaOps;
    use crate::meta::expr_match::safe::app_args;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let dn = decl_name.clone();
    m.forall_telescope(ty, false, move |m, _, concl| {
        let lhs = if let Some(a) = app_args(&concl, VH_EQ.get(), 3) {
            a[1].clone()
        } else if let Some(a) = app_args(&concl, VH_IFF.get(), 2) {
            a[0].clone()
        } else {
            concl.clone()
        };
        let Some(a) = app_args(&lhs, VH_EQ.get(), 3) else {
            return Ok(None);
        };
        let tau = a[0].clone();
        let mut f = &tau;
        while let lean_types::lean::expr::ExprView::App { r#fn, .. } = f.view() {
            f = r#fn;
        }
        match f.view() {
            lean_types::lean::expr::ExprView::Const { decl_name, .. } => Ok(Some(decl_name.clone())),
            _ => {
                let msg = crate::m!(
                    "invalid `[grind hom]` theorem, the source type of the `=`-injection rule `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is not headed by a constant",
                    crate::core::rt::message::indent_expr(&tau),
                    "\nhomomorphism rules translate concrete types; generic injections cannot be tracked by the E-graph"
                );
                let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
                let msg = m.add_message_context(msg)?;
                Err(lean_types::lean::exception::Exception::error(r, msg))
            }
        }
    })
}

/// `checkEqInjection?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.checkEqInjection?",
    boxed
)]
pub fn entry_check_eq_injection_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Name>> {
    Ok(lean_types::Option::from_option(check_eq_injection_q(
        m, &decl_name,
    )?))
}

/// `ext.getState (← getEnv)` for one of `Homo.lean`'s simple scoped extensions, whose states'
/// `Inhabited` instance is the empty tree (`NameSet` and `NameMap`).
fn homo_ext_state(m: &lean_types::monad::CoreM<'_>, ext: &Obj) -> Obj {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    // `Std.DTreeMap.Internal.Impl.leaf`, the empty tree.
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    crate::env::scoped_env_extension::get_state(
        &inst,
        &ext,
        crate::core::rt::core_m::CoreOps::env(m),
        &async_mode,
        false,
    )
}

/// `getHomoTheorems` (`Homo.lean`, tactic-meta track): the `[grind hom]` rules.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_theorems(
    m: &mut lean_types::monad::CoreM<'_>,
) -> Res<lean_types::lean::meta::sym::simp::theorems::Theorems> {
    crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_EXT.get(),
    )
}

/// `getHomoSourceTypes` (`Homo.lean`, tactic-meta track): the head constants of the
/// homomorphism source types.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoSourceTypes", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_source_types(m: &mut lean_types::monad::CoreM<'_>) -> Res<TreeSet<Name>> {
    Ok(TreeSet::from_obj(homo_ext_state(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_SOURCE_TYPES_EXT.get(),
    )))
}

/// `getHomoPredTheorems` (`Homo.lean`, tactic-meta track): the `[grind hom_pred]` theorems by
/// trigger symbol.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoPredTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_pred_theorems(m: &mut lean_types::monad::CoreM<'_>) -> Res<Obj> {
    Ok(homo_ext_state(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_PRED_EXT.get(),
    ))
}

/// `addHomoPredAttr declName attrKind` (`Homo.lean`, tactic-meta track): validates and registers
/// a `[grind hom_pred]` theorem under the head symbol of the application in its conclusion whose
/// trailing arguments are exactly its explicit parameters.
#[lean_obj::lean_export("Lean.Meta.Grind.addHomoPredAttr", boxed, repr(x1 = u8))]
pub fn add_homo_pred_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    use lean_obj::closure::Closure;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    if !crate::grind::meta_calls::is_prop(m, ty.clone())? {
        return crate::meta::synth_instance::throw_error(
            m,
            m!(
                "invalid `[grind hom_pred]` theorem, `",
                crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                "` is not a proposition"
            ),
        );
    }
    m.forall_telescope(ty, false, move |m, xs, ty| {
        let mut xs_explicit = Vec::new();
        for x in xs {
            let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(m, x)?;
            if matches!(decl.binder_info(), lean_types::lean::expr::BinderInfo::Default) {
                xs_explicit.push(x.clone());
            }
        }
        if xs_explicit.is_empty() {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid `[grind hom_pred]` theorem, `",
                    crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                    "` must have at least one explicit parameter; the trigger is inferred from an application whose trailing arguments are the theorem's explicit parameters"
                ),
            );
        }
        // `type.find?`: the predicate as a closure for the runtime's search.
        let explicit = lean_obj::Shared::new(lean_obj::LArray::from_vec(xs_explicit.clone()).into_obj());
        let p = Closure::from_fn(1, move |mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            let found = match e.view() {
                ExprView::App { .. } => {
                    let (f, args) = crate::sym::expr_match::safe::spine(&e);
                    if !matches!(f.view(), ExprView::Const { .. }) {
                        false
                    } else {
                        let xs = lean_obj::LArray::<Expr>::from_obj(explicit.get().clone());
                        let n = xs.iter().count();
                        args.len() >= n
                            && args[args.len() - n..]
                                .iter()
                                .zip(xs.iter())
                                .all(|(a, x)| slean_leanobj::expr_eq::expr_eqv(a, x))
                    }
                }
                _ => false,
            };
            Obj::boxed(found as usize)
        })
        .into_obj();
        let found = slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(&p), &ty);
        let Some(found) = found.get().cloned() else {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid `[grind hom_pred]` theorem, the conclusion of `",
                    crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                    "` does not contain an application whose trailing arguments are the theorem's explicit parameters"
                ),
            );
        };
        let f = crate::sym::expr_match::safe::spine(&found).0;
        let ExprView::Const { decl_name: key, .. } = f.view() else {
            unreachable!("addHomoPredAttr: the found application's head is a constant")
        };
        let thm = lean_types::lean::meta::tactic::grind::homo::HomoPredTheorem::mk(
            decl_name.clone(),
            Nat::from_u64(xs_explicit.len() as u64),
        );
        let entry = Prod::new(key.clone(), thm);
        crate::grind::handles::scoped_env_extension_add(
            m,
            crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_PRED_EXT.get(),
            entry.into_obj(),
            attr_kind,
        )
    })
}

/// `addHomoAttr`'s `validate`: `validateHomoTheorem`, then the source type of an `=`-injection
/// rule recorded in `homoSourceTypesExt`.
fn homo_validate(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    validate_homo_theorem(m, decl_name)?;
    if let Some(f) = check_eq_injection_q(m, decl_name)? {
        crate::grind::handles::scoped_env_extension_add(
            m,
            crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_SOURCE_TYPES_EXT.get(),
            f.into_obj(),
            attr_kind,
        )?;
    }
    Ok(())
}

/// `addHomoAttr declName attrKind fallback` (`Homo.lean`, tactic-meta track): validates and
/// registers a `[grind hom]` rule; a `fallback` rule is tried only when no other applies.
#[lean_obj::lean_export("Lean.Meta.Grind.addHomoAttr", boxed, repr(x1 = u8))]
pub fn add_homo_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    fallback: bool,
) -> Res<()> {
    use lean_types::lean::meta::sym::simp::theorems::TheoremApi as _;
    if fallback {
        homo_validate(m, &decl_name, attr_kind)?;
        let thm = crate::sym::simp::theorems::entry_mk_theorem_from_decl(m, decl_name)?;
        let thm = thm.with_fallback(true);
        crate::grind::handles::scoped_env_extension_add(
            m,
            crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_EXT.get(),
            thm.into_obj(),
            attr_kind,
        )?;
        return Ok(());
    }
    // `(validate := validate)`: applied to each declaration `addSymSimpDecl` registers.
    let validate = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        move |m, mut args| {
            let n = Name::from_obj(args.pop().expect("one argument"));
            homo_validate(m, &n, attr_kind)
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::sym::simp::attr::entry_add_sym_simp_decl(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_EXT
            .get()
            .clone(),
        decl_name,
        lean_types::lean::attributes::AttributeKind::from_repr(attr_kind as u8),
        validate.into_obj(),
    )
    .map(|_| ())
}

/// `getThms` (private): the homomorphism theorems (loaded once).
fn get_thms(g: &mut GoalM<'_>) -> Res<lean_types::lean::meta::sym::simp::theorems::Theorems> {
    init(g)?;
    Ok(get_state(g)?.thms().clone())
}

/// `getThms`' C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.getThms", boxed, red_arg(x0 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_get_thms(
    g: &mut GoalM<'_>,
) -> Res<lean_types::lean::meta::sym::simp::theorems::Theorems> {
    get_thms(g)
}

lean_obj::import! {
    /// `mkRewriter`'s rewriter closure (`_lam_0`) over the goal, a hoisted `false`, the
    /// `evalGround` configuration and the theorems.
    pap fn mk_rewriter_lam_0_pap(goal: Obj, b: Obj, config: Obj, thms: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_mkRewriter___redArg___lam__0___boxed" / 15;
    pap fn sym_discharge_none() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
}

/// Direct Rust 4-step homomorphism rewriter (`evalGround <|> thms.rewrite <|> andMaskSimproc <|>
/// mulLargeCoeffSimproc`), replacing the 6 per-call PAP allocations and dynamic `or_else` chain.
fn rw_homo_step(
    d: &mut SimpM<'_>,
    config: &lean_types::lean::meta::sym::simp::eval_ground::EvalStepConfig,
    thms: &lean_types::lean::meta::sym::simp::theorems::Theorems,
    e: &Expr,
) -> Res<SResult> {
    let r = crate::sym::simp::eval_ground::eval_ground_core(d, config, e.clone())?;
    if !crate::sym::simp::result::result_is_rfl(&r) {
        return Ok(r);
    }
    let r =
        crate::sym::simp::rewrite::theorems_rewrite(d, thms, &sym_discharge_none().into_obj(), e)?;
    if !crate::sym::simp::result::result_is_rfl(&r) {
        return Ok(r);
    }
    let r = and_mask_simproc(d, e.clone())?;
    if !crate::sym::simp::result::result_is_rfl(&r) {
        return Ok(r);
    }
    mul_large_coeff_simproc(d, e.clone())
}

/// Returns `true` iff `thms` (both primary and fallback discrimination trees) has zero matching
/// theorems for `e`.
#[inline]
fn thms_has_no_match(
    thms: &lean_types::lean::meta::sym::simp::theorems::Theorems,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    e: &Expr,
) -> bool {
    use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
    use lean_types::lean::meta::sym::simp::theorems::TheoremsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    if !thms.thms().root().is_empty()
        && !crate::sym::simp::theorems::theorems_get_match_with_extra(thms, mctx, e).is_empty()
    {
        return false;
    }
    if !thms.fallback().root().is_empty()
        && !crate::sym::simp::theorems::theorems_get_fallback_match_with_extra(thms, mctx, e)
            .is_empty()
    {
        return false;
    }
    true
}

/// `mkRewriter`'s `_lam_0`: `evalGround { bitVecOfNat := false } <|> thms.rewrite <|>
/// andMaskSimproc <|> mulLargeCoeffSimproc` (`<|>` right-associative); an `rfl` result becomes
/// `.rfl` marked done when `e` is already in the E-graph.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.mkRewriter._redArg._lam_0",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn mk_rewriter_lam_0(
    d: &mut SimpM<'_>,
    goal: &Obj,
    _b: u8,
    config: &Obj,
    thms: &Obj,
    e: Obj,
) -> Res<Obj> {
    let e = Expr::from_obj(e);
    use lean_types::lean::meta::sym::simp::eval_ground::EvalStepConfig;
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as _};
    use lean_types::lean::meta::sym::simp::theorems::Theorems;
    use lean_types::lean::meta::tactic::grind::types::{GoalApi as _, GoalStateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    let r = rw_homo_step(
        d,
        EvalStepConfig::cast_ref(config),
        Theorems::cast_ref(thms),
        &e,
    )?;
    if !crate::sym::simp::result::result_is_rfl(&r) {
        return Ok(r.into_obj());
    }
    let goal = lean_types::lean::meta::tactic::grind::types::Goal::cast_ref(goal);
    let contains = crate::grind::egraph_store::goal_contains_expr(goal, &e).unwrap_or_else(|| {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<ExprPtr, Obj>::cast_ref(
            goal.to_goal_state().enode_map(),
        )
        .contains(&ExprPtr::mk(e))
    });
    Ok(SResult::rfl(contains, false).into_obj())
}

/// `mkRewriter` (private): the rewriter over the current goal and the homomorphism theorems.
fn mk_rewriter(g: &mut GoalM<'_>) -> Res<Obj> {
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi as _};
    let goal = crate::grind::handles::get_goal(g);
    let thms = get_thms(g)?;
    let config =
        // v4.37 added `maxShiftLeft := 65536` (spec 036 FR4).

            EvalStepConfig::mk(Nat::from_u64(255), false)

    ;
    Ok(mk_rewriter_lam_0_pap(
        goal.into_obj(),
        Obj::boxed(0),
        config.into_obj(),
        thms.into_obj(),
    )
    .into_obj())
}

/// `applyHomo? e` (private): the `[grind hom]` rules applied to `e` to a fixpoint with
/// `Sym.simp` over the rewriter (the extension's persistent cache carried across runs);
/// `(e', h)` when a rule applied.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.applyHomo?", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn apply_homo_q(g: &mut GoalM<'_>, e: Expr) -> Res<lean_types::Option<Prod<Expr, Expr>>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::meta::sym::simp::simp_m::{
        Config, ConfigApi as _, Methods, MethodsApi as _, ResultView, State as SState,
        StateApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    // Fast path for already-internalized terms: when `e` is in `enode_map` and neither
    // `evalGround` (which covers `andMaskSimproc`/`mulLargeCoeffSimproc` heads too) nor any
    // `[grind hom]` theorem matches `e`, `pre(e)` is guaranteed to return `.rfl (done := true)`
    // immediately without recursing into subterms. Skip allocating `Methods`, `Closure`, and
    // `Simp.State` altogether.
    let goal = crate::grind::handles::get_goal(g);
    let in_egraph = crate::grind::egraph_store::goal_contains_expr(&goal, &e).unwrap_or(false);
    if in_egraph && !crate::sym::simp::eval_ground::is_eval_ground_candidate(&e) {
        let thms = get_thms(g)?;
        let mctx = crate::grind::handles::meta(g).mctx();
        if thms_has_no_match(&thms, &mctx, &e) {
            return Ok(lean_types::Option::none());
        }
    }
    drop(goal);
    let rw = mk_rewriter(g)?;
    let methods = Methods::mk(rw.clone(), rw);
    let persistent_cache = get_state(g)?.cache().clone();
    let empty = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<ExprPtr, Obj>::empty()
            .into_obj()
    };
    modify_with(g, |s| s.with_cache(empty()));
    let st0 = SState::mk(Nat::from_u64(0), persistent_cache, empty(), empty());
    let config = Config::mk(Nat::from_u64(100000), Nat::from_u64(2));
    let (r, st) = crate::sym::simp::simp_m::simp_m_run(
        crate::grind::handles::sym(g),
        &methods,
        config,
        st0,
        |d| crate::sym::simp::simp_m::simp(d, e),
    )?;
    let cache = st.persistent_cache().clone();
    modify_with(g, |s| s.with_cache(cache));
    match r.view() {
        ResultView::Step {
            e_prime: e2, proof, ..
        } => Ok(lean_types::Option::some(Prod::new(
            e2.clone(),
            proof.clone(),
        ))),
        _ => Ok(lean_types::Option::none()),
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "homomorphism/derived.rs"]
pub mod derived;
