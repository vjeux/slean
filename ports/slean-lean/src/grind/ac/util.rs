//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/AC/Util.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the AC solver's state, its per-operator structures (`ACM`
//! reads the operator id), variables, and the detection of associative operators (with their
//! commutativity, idempotency and neutral element instances).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::handles::{Res, config, grind_ctx, meta, sym, throw_error, trace};
use crate::grind::meta_calls::get_level;
use crate::grind::meta_calls::{infer_type, is_def_eq, whnf};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::ac::types::{State, Struct};
use lean_types::lean::meta::tactic::grind::ac::util::Context;
use lean_types::monad::{ACM, GoalM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    AC_BIT_VEC = "BitVec",
    EQ = "Eq",
    AND = "And",
    OR = "Or",
    IFF = "Iff",
    GET_ELEM = "getElem",
    OF_NAT = "OfNat.ofNat",
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
    LT = "LT.lt",
    LE = "LE.le",
    HADD = "HAdd.hAdd",
    HMUL = "HMul.hMul",
    HSUB = "HSub.hSub",
    HDIV = "HDiv.hDiv",
    HPOW = "HPow.hPow",
    ASSOCIATIVE = "Std.Associative",
    COMMUTATIVE = "Std.Commutative",
    IDEMPOTENT_OP = "Std.IdempotentOp",
    LAWFUL_IDENTITY = "Std.LawfulIdentity",
    CLS_OP = "grind.debug.ac.op",
}

fn ext_id() -> usize {
    crate::lean_globals::lean::meta::tactic::grind::ac::types::AC_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `get'`: the AC solver's state in the goal (`acExt.getState`).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.get'", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        ),
    }
}

/// `modify' f` (`acExt.modifyState f`).
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `modify' f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.modify'", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn modify_prime(g: &mut GoalM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_with(g, |s| State::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `checkMaxSteps`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.checkMaxSteps", boxed, red_arg(x0 borrowed, x2 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn check_max_steps(g: &mut GoalM<'_>) -> Res<bool> {
    let s = get_prime(g)?;
    Ok(*s.steps() >= *config(g).ac_steps())
}

/// `incSteps`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.incSteps", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn inc_steps(g: &mut GoalM<'_>) -> Res<()> {
    modify_with(g, |s| {
        let n = s.steps().add(&Nat::small(1));
        s.with_steps(n)
    });
    Ok(())
}

/// `ACM.run opId x`.
pub fn run<R>(g: &mut GoalM<'_>, op_id: Nat, x: impl FnOnce(&mut ACM<'_>) -> Res<R>) -> Res<R> {
    let ctx = Context::mk(op_id);
    let mut m = ACM::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `getOpId`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.getOpId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_op_id(m: &mut ACM<'_>) -> Res<Nat> {
    Ok(m.ctx().op_id().clone())
}

/// `ACM.getStruct`: the current operator's structure.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.ACM.getStruct", boxed)]
pub fn get_struct(m: &mut ACM<'_>) -> Res<Struct> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().op_id().to_small().unwrap_or(usize::MAX);
    match s.structs().get(i) {
        Some(st) => Ok(st.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid structure id"),
        ),
    }
}

/// `modifyStruct f` (`structs.modify opId f`: unchanged when out of range).
pub fn modify_struct_with(m: &mut ACM<'_>, f: impl FnOnce(Struct) -> Struct) {
    let i = m.ctx().op_id().to_small().unwrap_or(usize::MAX);
    modify_with(m.inner_mut(), move |s| {
        let mut structs: Vec<Struct> = s.structs().iter().cloned().collect();
        let s = s.with_structs(LArray::new());
        if i < structs.len() {
            let cur = std::mem::replace(&mut structs[i], struct_template());
            structs[i] = f(cur);
        }
        s.with_structs(LArray::from_vec(structs))
    });
}

/// `modifyStruct f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.modifyStruct", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn modify_struct(m: &mut ACM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_struct_with(m, |s| Struct::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `getOp`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.getOp", boxed)]
pub fn get_op(m: &mut ACM<'_>) -> Res<Expr> {
    Ok(get_struct(m)?.op().clone())
}

fn not_assoc(n: &Name) -> bool {
    [
        EQ.get(),
        AND.get(),
        OR.get(),
        IFF.get(),
        GET_ELEM.get(),
        OF_NAT.get(),
        ITE.get(),
        DITE.get(),
        COND.get(),
        LT.get(),
        LE.get(),
    ]
    .contains(&n)
}

fn app_num_args(e: &Expr) -> usize {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    n
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// `isArithOpInOtherModules op f` (private): `+`, `*`, `-`, `/`, `^` over a (semi)ring the ring
/// module handles.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Util.0.Lean.Meta.Grind.AC.isArithOpInOtherModules",
    boxed
)]
pub fn is_arith_op_in_other_modules(g: &mut GoalM<'_>, op: &Expr, f: &Expr) -> Res<bool> {
    if !config(g).ring() {
        return Ok(false);
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    if [HADD.get(), HMUL.get(), HSUB.get(), HDIV.get(), HPOW.get()].contains(&decl_name)
        && app_num_args(op) == 4
    {
        // `op.appFn!.appFn!.appArg!`: the third argument.
        let alpha = match op.view() {
            ExprView::App { r#fn: f1, .. } => match f1.view() {
                ExprView::App { r#fn: f2, .. } => match f2.view() {
                    ExprView::App { arg, .. } => arg.clone(),
                    _ => return Ok(false),
                },
                _ => return Ok(false),
            },
            _ => return Ok(false),
        };
        if crate::grind::arith::comm_ring::ring_id::get_comm_ring_id(g, alpha.clone())?
            .get()
            .is_some()
        {
            return Ok(true);
        }
        if crate::grind::arith::comm_ring::ring_id::get_comm_semiring_id(g, alpha)?
            .get()
            .is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn op_ids_of(s: &State) -> PersistentHashMap<ExprPtr, List<Nat>> {
    PersistentHashMap::<ExprPtr, List<Nat>>::cast_ref(s.expr_to_op_ids()).clone()
}

/// `getTermOpIds e`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.getTermOpIds", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_op_ids(g: &mut GoalM<'_>, e: &Expr) -> Res<List<Nat>> {
    let s = get_prime(g)?;
    Ok(op_ids_of(&s)
        .find(&ExprPtr::mk(e.clone()))
        .cloned()
        .unwrap_or_else(List::nil))
}

/// `insertOpId.go ids`: `opId` inserted into the sorted list (no duplicates).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Util.0.Lean.Meta.Grind.AC.insertOpId.go"
)]
pub fn insert_op_id_go(op_id: Nat, ids: List<Nat>) -> List<Nat> {
    let v: Vec<Nat> = ids.iter().cloned().collect();
    let mut out = Vec::with_capacity(v.len() + 1);
    let mut inserted = false;
    for id in v {
        if !inserted && op_id < id {
            out.push(op_id.clone());
            inserted = true;
        } else if !inserted && op_id == id {
            out.push(op_id.clone());
            inserted = true;
            continue;
        }
        out.push(id);
    }
    if !inserted {
        out.push(op_id);
    }
    List::from_vec(out)
}

/// `insertOpId m e opId` (private).
fn insert_op_id(
    map: PersistentHashMap<ExprPtr, List<Nat>>,
    e: Expr,
    op_id: Nat,
) -> PersistentHashMap<ExprPtr, List<Nat>> {
    let key = ExprPtr::mk(e);
    let ids = match map.find(&key) {
        Some(ids) => insert_op_id_go(op_id, ids.clone()),
        None => List::from_vec(vec![op_id]),
    };
    map.insert(key, ids)
}

/// `insertOpId`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Util.0.Lean.Meta.Grind.AC.insertOpId")]
pub fn entry_insert_op_id(map: Obj, e: Expr, op_id: Nat) -> Obj {
    insert_op_id(PersistentHashMap::from_obj(map), e, op_id).into_obj()
}

/// `addTermOpId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.addTermOpId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn add_term_op_id(m: &mut ACM<'_>, e: Expr) -> Res<()> {
    let op_id = get_op_id(m)?;
    modify_with(m.inner_mut(), move |s| {
        let map = insert_op_id(op_ids_of(&s), e, op_id);
        s.with_expr_to_op_ids(map.into_obj())
    });
    Ok(())
}

/// `mkVar e`: `e`'s variable in the current structure, created on first use.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.mkVar", boxed)]
pub fn mk_var(m: &mut ACM<'_>, e: Expr) -> Res<Nat> {
    let s = get_struct(m)?;
    let var_map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map());
    if let Some(v) = var_map.find(&ExprPtr::mk(e.clone())) {
        return Ok(v.clone());
    }
    let var = Nat::small(PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(
        s.vars(),
    )));
    let (e2, var2) = (e.clone(), var.clone());
    modify_struct_with(m, move |s| {
        let vars = PersistentArray::<Expr>::cast_ref(s.vars())
            .clone()
            .push(e2.clone());
        let vm = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map())
            .clone()
            .insert(ExprPtr::mk(e2), var2);
        s.with_vars(vars.into_obj()).with_var_map(vm.into_obj())
    });
    add_term_op_id(m, e.clone())?;
    crate::grind::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::ac::types::AC_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(var)
}

/// `getOpId? op`: `op`'s structure id, detecting (and caching) associative operators.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.getOpId?", boxed)]
pub fn get_op_id_q(g: &mut GoalM<'_>, op: Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let cache = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(s.op_id_of());
    if let Some(id) = cache.find(&ExprPtr::mk(op.clone())) {
        return Ok(id.clone());
    }
    let id = get_op_id_q_go(g, op.clone())?;
    let id2 = id.clone();
    modify_with(g, move |s| {
        let map = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(s.op_id_of())
            .clone()
            .insert(ExprPtr::mk(op), id2);
        s.with_op_id_of(map.into_obj())
    });
    Ok(id)
}

/// `getOpId?.go`: a binary operator `α → α → α` with an `Std.Associative` instance (and not an
/// arithmetic operator another module handles) gets a new structure.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Util.0.Lean.Meta.Grind.AC.getOpId?.go",
    boxed
)]
pub fn get_op_id_q_go(g: &mut GoalM<'_>, op: Expr) -> Res<LOption<Nat>> {
    let f = app_fn(&op).clone();
    if let ExprView::Const { decl_name, .. } = f.view()
        && not_assoc(decl_name)
    {
        return Ok(LOption::none());
    }
    let t = infer_type(meta(g), op.clone())?;
    let t = whnf(meta(g), t)?;
    let ExprView::ForallE {
        binder_type: alpha,
        body: b,
        ..
    } = t.view()
    else {
        return Ok(LOption::none());
    };
    let (alpha, b) = (alpha.clone(), b.clone());
    if b.loose_bvar_range() > 0 {
        return Ok(LOption::none());
    }
    let b = whnf(meta(g), b)?;
    let ExprView::ForallE {
        binder_type: alpha2,
        body: alpha3,
        ..
    } = b.view()
    else {
        return Ok(LOption::none());
    };
    let (alpha2, alpha3) = (alpha2.clone(), alpha3.clone());
    if alpha3.loose_bvar_range() > 0 {
        return Ok(LOption::none());
    }
    if !is_def_eq(meta(g), alpha.clone(), alpha2)? {
        return Ok(LOption::none());
    }
    if !is_def_eq(meta(g), alpha.clone(), alpha3)? {
        return Ok(LOption::none());
    }
    if is_arith_op_in_other_modules(g, &op, &f)? {
        return Ok(LOption::none());
    }
    let u = get_level(meta(g), alpha.clone())?;
    let us = List::from_vec(vec![u.clone()]);
    let assoc_type = Expr::app(
        Expr::app(
            Expr::r#const(ASSOCIATIVE.get().clone(), us.clone()),
            alpha.clone(),
        ),
        op.clone(),
    );
    let Some(assoc_inst) = crate::sym::synth_instance::synth_instance_q(sym(g), assoc_type)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let comm_type = Expr::app(
        Expr::app(
            Expr::r#const(COMMUTATIVE.get().clone(), us.clone()),
            alpha.clone(),
        ),
        op.clone(),
    );
    let comm_inst = crate::sym::synth_instance::synth_instance_q(sym(g), comm_type)?;
    let idem_type = Expr::app(
        Expr::app(
            Expr::r#const(IDEMPOTENT_OP.get().clone(), us.clone()),
            alpha.clone(),
        ),
        op.clone(),
    );
    let idem_inst = crate::sym::synth_instance::synth_instance_q(sym(g), idem_type)?;
    let neutral = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        meta(g),
        LOption::some(alpha.clone()),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let identity_type = [alpha.clone(), op.clone(), neutral.clone()]
        .into_iter()
        .fold(Expr::r#const(LAWFUL_IDENTITY.get().clone(), us), Expr::app);
    let (neutral_inst, neutral_q) =
        match crate::sym::synth_instance::synth_instance_q(sym(g), identity_type)?
            .get()
            .cloned()
        {
            Some(identity_inst) => {
                let neutral = meta(g).instantiate_mvars(neutral);
                // `Std.LawfulIdentity` instances may spell the identity element in a form that is
                // not in `grind` normal form: the `BitVec` instances use `0#n`, which `grind`
                // represents with `OfNat.ofNat`, and interpreted nodes must be canonical. The
                // bit-vector case is hardcoded (a definitionally equal term is needed).
                let neutral = match crate::meta::lit_values::get_bit_vec_value_q(meta(g), &neutral)?
                {
                    Some((w, v)) => {
                        let ty = Expr::app(
                            Expr::r#const(AC_BIT_VEC.get().clone(), lean_types::List::nil()),
                            crate::data::vocab::expr::mk_nat_lit(w),
                        );
                        crate::meta::app_builder::mk_numeral(meta(g), ty, v)?
                    }
                    None => neutral,
                };
                let neutral = crate::grind::simp::preprocess_light(g, neutral)?;
                let generation = crate::grind::goal_types::get_generation(g, &op)?;
                crate::grind::internalize::internalize_impl(
                    g,
                    neutral.clone(),
                    generation,
                    LOption::none(),
                )?;
                (LOption::some(identity_inst), LOption::some(neutral))
            }
            None => (LOption::none(), LOption::none()),
        };
    let id = Nat::small(get_prime(g)?.structs().len());
    let st = struct_template()
        .with_id(id.clone())
        .with_type(alpha)
        .with_u(u)
        .with_op(op.clone())
        .with_neutral_q(neutral_q.clone())
        .with_assoc_inst(assoc_inst)
        .with_comm_inst_q(comm_inst.clone())
        .with_idempotent_inst_q(idem_inst.clone())
        .with_neutral_inst_q(neutral_inst);
    modify_with(g, move |s| {
        let mut structs: Vec<Struct> = s.structs().iter().cloned().collect();
        let s = s.with_structs(LArray::new());
        structs.push(st);
        s.with_structs(LArray::from_vec(structs))
    });
    let (op2, n2) = (op.clone(), neutral_q.clone());
    trace(g, CLS_OP.get(), |_| {
        // `ToMessageData (Option Expr)`: the term, or `<not-available>`.
        let neutral_msg = match n2.get() {
            Some(n) => m!(n.clone()),
            None => m!("<not-available>"),
        };
        Ok(m!(
            op2.clone(),
            ", comm: ",
            if comm_inst.get().is_some() {
                "true"
            } else {
                "false"
            },
            ", idempotent: ",
            if idem_inst.get().is_some() {
                "true"
            } else {
                "false"
            },
            ", neutral?: ",
            neutral_msg
        ))
    })?;
    if let Some(n) = neutral_q.get().cloned() {
        run(g, id.clone(), |m| mk_var(m, n).map(|_| ()))?;
    }
    Ok(LOption::some(id))
}

/// `isOp? e`: the arguments of `op a b` for the current operator.
pub fn is_op_q(m: &mut ACM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    let ExprView::App { r#fn: f1, arg: b } = e.view() else {
        return Ok(None);
    };
    let ExprView::App { r#fn: f2, arg: a } = f1.view() else {
        return Ok(None);
    };
    let op = get_op(m)?;
    if !f2.ptr_eq(&op) {
        return Ok(None);
    }
    Ok(Some((a.clone(), b.clone())))
}

/// `isOp?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.isOp?", boxed)]
pub fn entry_is_op_q(m: &mut ACM<'_>, e: &Expr) -> Res<LOption<lean_types::Prod<Expr, Expr>>> {
    Ok(LOption::from_option(
        is_op_q(m, e)?.map(|(a, b)| lean_types::Prod::new(a, b)),
    ))
}

/// `isCommutative`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.isCommutative", boxed)]
pub fn is_commutative(m: &mut ACM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.comm_inst_q().get().is_some())
}

/// `hasNeutral`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.hasNeutral", boxed)]
pub fn has_neutral(m: &mut ACM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.neutral_inst_q().get().is_some())
}

/// `isIdempotent`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.isIdempotent", boxed)]
pub fn is_idempotent(m: &mut ACM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.idempotent_inst_q().get().is_some())
}

#[allow(dead_code)]
fn _ctx(g: &mut GoalM<'_>) -> bool {
    grind_ctx(g).config().ring()
}

/// `ACM.run`'s C entry signature (`x` a Lean `ACM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.ACM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_run(g: &mut GoalM<'_>, op_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    run(g, op_id, |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

type NameHashSet = lean_types::lean_std::data::hash_set::basic::HashSet<Name>;

static NOT_ASSOC_SET: lean_obj::LeanLazy<NameHashSet> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::HashSetExt;
    let n = |parts: &[&str]| {
        parts.iter().fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        })
    };
    [
        n(&["Eq"]),
        n(&["And"]),
        n(&["Or"]),
        n(&["Iff"]),
        n(&["GetElem", "getElem"]),
        n(&["OfNat", "ofNat"]),
        n(&["ite"]),
        n(&["dite"]),
        n(&["cond"]),
        n(&["LT", "lt"]),
        n(&["LE", "le"]),
    ]
    .into_iter()
    .fold(<NameHashSet as HashSetExt<Name>>::empty(), |s, x| {
        s.insert(x)
    })
});

/// `notAssoc` (private): `Std.HashSet.ofList [``Eq, ``And, ``Or, ``Iff, ``getElem, ``OfNat.ofNat,
/// ``ite, ``dite, ``cond, ``LT.lt, ``LE.le]`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Util.0.Lean.Meta.Grind.AC.notAssoc",
    module = "Lean.Meta.Tactic.Grind.AC.Util"
)]
pub fn not_assoc_set() -> NameHashSet {
    NOT_ASSOC_SET.get().clone()
}

static STRUCT_TEMPLATE: lean_obj::LeanLazy<
    lean_types::lean::meta::tactic::grind::ac::types::Struct,
> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::meta::tactic::grind::ac::types::{EqCnstr, Struct, StructApi};
    use slean_rt::containers::{PersistentArrayExt as _, PersistentHashMapExt as _};
    let expr_default = || {
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    };
    let parray =
        || lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty().into_obj();
    let phashmap = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Nat,
        >::empty()
        .into_obj()
    };
    // `deriving Inhabited` on a structure: `{}` with each field's default, `default` for the
    // rest (`AC/Types.lean`).
    Struct::mk(
            Nat::small(0),
            expr_default(),
            crate::lean_globals::lean::level::INST_INHABITED_LEVEL.get().default().clone(),
            expr_default(),
            LOption::none(),
            expr_default(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            Nat::small(0),
            parray(),
            phashmap(),
            phashmap(),
            parray(),
            <lean_types::lean_std::data::tree_set::basic::TreeSet<EqCnstr> as slean_rt::containers::TreeSetExt<EqCnstr>>::empty(),
            lean_types::List::nil(),
            parray(),
            false,
        )
});

/// A `Struct` with its defaulted fields at their defaults, for `{ id, type, … }` (the caller sets
/// the fields without defaults), built once.
pub fn struct_template() -> lean_types::lean::meta::tactic::grind::ac::types::Struct {
    STRUCT_TEMPLATE.get().clone()
}
