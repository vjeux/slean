//! `Lean.Elab.Tactic.Do.LetElim` (`Lean/Elab/Tactic/Do/LetElim.lean`): `mvcgen`'s elimination of
//! `let`s whose value is used at most once (or is trivial to duplicate), with use counts recorded
//! in `mdata` on the binders' types.
//!
//! Stays compiled: the derived `BEq`, `Ord` and `Inhabited` instances of `Uses`, and `BVarUses`
//! (no definition of the module uses it).

use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_tag, get_type, throw_error};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap, KVMapApi};
pub use lean_types::lean::elab::tactic::r#do::let_elim::Uses;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{
    LocalContext, LocalContextApi, LocalDecl, LocalDeclApi, LocalDeclView,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use std::collections::HashMap;

tactic_do_name! { USES = "uses" }

/// `Uses.add a b`.
pub fn uses_add(a: Uses, b: Uses) -> Uses {
    match (a, b) {
        (Uses::Zero, b) => b,
        (a, Uses::Zero) => a,
        _ => Uses::Many,
    }
}

/// `Uses.toNat u`.
pub fn uses_to_nat(u: Uses) -> usize {
    match u {
        Uses::Zero => 0,
        Uses::One => 1,
        Uses::Many => 2,
    }
}

/// `Uses.fromNat n`.
pub fn uses_from_nat(n: &Nat) -> Uses {
    match n.to_small() {
        Some(0) => Uses::Zero,
        Some(1) => Uses::One,
        _ => Uses::Many,
    }
}

/// `FVarUses`: the uses of each free variable (engine state).
pub type FVarUses = HashMap<FVarId, Uses>;

/// `FVarUses.add a b`.
pub fn fvar_uses_add(a: &FVarUses, b: FVarUses) -> FVarUses {
    let mut acc = b;
    for (k, v) in a {
        let e = acc.entry(k.clone()).or_insert(Uses::Zero);
        *e = uses_add(*v, *e);
    }
    acc
}

/// `MData.empty.setNat `uses n`.
fn uses_mdata(n: usize) -> KVMap {
    KVMap::mk(List::cons(
        Prod::new(USES.get().clone(), DataValue::of_nat(Nat::small(n))),
        List::nil(),
    ))
}

/// `d.getNat `uses 2`.
fn get_uses(d: &KVMap) -> Uses {
    for e in d.entries().iter() {
        let (k, v) = e.view();
        if crate::tactic_do::util::name_eq(k, USES.get()) {
            return match v.view() {
                DataValueView::OfNat { v } => uses_from_nat(v),
                _ => Uses::Many,
            };
        }
    }
    Uses::Many
}

/// `addMData d e`: `e` with `d`'s entries added to its own `mdata` (`d`'s values win).
pub fn add_mdata(d: &KVMap, e: &Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { data_0, expr } => {
            // `d.mergeBy (fun _ new _ => new) d'`
            let merged = crate::data::data::kv_map::merge_by(
                lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(
                    3,
                    |args: Vec<lean_obj::Obj>| args.into_iter().nth(1).unwrap(),
                )),
                d.clone(),
                data_0,
            );
            Expr::mdata(merged, expr.clone())
        }
        _ => Expr::mdata(d.clone(), e.clone()),
    }
}

/// `okToDup e`.
fn ok_to_dup(e: &Expr) -> bool {
    match e.view() {
        ExprView::Bvar { .. } => true,
        ExprView::Fvar { .. } => false, // viable, but would invalidate use information
        ExprView::Lit { .. }
        | ExprView::Const { .. }
        | ExprView::Sort { .. }
        | ExprView::Mvar { .. } => true,
        ExprView::Mdata { expr, .. } => ok_to_dup(expr),
        ExprView::Proj { r#struct, .. } => ok_to_dup(r#struct),
        ExprView::App { .. } => {
            crate::simp::main::exports::is_of_nat_nat_lit(e)
                || crate::simp::main::exports::is_of_scientific_lit(e)
                || crate::simp::main::exports::is_char_lit(e)
        }
        _ => false,
    }
}

/// `countUsesDecl fvarId ty val? bodyUses subst`: the declaration's type annotated with its use
/// count, and the uses of the declaration together with its body.
pub fn count_uses_decl(
    m: &mut MetaM<'_>,
    fvar_id: &FVarId,
    ty: &Expr,
    val_q: Option<&Expr>,
    body_uses: FVarUses,
    subst: &[FVarId],
) -> MetaResult<(Expr, Option<Expr>, FVarUses)> {
    let (ty, ty_uses) = count_uses(m, ty, subst)?;
    let (val_q, val_uses) = match val_q {
        None => (None, FVarUses::new()),
        Some(val) => {
            let (v, u) = count_uses(m, val, subst)?;
            (Some(v), u)
        }
    };
    let uses = body_uses.get(fvar_id).copied().unwrap_or(Uses::Zero);
    let mut fvs = if uses == Uses::Zero {
        body_uses
    } else {
        fvar_uses_add(&val_uses, fvar_uses_add(&ty_uses, body_uses))
    };
    fvs.remove(fvar_id);
    let ty = add_mdata(&uses_mdata(uses_to_nat(uses)), &ty);
    Ok((ty, val_q, fvs))
}

/// `countUses e subst`: `e` with the use counts of its `let`s, and the uses of its free
/// variables (`subst` maps its loose bound variables).
pub fn count_uses(m: &mut MetaM<'_>, e: &Expr, subst: &[FVarId]) -> MetaResult<(Expr, FVarUses)> {
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let n = de_bruijn_index.to_small().unwrap_or(usize::MAX);
            if n < subst.len() {
                let mut u = FVarUses::new();
                u.insert(subst[subst.len() - 1 - n].clone(), Uses::One);
                Ok((e.clone(), u))
            } else {
                throw_error(m, m!("BVar index out of bounds: ", n, " >= ", subst.len()))
            }
        }
        ExprView::Fvar { fvar_id } => {
            let mut u = FVarUses::new();
            u.insert(fvar_id.clone(), Uses::One);
            Ok((e.clone(), u))
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let fv = m.mk_fresh_fvar_id();
            let mut subst2 = subst.to_vec();
            subst2.push(fv.clone());
            let (body, fvs) = count_uses(m, body, &subst2)?;
            let (ty, val, fvs) = count_uses_decl(m, &fv, r#type, Some(value), fvs, subst)?;
            let Some(val) = val else {
                return throw_error(m, m!("failed"));
            };
            Ok((Expr::let_e(decl_name.clone(), ty, val, body, nondep), fvs))
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let fv = m.mk_fresh_fvar_id();
            let (ty, fvs1) = count_uses(m, binder_type, subst)?;
            let mut subst2 = subst.to_vec();
            subst2.push(fv.clone());
            let (body, fvs2) = count_uses(m, body, &subst2)?;
            let mut fvs = fvar_uses_add(&fvs1, fvs2);
            fvs.remove(&fv);
            // NB: We do not track uses of lam-bound x
            Ok((Expr::lam(binder_name.clone(), ty, body, binder_info), fvs))
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let fv = m.mk_fresh_fvar_id();
            let (ty, fvs1) = count_uses(m, binder_type, subst)?;
            let mut subst2 = subst.to_vec();
            subst2.push(fv.clone());
            let (body, fvs2) = count_uses(m, body, &subst2)?;
            let mut fvs = fvar_uses_add(&fvs1, fvs2);
            fvs.remove(&fv);
            Ok((
                Expr::forall_e(binder_name.clone(), ty, body, binder_info),
                fvs,
            ))
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (s, u) = count_uses(m, r#struct, subst)?;
            Ok((Expr::proj(type_name.clone(), idx.clone(), s), u))
        }
        ExprView::Mdata { data_0, expr } => {
            let (x, u) = count_uses(m, expr, subst)?;
            Ok((Expr::mdata(data_0.clone(), x), u))
        }
        ExprView::App { r#fn, arg } => {
            let (f, u1) = count_uses(m, r#fn, subst)?;
            let (a, u2) = count_uses(m, arg, subst)?;
            Ok((Expr::app(f, a), fvar_uses_add(&u1, u2)))
        }
        _ => Ok((e.clone(), FVarUses::new())),
    }
}

/// `countUsesLCtx ctx targetUses`: the local context with every declaration's use count.
pub fn count_uses_lctx(
    m: &mut MetaM<'_>,
    ctx: &LocalContext,
    target_uses: FVarUses,
) -> MetaResult<LocalContext> {
    let all: Vec<LocalDecl> = calls::lctx_decls(ctx);
    let mut decls: Vec<LocalDecl> = Vec::with_capacity(all.len());
    let mut uses = target_uses;
    for decl in all.iter().rev() {
        let value = local_decl_value_q(decl);
        let (ty, val_q, fvs) =
            count_uses_decl(m, decl.fvar_id(), decl.type_(), value.as_ref(), uses, &[])?;
        let decl = match val_q {
            None => crate::data::vocab::local_context::set_type(decl.clone(), ty),
            Some(val) => local_decl_set_value(
                crate::data::vocab::local_context::set_type(decl.clone(), ty),
                val,
            ),
        };
        decls.push(decl);
        uses = fvs;
    }
    // NB: decls are in reverse order; root comes first
    let old = crate::data::data::persistent_array::to_array(ctx.decls());
    let mut out: Vec<LOption<LocalDecl>> = Vec::with_capacity(old.len());
    for d in old.iter() {
        if d.get().is_none() {
            out.push(d.clone());
        } else {
            out.push(LOption::some(
                decls.pop().expect("countUsesLCtx: a declaration"),
            ));
        }
    }
    let arr = lean_obj::retype(crate::data::data::persistent_array::array_to_p_array(
        &lean_obj::retype(LArray::from_vec(out)),
    ));
    Ok(ctx.clone().with_decls(arr))
}

/// `decl.value?` (`allowNondep := false`).
fn local_decl_value_q(decl: &LocalDecl) -> Option<Expr> {
    match decl.view() {
        LocalDeclView::Ldecl { value, nondep, .. } if !nondep => Some(value.clone()),
        _ => None,
    }
}

/// `decl.setValue v`.
fn local_decl_set_value(decl: LocalDecl, v: Expr) -> LocalDecl {
    match decl.view() {
        LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            r#type,
            nondep,
            kind,
            ..
        } => LocalDecl::ldecl(
            index.clone(),
            fvar_id.clone(),
            user_name.clone(),
            r#type.clone(),
            v,
            nondep,
            kind,
        ),
        _ => decl,
    }
}

/// `doNotDup u rhs elimTrivial`.
pub fn do_not_dup(u: Uses, rhs: &Expr, elim_trivial: bool) -> bool {
    u == Uses::Many && !(elim_trivial && ok_to_dup(rhs))
}

/// `elimLetsCore e elimTrivial`: `e` with the `let`s whose use count allows it substituted.
pub fn elim_lets_core(m: &mut MetaM<'_>, e: &Expr, elim_trivial: bool) -> MetaResult<Expr> {
    use crate::meta::transform::Step;
    let mut pre = |_: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
        match e.view() {
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let ExprView::Mdata { data_0, .. } = r#type.view() else {
                    return Ok(Step::Continue(None));
                };
                let uses = get_uses(data_0); // 2 goes to .many
                if do_not_dup(uses, value, elim_trivial) {
                    return Ok(Step::Continue(None));
                }
                Ok(Step::Visit(crate::tactic_do::util::instantiate1(
                    body, value,
                )))
            }
            _ => Ok(Step::Continue(None)),
        }
    };
    let mut post = crate::meta::transform::meta_done;
    crate::meta::transform::transform(m, e, &mut pre, &mut post, false, false)
}

/// `elimLets mvar elimTrivial`: the goal with its eliminable `let`s substituted.
pub fn elim_lets(m: &mut MetaM<'_>, mvar: &MVarId, elim_trivial: bool) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar, |m| {
        let ctx = m.lctx().clone();
        let ty0 = get_type(m, mvar)?;
        let (ty, fvar_uses) = count_uses(m, &ty0, &[])?;
        let ctx = count_uses_lctx(m, &ctx, fvar_uses)?;
        let mut fvs: Vec<Expr> = Vec::new();
        let mut vals: Vec<Expr> = Vec::new();
        for decl in calls::lctx_decls(&ctx) {
            let Some(val) = local_decl_value_q(&decl) else {
                continue;
            };
            let ExprView::Mdata { data_0, .. } = decl.type_().view() else {
                continue;
            };
            let uses = get_uses(data_0); // 2 goes to .many
            if do_not_dup(uses, &val, elim_trivial) {
                continue;
            }
            fvs.push(Expr::fvar(decl.fvar_id().clone()));
            vals.push(val);
        }
        let ty = crate::data::vocab::expr2::replace_fvars(
            &ty,
            &LArray::from_vec(fvs.clone()),
            &LArray::from_vec(vals),
        );
        let ty = elim_lets_core(m, &ty, elim_trivial)?;
        let tag = get_tag(m, mvar)?;
        let new_mvar = calls::mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)?;
        calls::assign(m, mvar, new_mvar.clone());
        let mut g = crate::tactic_do::util::mvar_id_bang(&new_mvar);
        for fv in &fvs {
            let ExprView::Fvar { fvar_id } = fv.view() else {
                unreachable!()
            };
            g = crate::tactic::meta::tactic::clear::exports::try_clear(m, g, fvar_id.clone())?;
        }
        Ok(g)
    })
}

lean_obj::import! {
    /// `instAddUses`'s `add := Uses.add` (ported).
    pap fn inst_add_uses_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_Uses_add___boxed" / 2;
    /// `instAddFVarUses`'s `add := FVarUses.add` (ported below, on Lean's map).
    pap fn inst_add_fvar_uses_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_FVarUses_add___boxed" / 2;
}

static INST_ADD_USES_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_add_uses_pap()));

/// `instAddUses`: `⟨Uses.add⟩` (the instance is its one method's closure; spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.instAddUses",
    module = "Lean.Elab.Tactic.Do.LetElim"
)]
pub fn inst_add_uses() -> lean_obj::Obj {
    INST_ADD_USES_V.get().clone()
}

/// `FVarUses` as Lean holds it: `Std.HashMap FVarId Uses`.
type LeanFVarUses =
    lean_types::lean_std::data::hash_map::basic::HashMap<FVarId, lean_types::Boxed<Uses>>;

/// `FVarUses.add a b` on Lean's map: `a.fold (init := b) fun acc k v => acc.alter k fun | none =>
/// some v | some v' => some (v + v')` (`alter` to `some` replaces in place or inserts, as `insert`
/// does).
fn lean_fvar_uses_add(a: &LeanFVarUses, b: LeanFVarUses) -> LeanFVarUses {
    use lean_types::BoxedApi;
    use slean_rt::containers::hash_map::HashMapExt;
    a.fold(b, |acc, k, v| {
        let nv = match acc.get(k) {
            None => v.clone(),
            Some(v2) => lean_types::Boxed::<Uses>::new(uses_add(v.get(), v2.get())),
        };
        acc.insert(k.clone(), nv)
    })
}

static INST_ADD_FVAR_USES_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_add_fvar_uses_pap()));

/// `instAddFVarUses`: `⟨FVarUses.add⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.instAddFVarUses",
    module = "Lean.Elab.Tactic.Do.LetElim"
)]
pub fn inst_add_fvar_uses() -> lean_obj::Obj {
    INST_ADD_FVAR_USES_V.get().clone()
}

static BVAR_USES_SINGLE_AUTO_V: lean_obj::LeanLazy<lean_types::init::prelude::Syntax> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{SourceInfo, SourceInfoApi, Syntax, SyntaxApi};
        let node = |k: &str, args: Vec<Syntax>| {
            Syntax::node(
                SourceInfo::none(),
                crate::tactic_do::util::make_name(k),
                LArray::from_vec(args),
            )
        };
        let atom = slean_init::core_data::init::prelude::mk_atom(lean_obj::LString::new(
            "get_elem_tactic",
        ));
        node(
            "Lean.Parser.Tactic.tacticSeq",
            vec![node(
                "Lean.Parser.Tactic.tacticSeq1Indented",
                vec![node(
                    "null",
                    vec![node("tacticGet_elem_tactic", vec![atom])],
                )],
            )],
        )
    });

/// `BVarUses.single`'s auto-parameter: the syntax of its default `by get_elem_tactic`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.BVarUses.single._auto_1",
    module = "Lean.Elab.Tactic.Do.LetElim"
)]
pub fn bvar_uses_single_auto_1() -> lean_types::init::prelude::Syntax {
    BVAR_USES_SINGLE_AUTO_V.get().clone()
}

/// `BVarUses numBVars` as Lean holds it.
type LBVarUses = lean_types::lean::elab::tactic::r#do::let_elim::BVarUses;
/// The `Vector Uses n` of `BVarUses.some` (an array; indexed by bound variables in reverse order).
type LUsesVector = lean_types::init::data::vector::basic::Vector<lean_types::Boxed<Uses>>;

/// `BVarUses.single n`: one use of the `n`-th bound variable among `numBVars`.
pub fn bvar_uses_single(num_bvars: &Nat, n: &Nat) -> LBVarUses {
    use lean_types::BoxedApi;
    use lean_types::init::data::vector::basic::VectorApi;
    use lean_types::lean::elab::tactic::r#do::let_elim::BVarUsesApi;
    // `.ofFn fun i => if i.val = numBVars - 1 - n then .one else .zero` (indexed in reverse order).
    let k = num_bvars
        .to_small()
        .expect("BVarUses.single: numBVars is small");
    let target = num_bvars.sub(&Nat::small(1)).sub(n);
    let uses: Vec<lean_types::Boxed<Uses>> = (0..k)
        .map(|i| {
            lean_types::Boxed::new(if Nat::small(i) == target {
                Uses::One
            } else {
                Uses::Zero
            })
        })
        .collect();
    LBVarUses::some(LUsesVector::mk(LArray::from_vec(uses)))
}

/// `BVarUses.pop`: the last bound variable's uses and the rest.
pub fn bvar_uses_pop(b: LBVarUses) -> (Uses, LBVarUses) {
    use lean_types::BoxedApi;
    use lean_types::init::data::vector::basic::VectorApi;
    use lean_types::lean::elab::tactic::r#do::let_elim::{BVarUsesApi, BVarUsesView};
    match b.view() {
        BVarUsesView::None => (Uses::Zero, LBVarUses::none()),
        BVarUsesView::Some { uses } => {
            let arr = uses.to_array().clone();
            let n = arr.len();
            let back = arr.iter().last().map(|u| u.get()).unwrap_or(Uses::Zero);
            let rest: Vec<lean_types::Boxed<Uses>> =
                arr.iter().take(n.saturating_sub(1)).cloned().collect();
            (
                back,
                LBVarUses::some(LUsesVector::mk(LArray::from_vec(rest))),
            )
        }
        _ => unreachable!(),
    }
}

/// `BVarUses.add a b`: the pointwise sum (`none` adds nothing).
pub fn bvar_uses_add(a: LBVarUses, b: LBVarUses) -> LBVarUses {
    use lean_types::BoxedApi;
    use lean_types::init::data::vector::basic::VectorApi;
    use lean_types::lean::elab::tactic::r#do::let_elim::{BVarUsesApi, BVarUsesView};
    let (ua, ub) = match (a.view(), b.view()) {
        (BVarUsesView::None, _) => return b,
        (_, BVarUsesView::None) => return a,
        (BVarUsesView::Some { uses: ua }, BVarUsesView::Some { uses: ub }) => {
            (ua.clone(), ub.clone())
        }
        _ => unreachable!(),
    };
    // `a.zipWith (fun a b => a + b) b`.
    let sum: Vec<lean_types::Boxed<Uses>> = ua
        .to_array()
        .iter()
        .zip(ub.to_array().iter())
        .map(|(x, y)| lean_types::Boxed::new(uses_add(x.get(), y.get())))
        .collect();
    LBVarUses::some(LUsesVector::mk(LArray::from_vec(sum)))
}

lean_obj::import! {
    /// `instAddBVarUses numBVars`'s `add := BVarUses.add` (ported), over `numBVars`.
    pap fn inst_add_bvar_uses_pap(num_bvars: Nat) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_BVarUses_add___boxed" / 3;
}

/// `over1Of2 f x`: `(f x.1, x.2)`.
pub fn over1_of2(
    f: &lean_obj::Obj,
    x: Prod<lean_obj::Obj, lean_obj::Obj>,
) -> Prod<lean_obj::Obj, lean_obj::Obj> {
    use lean_types::ProdApi;
    let f = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f.clone());
    Prod::new(f.apply1(x.fst().clone()), x.snd().clone())
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.single", erased = [2], red_arg(x0, x1))]
    pub fn bvar_uses_single(num_bvars: Nat, n: Nat) -> super::LBVarUses {
        super::bvar_uses_single(&num_bvars, &n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.pop", boxed)]
    pub fn bvar_uses_pop(
        _num_bvars: &Nat,
        b: super::LBVarUses,
    ) -> Prod<lean_types::Boxed<Uses>, super::LBVarUses> {
        use lean_types::BoxedApi;
        let (u, rest) = super::bvar_uses_pop(b);
        Prod::new(lean_types::Boxed::new(u), rest)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.BVarUses.add", boxed, red_arg(x1, x2))]
    pub fn bvar_uses_add(
        _num_bvars: &Nat,
        a: super::LBVarUses,
        b: super::LBVarUses,
    ) -> super::LBVarUses {
        super::bvar_uses_add(a, b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.instAddBVarUses")]
    pub fn inst_add_bvar_uses(num_bvars: Nat) -> lean_types::init::prelude::Add<super::LBVarUses> {
        use lean_obj::Value;
        lean_types::init::prelude::Add::from_obj(
            super::inst_add_bvar_uses_pap(num_bvars).into_obj(),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.over1Of2", erased = [0, 1, 2], red_arg(x3, x4))]
    pub fn over1_of2(
        f: lean_obj::Obj,
        x: Prod<lean_obj::Obj, lean_obj::Obj>,
    ) -> Prod<lean_obj::Obj, lean_obj::Obj> {
        super::over1_of2(&f, x)
    }

    /// `FVarUses.add a b` on Lean's map.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.FVarUses.add", boxed)]
    pub fn fvar_uses_add(a: &super::LeanFVarUses, b: super::LeanFVarUses) -> super::LeanFVarUses {
        super::lean_fvar_uses_add(a, b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Uses.add", boxed, repr(x0 = u8, x1 = u8), ret_repr = u8)]
    pub fn uses_add(a: Uses, b: Uses) -> Uses {
        super::uses_add(a, b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Uses.toNat", boxed, repr(x0 = u8))]
    pub fn uses_to_nat(u: Uses) -> Nat {
        Nat::small(super::uses_to_nat(u))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Uses.fromNat", boxed, ret_repr = u8)]
    pub fn uses_from_nat(n: &Nat) -> Uses {
        super::uses_from_nat(n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.addMData")]
    pub fn add_mdata(d: KVMap, e: Expr) -> Expr {
        super::add_mdata(&d, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.LetElim.0.Lean.Elab.Tactic.Do.okToDup",
        boxed
    )]
    pub fn ok_to_dup(e: &Expr) -> bool {
        super::ok_to_dup(e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.doNotDup", boxed, repr(x0 = u8))]
    pub fn do_not_dup(u: Uses, rhs: &Expr, elim_trivial: bool) -> bool {
        super::do_not_dup(u, rhs, elim_trivial)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elimLetsCore", boxed)]
    pub fn elim_lets_core(m: &mut MetaM<'_>, e: Expr, elim_trivial: bool) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::elim_lets_core(m, &e, elim_trivial)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elimLets", boxed)]
    pub fn elim_lets(m: &mut MetaM<'_>, mvar: MVarId, elim_trivial: bool) -> MetaResult<MVarId> {
        crate::tactic_do::util::init();
        super::elim_lets(m, &mvar, elim_trivial)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "let_elim/derived.rs"]
pub mod derived;
