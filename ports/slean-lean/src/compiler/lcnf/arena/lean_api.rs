//! The simplifier's `SimpM` entries Lean code calls (`Lean/Compiler/LCNF/Simp/Main.lean`), on the
//! arena: the simplifier is built from Lean's `Simp.Context`, `Simp.State` and `DiscrM.Context`
//! (their variables decoded from the local context), runs, and writes the state back (the
//! substitution's, renaming's and occurrence map's additions replayed in order onto Lean's maps,
//! as the object-level simplifier's were). `Decl.simp` itself never goes through here: spec 023
//! FR86.

use super::simp::{ASimp, Config, CtorInfo, CtorKey, FDI_MANY, FDI_MUST, FDI_ONCE, NameKey, Res};
use super::{Arena, ArgN, V};
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::Arg;
use lean_types::lean::compiler::lcnf::simp::discr_m::{self, CtorInfoView};
use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{
    FunDeclInfo, FunDeclInfoMap, FunDeclInfoMapApi as _,
};
use lean_types::lean::compiler::lcnf::simp::simp_m;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{CompilerM, LcnfSimpM};
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;
use slean_rt::containers::tree_map::TreeMapExt;
use slean_rt::containers::tree_set::TreeSetExt;

/// `Name.quickCmp` on the variables' names: the order of `FVarIdMap` and `FVarIdSet`.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX)
}

fn arg_of(a: &mut Arena, m: &CompilerM<'_>, x: &Arg) -> ArgN {
    a.decode_arg(m, x).expect("a pure argument")
}

/// The simplifier of `ctx`, its state not loaded yet ([`load_state`]).
fn of_ctx(ctx: &simp_m::Context) -> ASimp {
    let c = ctx.config();
    let mut s = ASimp::new(
        Arena::default(),
        Config {
            eta_poly: c.eta_poly(),
            inline_partial: c.inline_partial(),
            implemented_by: c.implemented_by(),
            inline_defs: c.inline_defs(),
        },
    );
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
    s
}

/// `st` and `discr` loaded into `s`, whose arena holds the entry's code already (so that its
/// binders are the variables the state's maps name).
fn load_state(s: &mut ASimp, m: &CompilerM<'_>, st: &simp_m::State, discr: &discr_m::Context) {
    let ctors = TreeMap::<FVarId, Obj>::from_obj(discr.discr_ctor_map().clone());
    let entries: Vec<(FVarId, Obj)> = ctors.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    for (k, v) in entries {
        let d = s.a.decode_free(m, &k);
        let info =
            match lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo::cast_ref(&v).view() {
                CtorInfoView::Ctor { val, args } => CtorInfo::Ctor {
                    val: val.clone(),
                    args: args.iter().map(|x| arg_of(&mut s.a, m, x)).collect(),
                },
                CtorInfoView::NatVal { n } => CtorInfo::NatVal(n.clone()),
            };
        s.discr.discr_ctor_map.insert(d, info);
    }
    let discrs =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Expr, FVarId>::from_obj(
            discr.ctor_discr_map().clone(),
        );
    let entries: Vec<(Expr, FVarId)> = discrs.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    for (k, v) in entries {
        let f = crate::data::vocab::expr::get_app_fn(&k);
        if let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() {
            *s.discr
                .ctor_heads
                .entry(NameKey(decl_name.clone()))
                .or_insert(0) += 1;
        }
        let d = s.a.decode_free(m, &v);
        if let Some(key) = CtorKey::of_expr(&k) {
            s.discr.ctor_discr_map.insert(key, d);
        }
    }
    let subst = HashMap::<FVarId, Arg>::from_obj(st.subst().clone());
    let entries: Vec<(FVarId, Arg)> = subst.fold(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    for (k, v) in entries {
        let x = s.a.decode_free(m, &k);
        let a = arg_of(&mut s.a, m, &v);
        s.add_subst(x, a);
    }
    let used: Vec<FVarId> = st.used().foldl(Vec::new(), |mut acc, k| {
        acc.push(k.clone());
        acc
    });
    for k in used {
        let x = s.a.decode_free(m, &k);
        s.mark_used(x);
    }
    let fdi: Vec<(FVarId, FunDeclInfo)> =
        st.fun_decl_info_map()
            .map()
            .fold(Vec::new(), |mut acc, k, v| {
                acc.push((k.clone(), v.get()));
                acc
            });
    for (k, i) in fdi {
        let x = s.a.decode_free(m, &k);
        let b = match i {
            FunDeclInfo::Once => FDI_ONCE,
            FunDeclInfo::Many => FDI_MANY,
            _ => FDI_MUST,
        };
        s.fdi_set(x, b);
    }
    s.simplified = st.simplified();
    s.visited = nat_usize(st.visited());
    s.inline = nat_usize(st.inline());
    s.inline_local = nat_usize(st.inline_local());
    let (curr, max) = crate::compiler::lcnf::compiler_m::rec_depth(m);
    s.depth = curr;
    s.max_depth = max;
    // From here on, what changes is written back.
    s.subst_log = Some(Vec::new());
    s.renaming_log = Some(Vec::new());
    s.fdi_log = Some(Vec::new());
}

/// `Simp.State` of `s`: `orig`'s maps with `s`'s additions replayed in order.
fn lean_state(s: &mut ASimp, orig: &simp_m::State) -> simp_m::State {
    let mut subst = HashMap::<FVarId, Arg>::from_obj(orig.subst().clone());
    for (v, a) in s.subst_log.take().unwrap_or_default() {
        subst = subst.insert(s.a.var(v).fvar.clone(), s.a.encode_arg(&a));
    }
    let mut used: TreeSet<FVarId> = orig.used().clone();
    for (i, &u) in s.used.iter().enumerate() {
        if u {
            let f = &s.a.var(i as V).fvar;
            if !used.contains(fvar_cmp, f) {
                used = used.insert(fvar_cmp, f.clone());
            }
        }
    }
    let mut renaming = TreeMap::<FVarId, Name>::from_obj(orig.binder_renaming().clone());
    for (v, n) in s.renaming_log.take().unwrap_or_default() {
        renaming = renaming.insert(fvar_cmp, s.a.var(v).fvar.clone(), n);
    }
    let mut fdi = orig.fun_decl_info_map().map().clone();
    for (v, b) in s.fdi_log.take().unwrap_or_default() {
        let info = match b {
            FDI_ONCE => FunDeclInfo::Once,
            FDI_MANY => FunDeclInfo::Many,
            _ => FunDeclInfo::MustInline,
        };
        fdi = fdi.insert(s.a.var(v).fvar.clone(), lean_types::Boxed::new(info));
    }
    let n = |v: usize| Nat::from_u64(v as u64);
    simp_m::State::mk(
        subst.into_obj(),
        used,
        renaming.into_obj(),
        FunDeclInfoMap::mk(fdi),
        s.simplified,
        n(s.visited),
        n(s.inline),
        n(s.inline_local),
    )
}

/// `run` on the simplifier of `m`'s context and state, its inputs decoded first by `decode`; the
/// local context brought up to date and the state written back afterwards, also when `run` fails
/// (`StateRefT` keeps the updates before an exception).
pub(crate) fn with_simp<I, T>(
    m: &mut LcnfSimpM<'_>,
    decode: impl FnOnce(&mut ASimp, &CompilerM<'_>) -> I,
    run: impl FnOnce(&mut ASimp, &mut CompilerM<'_>, I) -> Res<T>,
) -> Res<T> {
    let ctx = m.ctx().clone();
    let st = m.get_state();
    let discr = m.inner().ctx().clone();
    let mut s = of_ctx(&ctx);
    let inputs = decode(&mut s, m.inner_mut().inner_mut());
    load_state(&mut s, m.inner_mut().inner_mut(), &st, &discr);
    let r = run(&mut s, m.inner_mut().inner_mut(), inputs);
    s.a.sync_lctx(m.inner_mut().inner_mut());
    let new = lean_state(&mut s, &st);
    m.state().set(new);
    r
}
