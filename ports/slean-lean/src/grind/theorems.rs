//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Theorems.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): collections of E-matching and injectivity theorems
//! indexed by symbol and by origin, with `Theorems.eraseDecl` and `getProofForDecl`
//! (`getProofWithFreshMVarLevels` is in `emt_misc`).
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::head_index::{HeadIndex, HeadIndexView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginView, TheoremLike, Theorems};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::{PersistentHashMapExt, PersistentHashSetExt};

type SMap = PersistentHashMap<Name, List<Obj>>;
type OMap = PersistentHashMap<Origin, List<Obj>>;
type OSet = PersistentHashSet<Origin>;

fn smap(s: &Theorems<Obj>) -> &SMap {
    SMap::cast_ref(s.smap())
}

fn omap(s: &Theorems<Obj>) -> &OMap {
    OMap::cast_ref(s.omap())
}

fn origins(s: &Theorems<Obj>) -> &OSet {
    OSet::cast_ref(s.origins())
}

fn erased(s: &Theorems<Obj>) -> &OSet {
    OSet::cast_ref(s.erased())
}

/// `Origin.key o`: the name identifying the origin.
#[lean_obj::lean_export("Lean.Meta.Grind.Origin.key", boxed)]
pub fn key(o: &Origin) -> Name {
    match o.view() {
        OriginView::Decl { decl_name } => decl_name.clone(),
        OriginView::Fvar { fvar_id } => fvar_id.name().clone(),
        OriginView::Stx { id, .. } => id.clone(),
        OriginView::Local { id } => id.clone(),
    }
}

/// `Origin.pp o`.
#[lean_obj::lean_export("Lean.Meta.Grind.Origin.pp")]
pub fn pp(o: Origin) -> MessageData {
    match o.view() {
        OriginView::Decl { decl_name } => {
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
        }
        OriginView::Fvar { fvar_id } => crate::data::vocab::message_format::of_expr_port(
            crate::data::vocab::expr::mk_fvar(fvar_id.clone()),
        ),
        OriginView::Stx { r#ref, .. } => {
            crate::data::vocab::message_format::of_syntax(r#ref.clone())
        }
        OriginView::Local { id } => crate::data::vocab::message::message_of_name(id.clone()),
    }
}

/// `Theorems.mkEmpty α`: `{}`.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.mkEmpty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn mk_empty() -> Theorems<Obj> {
    Theorems::mk(
        SMap::empty().into_obj(),
        OSet::empty().into_obj(),
        OSet::empty().into_obj(),
        OMap::empty().into_obj(),
    )
}

/// `m.insert k (v :: thms)` when `k` has theorems `thms`, else `m.insert k [v]`.
fn push_at<K: slean_rt::containers::Key>(
    m: PersistentHashMap<K, List<Obj>>,
    k: K,
    v: Obj,
) -> PersistentHashMap<K, List<Obj>> {
    let thms = m.find(&k).cloned().unwrap_or_else(List::nil);
    m.insert(k, List::cons(v, thms))
}

/// Field indices of `Theorems.mk smap origins erased omap`.
const SMAP: usize = 0;
const ORIGINS: usize = 1;
const ERASED: usize = 2;
const OMAP: usize = 3;

/// `f` over field `i` of `s`, taken out of it: in place when `s` is exclusive (the update copies
/// neither `s` nor a persistent map it holds alone, as Lean's reset/reuse does).
fn modify_field(s: Theorems<Obj>, i: usize, f: impl FnOnce(Obj) -> Obj) -> Theorems<Obj> {
    let mut o = s.into_obj();
    {
        let mut m = o.make_mut().expect("Theorems");
        let v = m.take(i);
        m.set(i, f(v));
    }
    Theorems::from_obj(o)
}

/// `Theorems.insert s thm`: `thm` under its origin with all its symbols, and under its first
/// symbol with that symbol dropped from it.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.insert", erased = [0], red_arg(x1, x2, x3))]
pub fn insert(inst: TheoremLike<Obj>, s: Theorems<Obj>, thm: Obj) -> Theorems<Obj> {
    let syms =
        List::<HeadIndex>::from_obj(Closure::cast_ref(inst.get_symbols()).apply1(thm.clone()));
    let (decl_name, rest) = match syms.view() {
        ListView::Cons { head, tail } => match head.view() {
            HeadIndexView::Const { const_name } => (const_name.clone(), tail.clone()),
            _ => return unreachable_insert(),
        },
        ListView::Nil => return unreachable_insert(),
    };
    let origin = Origin::from_obj(Closure::cast_ref(inst.get_origin()).apply1(thm.clone()));
    let s = modify_field(s, ORIGINS, |m| {
        OSet::from_obj(m).insert(origin.clone()).into_obj()
    });
    let s = modify_field(s, ERASED, |m| OSet::from_obj(m).erase(&origin).into_obj());
    let s = modify_field(s, OMAP, |m| {
        push_at(OMap::from_obj(m), origin, thm.clone()).into_obj()
    });
    let thm = Closure::cast_ref(inst.set_symbols()).apply2(thm, rest.into_obj());
    modify_field(s, SMAP, |m| {
        push_at(SMap::from_obj(m), decl_name, thm).into_obj()
    })
}

/// `Theorems.insert`'s `unreachable!`: Lean's panic, then the default theorems.
fn unreachable_insert() -> Theorems<Obj> {
    let msg = LString::new(
        "PANIC at Lean.Meta.Grind.Theorems.insert Lean.Meta.Tactic.Grind.Theorems:83:6: unreachable code has been reached",
    );
    ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
        &Inhabited::mk(::lean_obj::retype(mk_empty())),
        msg,
    ))
}

/// `Theorems.contains s origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.contains", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn contains(s: &Theorems<Obj>, origin: &Origin) -> bool {
    origins(s).contains(origin)
}

/// `Theorems.erase s origin`: marked erased and removed from the origins.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.erase", erased = [0], red_arg(x1, x2))]
pub fn erase(s: Theorems<Obj>, origin: Origin) -> Theorems<Obj> {
    let s = modify_field(s, ERASED, |m| {
        OSet::from_obj(m).insert(origin.clone()).into_obj()
    });
    modify_field(s, ORIGINS, |m| OSet::from_obj(m).erase(&origin).into_obj())
}

/// `Theorems.isErased s origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.isErased", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn is_erased(s: &Theorems<Obj>, origin: &Origin) -> bool {
    erased(s).contains(origin)
}

/// `Theorems.retrieve? s sym`: the theorems under `sym`, removed from `s`.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.retrieve?", erased = [0], red_arg(x1, x2))]
pub fn retrieve_q(s: Theorems<Obj>, sym: Name) -> LOption<Prod<List<Obj>, Theorems<Obj>>> {
    match retrieve(s, &sym) {
        Some((thms, s)) => LOption::some(Prod::new(thms, s)),
        None => LOption::none(),
    }
}

fn retrieve(s: Theorems<Obj>, sym: &Name) -> Option<(List<Obj>, Theorems<Obj>)> {
    match retrieve_in(s, sym) {
        (s, Some(thms)) => Some((thms, s)),
        (_, None) => None,
    }
}

/// `retrieve` keeping `s` (unchanged) when `sym` has no entry; the entry erased in place.
fn retrieve_in(s: Theorems<Obj>, sym: &Name) -> (Theorems<Obj>, Option<List<Obj>>) {
    let Some(thms) = smap(&s).find(sym).cloned() else {
        return (s, None);
    };
    let s = modify_field(s, SMAP, |m| SMap::from_obj(m).erase(sym).into_obj());
    (s, Some(thms))
}

/// Whether `TheoremsArray.retrieve? s sym` finds theorems (some element has a non-empty list
/// under `sym`).
pub fn array_retrieve_finds(s: &Obj, sym: &Name) -> bool {
    LArray::<Theorems<Obj>>::cast_ref(s)
        .iter()
        .any(|t| smap(t).find(sym).is_some_and(|l| !l.is_nil()))
}

/// `Theorems.find s origin`: the theorems of `origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.find", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn find(s: &Theorems<Obj>, origin: &Origin) -> List<Obj> {
    omap(s).find(origin).cloned().unwrap_or_else(List::nil)
}

/// `Theorems.getOrigins s`: `s.origins.toList` (the fold's order, reversed).
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.getOrigins", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn get_origins(s: &Theorems<Obj>) -> List<Origin> {
    origins(s).fold(List::nil(), |l, o| List::cons(o.clone(), l))
}

/// `Theorems.collectSymbols s acc`: `acc` with the constant symbols of the theorems of `s` whose
/// origin is not erased.
pub fn collect_symbols(
    inst: &TheoremLike<Obj>,
    s: &Theorems<Obj>,
    acc: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    use slean_rt::containers::TreeSetExt as _;
    let get_symbols = Closure::cast_ref(inst.get_symbols());
    omap(s).foldl(acc, |acc, origin, thms| {
        if erased(s).contains(origin) {
            return acc;
        }
        thms.iter().fold(acc, |acc, thm| {
            let syms = List::<HeadIndex>::from_obj(get_symbols.apply1(thm.clone()));
            syms.iter().fold(acc, |acc, sym| match sym.view() {
                HeadIndexView::Const { const_name } => {
                    acc.insert(slean_rt::containers::name::quick_cmp, const_name.clone())
                }
                _ => acc,
            })
        })
    })
}

/// `l₁ ++ l₂`.
fn append(l1: &List<Obj>, l2: List<Obj>) -> List<Obj> {
    if l2.is_nil() {
        return l1.clone();
    }
    let front: Vec<Obj> = l1.iter().cloned().collect();
    front.into_iter().rev().fold(l2, |l, x| List::cons(x, l))
}

/// `TheoremsArray.retrieve? s sym`: the theorems under `sym` in every element, removed.
#[lean_obj::lean_export("Lean.Meta.Grind.TheoremsArray.retrieve?", erased = [0], red_arg(x1, x2))]
pub fn array_retrieve_q(s: Obj, sym: Name) -> LOption<Prod<List<Obj>, Obj>> {
    let mut arr = LArray::<Theorems<Obj>>::from_obj(s);
    let mut result = List::nil();
    {
        let mut m = arr.make_mut();
        for i in 0..m.len() {
            let (t, thms) = retrieve_in(m.take(i), &sym);
            m.set(i, t);
            if let Some(thms) = thms {
                result = append(&result, thms);
            }
        }
    }
    if result.is_nil() {
        return LOption::none();
    }
    LOption::some(Prod::new(result, arr.into_obj()))
}

/// `TheoremsArray.insert s thm`: into the first element (a new one when `s` is empty).
#[lean_obj::lean_export("Lean.Meta.Grind.TheoremsArray.insert", erased = [0], red_arg(x1, x2, x3))]
pub fn array_insert(inst: TheoremLike<Obj>, s: Obj, thm: Obj) -> Obj {
    let mut arr = LArray::<Theorems<Obj>>::from_obj(s);
    if arr.len() == 0 {
        return LArray::from_vec(vec![insert(inst, mk_empty(), thm)]).into_obj();
    }
    {
        let mut m = arr.make_mut();
        let t = m.take(0);
        m.set(0, insert(inst, t, thm));
    }
    arr.into_obj()
}

/// `TheoremsArray.isErased s origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.TheoremsArray.isErased", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn array_is_erased(s: &Obj, origin: &Origin) -> bool {
    LArray::<Theorems<Obj>>::cast_ref(s)
        .iter()
        .any(|t| is_erased(t, origin))
}

/// `TheoremsArray.find s origin`: the theorems of `origin` in every element, in order.
#[lean_obj::lean_export("Lean.Meta.Grind.TheoremsArray.find", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn array_find(s: &Obj, origin: &Origin) -> List<Obj> {
    LArray::<Theorems<Obj>>::cast_ref(s)
        .iter()
        .fold(List::nil(), |r, t| {
            let thms = find(t, origin);
            if thms.is_nil() { r } else { append(&r, thms) }
        })
}

/// `getProofForDecl declName` (`Theorems.lean`): the constant at its universe parameters, a
/// definition (not originally a theorem) required to have a propositional type.
#[lean_obj::lean_export("Lean.Meta.Grind.getProofForDecl", boxed)]
pub fn get_proof_for_decl(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> crate::grind::handles::Res<lean_types::lean::expr::Expr> {
    let decl_name = &decl_name;
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::Level;
    let info = crate::meta::imports::get_const_val(m, decl_name.clone())?;
    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut());
    if !crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone())
        && !crate::grind::meta_calls::is_prop(m, info.r#type().clone())?
    {
        let msg = crate::m!(
            "invalid `grind` theorem `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "`, type is not a proposition"
        );
        return crate::meta::synth_instance::throw_error(m, msg);
    }
    let us: Vec<Level> = info
        .level_params()
        .iter()
        .map(|n| Level::param(n.clone()))
        .collect();
    Ok(Expr::r#const(
        decl_name.clone(),
        lean_types::List::from_vec(us),
    ))
}

/// `instEmptyCollectionTheorems` (`Theorems.lean`): `⟨Theorems.mkEmpty α⟩`, a one-field class
/// (the value itself; `α` erased).
#[lean_obj::lean_export("Lean.Meta.Grind.instEmptyCollectionTheorems", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_empty_collection_theorems() -> Theorems<Obj> {
    mk_empty()
}

/// `Theorems.eraseDecl s declName` (`Theorems.lean`): `s` without `declName`'s theorem, or
/// without its equation theorems when it is a definition; an error when it was not there.
#[lean_obj::lean_export("Lean.Meta.Grind.Theorems.eraseDecl", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn erase_decl(
    m: &mut lean_types::monad::MetaM<'_>,
    s: Theorems<Obj>,
    decl_name: Name,
) -> crate::grind::handles::Res<Theorems<Obj>> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::tactic::grind::theorems::OriginApi;
    let throw_err =
        |m: &mut lean_types::monad::MetaM<'_>| -> crate::grind::handles::Res<Theorems<Obj>> {
            use crate::core::rt::trace::TraceM;
            let r = m.inner_mut().ref_();
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` is not marked with the `[grind]` attribute"
            );
            let msg = m.add_message_context(msg)?;
            Err(lean_types::lean::exception::Exception::error(r, msg))
        };
    let env = m.inner_mut().env();
    if !crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        let Some(eqns) = crate::meta::eqns::exports::get_eqns_for_q(m, decl_name.clone())?
            .get()
            .cloned()
        else {
            return throw_err(m);
        };
        if !eqns
            .iter()
            .all(|eqn| contains(&s, &Origin::decl(eqn.clone())))
        {
            return throw_err(m);
        }
        return Ok(eqns
            .iter()
            .fold(s, |s, eqn| erase(s, Origin::decl(eqn.clone()))));
    }
    if !contains(&s, &Origin::decl(decl_name.clone())) {
        return throw_err(m);
    }
    Ok(erase(s, Origin::decl(decl_name)))
}

/// `getProofWithFreshMVarLevels thm` (`Theorems.lean`, over the `TheoremLike` dictionary): `thm`'s
/// proof with fresh universe metavariables for its universe parameters (a constant proof's own
/// parameters when the theorem lists none).
#[lean_obj::lean_export("Lean.Meta.Grind.getProofWithFreshMVarLevels", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn get_proof_with_fresh_mvar_levels(
    m: &mut lean_types::monad::MetaM<'_>,
    inst: TheoremLike<Obj>,
    thm: Obj,
) -> crate::grind::handles::Res<lean_types::lean::expr::Expr> {
    use lean_types::lean::expr::{Expr, ExprView};
    let proof = Expr::from_obj(Closure::cast_ref(inst.get_proof()).apply1(thm.clone()));
    let us = LArray::<Name>::from_obj(Closure::cast_ref(inst.get_level_params()).apply1(thm));
    if us.is_empty() {
        if let ExprView::Const { decl_name, .. } = proof.view() {
            let decl_name = decl_name.clone();
            // `getConstVal declName`, as Lean: the signature, which a theorem of this file has
            // before its proof (`getConstInfo` waited for the proof).
            let info = crate::meta::imports::get_const_val(m, decl_name.clone())?;
            if matches!(
                lean_types::lean::declaration::ConstantValApi::level_params(&info).view(),
                ListView::Nil
            ) {
                return Ok(proof);
            }
            return crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, decl_name);
        }
        return Ok(proof);
    }
    let mut us2 = Vec::with_capacity(us.len());
    for _ in us.iter() {
        us2.push(crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)?);
    }
    Ok(
        crate::meta::level_params::exports::instantiate_level_params_array(
            &proof,
            us,
            LArray::from_vec(us2),
        ),
    )
}

// `Origin`'s `BEq` and `Hashable` instances (by `key`), built as Lean builds them: paps over
// their lambdas.

lean_obj::import! {
    pap fn origin_beq_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instBEqOrigin___lam__0___boxed" / 2;
    pap fn origin_hash_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instHashableOrigin___lam__0___boxed" / 1;
}

/// `instBEqOrigin`'s `beq a b := a.key == b.key`.
#[lean_obj::lean_export("Lean.Meta.Grind.instBEqOrigin._lam_0", boxed)]
pub fn inst_beq_origin_lam(a: &Obj, b: &Obj) -> u8 {
    use lean_types::derive::BEq;
    key(Origin::cast_ref(a)).beq(&key(Origin::cast_ref(b))) as u8
}

/// `instHashableOrigin`'s `hash a := hash a.key`.
#[lean_obj::lean_export("Lean.Meta.Grind.instHashableOrigin._lam_0", boxed)]
pub fn inst_hashable_origin_lam(a: &Obj) -> u64 {
    lean_types::derive::Hashable::hash(&key(Origin::cast_ref(a)))
}

/// `instBEqOrigin`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instBEqOrigin",
    module = "Lean.Meta.Tactic.Grind.Theorems"
)]
pub fn inst_beq_origin() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(origin_beq_closure()));
    V.get().clone()
}

/// `instHashableOrigin`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instHashableOrigin",
    module = "Lean.Meta.Tactic.Grind.Theorems"
)]
pub fn inst_hashable_origin() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(origin_hash_closure()));
    V.get().clone()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "theorems/derived.rs"]
pub mod derived;
