//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/Basic.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): many-sorted EPR problems and their `BitVec` encoding (the types
//! are lean-types' `epr::basic`): the universes of the sorts, their segments, the introduced
//! elements, and the instantiation of quantified facts.

use lean_obj::{LArray, Nat, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvQuantifiedFact, BvQuantifiedFactApi, BvSortInfo, BvSortInfoApi, BvUniverse, BvUniverseApi,
    EncodedTerm, IntroducedElement, IntroducedElementApi, IntroducedElements,
    IntroducedElementsApi, IntroductionTemplate, IntroductionTemplateApi, QuantifiedFactApi,
    Segment, SegmentApi, SegmentDescrApi, SortId, SortInfo, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::HypApi;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `SortInfo.card info`: the number of elements of the sort.
pub fn sort_info_card(info: &SortInfo) -> usize {
    info.elements().len()
}

/// `SortInfo.default info`: the sort's first element (`elements[0]!`).
pub fn sort_info_default(info: &SortInfo) -> Expr {
    match info.elements().get(0) {
        Some(e) => e.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            default_expr()
        }
    }
}

/// `(default : Expr)`.
pub fn default_expr() -> Expr {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

/// `BvSortInfo.bvType info`: `BitVec info.width`.
pub fn bv_type(width: &Nat) -> Expr {
    Expr::app(
        Expr::r#const(crate::sym::names::make("BitVec"), lean_types::List::nil()),
        crate::data::vocab::expr::mk_nat_lit(width.clone()),
    )
}

// ----- `BvUniverse`, `BvSortInfo`, `Segment` and introduced elements (Lean v4.38.0-rc2)

crate::name! {
    BITVEC_OF_NAT = "BitVec.ofNat",
    BITVEC_ULT = "BitVec.ult",
    EQ = "Eq",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    LIST = "List",
    LIST_INST_MEMBERSHIP = "List.instMembership",
    MEMBERSHIP_MEM = "Membership.mem",
    ULT_OF_IN_IMAGE = "Std.Tactic.BVDecide.EPR.BitVec.ult_of_inImage",
    IN_IMAGE_TO_BV_AUX = "Std.Tactic.BVDecide.EPR.BitVec.inImage_toBvAux",
    TO_SORT_AUX_TO_BV_AUX_EQ_OF_MEM = "Std.Tactic.BVDecide.EPR.BitVec.toSortAux_toBvAux_eq_of_mem",
}

fn cnst(n: &Name, us: Vec<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::from_vec(us))
}

fn mk_app_n(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn nat_expr(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr (BitVec.ofNat w n)`: `BitVec.ofNat w (n % 2^w)` with `Nat` literals.
pub fn bv_lit(width: &Nat, n: &Nat) -> Expr {
    let modulus = Nat::small(2).pow(width);
    mk_app_n(
        cnst(BITVEC_OF_NAT.get(), vec![]),
        &[&nat_expr(width), &nat_expr(&n.modulo(&modulus))],
    )
}

/// `BvUniverse.bvType info`: `BitVec info.width`.
pub fn univ_bv_type(u: &BvUniverse) -> Expr {
    bv_type(u.width())
}

/// `BvUniverse.appToBv info e`.
pub fn app_to_bv(u: &BvUniverse, e: &Expr) -> Expr {
    Expr::app(u.to_bv().clone(), e.clone())
}

/// `BvUniverse.appToSort info bv`.
pub fn app_to_sort(u: &BvUniverse, bv: &Expr) -> Expr {
    Expr::app(u.to_sort().clone(), bv.clone())
}

/// `BvUniverse.mkGuard info bv`: `bv.ult size = true`, bounding `bv` by the sort's size.
pub fn mk_guard(u: &BvUniverse, bv: &Expr) -> Expr {
    let size = bv_lit(u.width(), u.size());
    let ult = mk_app_n(
        cnst(BITVEC_ULT.get(), vec![]),
        &[&nat_expr(u.width()), bv, &size],
    );
    mk_app_n(
        cnst(
            EQ.get(),
            vec![lean_types::lean::level::Level::succ(
                lean_types::lean::level::Level::zero(),
            )],
        ),
        &[
            &cnst(BOOL.get(), vec![]),
            &ult,
            &cnst(BOOL_TRUE.get(), vec![]),
        ],
    )
}

/// `BvUniverse.mkInImage info bv`.
pub fn mk_in_image(u: &BvUniverse, bv: &Expr) -> Expr {
    Expr::app(u.in_image().clone(), bv.clone())
}

/// `mkListMem level type list e`: `e ∈ list`.
pub fn mk_list_mem(
    level: &lean_types::lean::level::Level,
    ty: &Expr,
    list: &Expr,
    e: &Expr,
) -> Expr {
    let list_type = Expr::app(cnst(LIST.get(), vec![level.clone()]), ty.clone());
    let inst = Expr::app(
        cnst(LIST_INST_MEMBERSHIP.get(), vec![level.clone()]),
        ty.clone(),
    );
    mk_app_n(
        cnst(MEMBERSHIP_MEM.get(), vec![level.clone(), level.clone()]),
        &[ty, &list_type, &inst, list, e],
    )
}

/// `BvUniverse.mkGuardProof info bv imageProof`: `info.mkGuard bv` from `info.mkInImage bv`.
pub fn mk_guard_proof(u: &BvUniverse, bv: &Expr, image_proof: &Expr) -> Expr {
    mk_app_n(
        cnst(ULT_OF_IN_IMAGE.get(), vec![u.level().clone()]),
        &[
            u.r#type(),
            &nat_expr(u.width()),
            u.elem_list(),
            u.elem_list_lt(),
            &nat_expr(u.size()),
            u.elem_list_length(),
            bv,
            image_proof,
        ],
    )
}

/// `BvUniverse.mkImageProof info e memProof`: `info.mkInImage (info.appToBv e)` from
/// `e ∈ elemList`.
pub fn mk_image_proof(u: &BvUniverse, e: &Expr, mem_proof: &Expr) -> Expr {
    mk_app_n(
        cnst(IN_IMAGE_TO_BV_AUX.get(), vec![u.level().clone()]),
        &[
            u.r#type(),
            &nat_expr(u.width()),
            u.elem_list(),
            e,
            mem_proof,
        ],
    )
}

/// `BvUniverse.mkDecodeProof info e memProof`: `info.appToSort (info.appToBv e) = e` from
/// `e ∈ elemList`.
pub fn mk_decode_proof(u: &BvUniverse, e: &Expr, mem_proof: &Expr) -> Expr {
    mk_app_n(
        cnst(
            TO_SORT_AUX_TO_BV_AUX_EQ_OF_MEM.get(),
            vec![u.level().clone()],
        ),
        &[
            u.r#type(),
            &nat_expr(u.width()),
            u.elem_list(),
            u.elem_list_lt(),
            u.default(),
            e,
            mem_proof,
        ],
    )
}

/// `Segment.liftMem segment x mem`: `x ∈ elemList` from `mem : x ∈ segment.list`.
pub fn segment_lift_mem(seg: &Segment, x: &Expr, mem: &Expr) -> Expr {
    crate::data::vocab::expr2::beta(
        seg.lift_mem_proof().clone(),
        LArray::from_vec(vec![x.clone(), mem.clone()]),
    )
}

/// `segment.mkMem e`.
pub fn segment_mk_mem(seg: &Segment, e: &Expr) -> Expr {
    let f = lean_obj::closure::Closure::from_obj(seg.to_segment_descr().mk_mem().clone());
    Expr::from_obj(f.apply1(e.clone().into_obj()))
}

/// `segment.mkIdx? e`.
pub fn segment_mk_idx(seg: &Segment, e: &Expr) -> Option<(Nat, Expr)> {
    let f = lean_obj::closure::Closure::from_obj(seg.to_segment_descr().mk_idx_q().clone());
    let r =
        lean_types::Option::<lean_types::Prod<Nat, Expr>>::from_obj(f.apply1(e.clone().into_obj()));
    r.get().map(|p| (p.fst().clone(), p.snd().clone()))
}

/// `segment.liftIdxProof i x proof`.
pub fn segment_lift_idx(seg: &Segment, i: &Nat, x: &Expr, proof: &Expr) -> (Nat, Expr) {
    let f = lean_obj::closure::Closure::from_obj(seg.lift_idx_proof().clone());
    let r = lean_types::Prod::<Nat, Expr>::from_obj(f.apply3(
        i.clone().into_obj(),
        x.clone().into_obj(),
        proof.clone().into_obj(),
    ));
    (r.fst().clone(), r.snd().clone())
}

/// `segment.encode encodeArg e` (`encodeArg` a closure `Expr → Option EncodedTerm`).
pub fn segment_encode(seg: &Segment, encode_arg: &lean_obj::Obj, e: &Expr) -> Option<EncodedTerm> {
    let f = lean_obj::closure::Closure::from_obj(seg.encode().clone());
    let r = lean_types::Option::<EncodedTerm>::from_obj(
        f.apply2(encode_arg.clone(), e.clone().into_obj()),
    );
    r.get().cloned()
}

/// `BvSortInfo.segmentOf? info e`: the segment of `e`'s head symbol.
pub fn segment_of(info: &BvSortInfo, e: &Expr) -> Option<Segment> {
    use slean_rt::containers::HashMapExt as _;
    let idx = info
        .segment_idx()
        .get(&crate::data::vocab::expr::get_app_fn(e))?
        .to_u64()?;
    info.segments().get(idx as usize).cloned()
}

/// `BvSortInfo.mkMemProof info e`: `e ∈ info.elemList` (a panic when `e` is in no segment).
pub fn mk_mem_proof(info: &BvSortInfo, e: &Expr) -> Expr {
    match segment_of(info, e) {
        Some(seg) => segment_lift_mem(&seg, e, &segment_mk_mem(&seg, e)),
        None => {
            let body = format!(
                "{} is not in a segment of the EPR sort {}",
                lean_types::externs::lean::expr::dbg_to_string(e).as_str(),
                lean_types::externs::lean::expr::dbg_to_string(info.to_bv_universe().r#type())
                    .as_str()
            );
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Lean.Meta.Tactic.BVDecide.EPR.Basic"),
                &lean_obj::LString::new("Lean.Meta.Tactic.BVDecide.EPR.BvSortInfo.mkMemProof"),
                lean_obj::Nat::small(363),
                lean_obj::Nat::small(12),
                &lean_obj::LString::new(&body),
            );
            crate::sym::sym_m::lean_panic(msg.as_str());
            default_expr()
        }
    }
}

/// `BvSortInfo.mkIdxProof? info e`: `(idx, h)` with `h : info.elemList[idx]? = some e`, when `e`'s
/// segment supports index proofs.
pub fn mk_idx_proof(info: &BvSortInfo, e: &Expr) -> Option<(Nat, Expr)> {
    let seg = segment_of(info, e)?;
    let (idx, proof) = segment_mk_idx(&seg, e)?;
    Some(segment_lift_idx(&seg, &idx, e, &proof))
}

/// `BvSortInfo.encode? info encodeArg e`: `e`'s encoding by its segment.
pub fn sort_encode(info: &BvSortInfo, encode_arg: &lean_obj::Obj, e: &Expr) -> Option<EncodedTerm> {
    segment_encode(&segment_of(info, e)?, encode_arg, e)
}

/// `{}` of `IntroducedElements`.
pub fn introduced_empty() -> IntroducedElements {
    <IntroducedElements as lean_types::derive::Inhabited>::default_value()
}

/// `IntroducedElements.insert elems elem`: `elem` appended unless its encoding is in already.
pub fn introduced_insert(elems: IntroducedElements, elem: IntroducedElement) -> IntroducedElements {
    use slean_rt::containers::HashMapExt as _;
    if elems.index().contains(elem.bv()) {
        return elems;
    }
    let size = Nat::from_u64(elems.elems().len() as u64);
    let index = elems.index().clone().insert(elem.bv().clone(), size);
    let list = elems.elems().clone().push(elem);
    IntroducedElements::mk(list, index)
}

/// `IntroducedElements.contains elems elem`.
pub fn introduced_contains(elems: &IntroducedElements, elem: &IntroducedElement) -> bool {
    use slean_rt::containers::HashMapExt as _;
    elems.index().contains(elem.bv())
}

/// `IntroducedElements.get? elems bv`.
pub fn introduced_get(elems: &IntroducedElements, bv: &Expr) -> Option<IntroducedElement> {
    use slean_rt::containers::HashMapExt as _;
    let i = elems.index().get(bv)?.to_u64()? as usize;
    Some(match elems.elems().get(i) {
        Some(e) => e.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            <IntroducedElement as lean_types::derive::Inhabited>::default_value()
        }
    })
}

/// `introduced.alter sort fun elems => some ((elems.getD {}).insert elem)`.
pub fn introduce(
    introduced: lean_types::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements>,
    sort: &SortId,
    elem: IntroducedElement,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements> {
    use slean_rt::containers::HashMapExt as _;
    let cur = introduced
        .get(sort)
        .cloned()
        .unwrap_or_else(introduced_empty);
    introduced.insert(sort.clone(), introduced_insert(cur, elem))
}

/// `isIntroduced introduced sort bv`: whether `bv` encodes an introduced element of `sort`.
pub fn is_introduced(
    introduced: &lean_types::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements>,
    sort: &SortId,
    bv: &Expr,
) -> bool {
    use slean_rt::containers::HashMapExt as _;
    introduced
        .get(sort)
        .is_some_and(|elems| elems.index().contains(bv))
}

/// `displayIntroduced introduced sort bv`: the element `bv` encodes, for traces (`bv` itself when
/// it is not introduced).
pub fn display_introduced(
    introduced: &lean_types::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements>,
    sort: &SortId,
    bv: &Expr,
) -> Expr {
    use slean_rt::containers::HashMapExt as _;
    match introduced
        .get(sort)
        .and_then(|elems| introduced_get(elems, bv))
    {
        Some(elem) => elem.display().clone(),
        None => bv.clone(),
    }
}

/// `IntroductionTemplate.instantiate template args`: the element an instance of the fact with
/// `args` introduces.
pub fn template_instantiate(
    s: &mut SymM<'_>,
    template: &IntroductionTemplate,
    args: &[IntroducedElement],
) -> Res<IntroducedElement> {
    let bvs: Vec<Expr> = args.iter().map(|a| a.bv().clone()).collect();
    let bv = crate::sym::sym_m::share_common(
        s,
        crate::data::vocab::expr2::beta(template.bv().clone(), LArray::from_vec(bvs.clone())),
    )?;
    let mut proof_args = bvs;
    proof_args.extend(args.iter().map(|a| a.image_proof().clone()));
    let image_proof = crate::data::vocab::expr2::beta(
        template.image_proof().clone(),
        LArray::from_vec(proof_args),
    );
    Ok(IntroducedElement::mk(bv.clone(), image_proof, bv))
}

/// `BvQuantifiedFact.instantiateBody fact args`: the fact's body under its quantifiers and their
/// `InImage` guards, instantiated with `args`.
pub fn instantiate_body(fact: &BvQuantifiedFact, args: &[Expr]) -> Expr {
    let n = Nat::from_u64(fact.to_quantified_fact().bound_sorts().len() as u64);
    let ty = crate::data::vocab::expr::get_forall_body_max_depth(
        n.clone(),
        fact.to_quantified_fact().hyp().r#type(),
    );
    let ty = crate::meta::imports::instantiate_rev_range_slice(&ty, 0, args.len(), args);
    let body = crate::data::vocab::expr::get_forall_body_max_depth(n, &ty);
    if crate::data::vocab::expr::has_loose_bvars(&body) {
        crate::sym::sym_m::lean_panic(
            "PANIC at Lean.Meta.Tactic.BVDecide.EPR.BvQuantifiedFact.instantiateBody Lean.Meta.Tactic.BVDecide.EPR.Basic:529:2: assertion violation: !body.hasLooseBVars\n  ",
        );
        return default_expr();
    }
    body
}

// ----- shared helpers of the EPR ports

/// `m[k]!` on a Lean hash map (the panic and `default` when `k` is missing).
pub fn get_bang<K: slean_rt::containers::Key, V: lean_obj::Value + Clone>(
    m: &lean_types::lean_std::data::hash_map::basic::HashMap<K, V>,
    k: &K,
    default: impl FnOnce() -> V,
) -> V {
    use slean_rt::containers::HashMapExt as _;
    match m.get(k) {
        Some(v) => v.clone(),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
            );
            default()
        }
    }
}

/// `m.filter keep` on a Lean hash map: the entries `keep` rejects erased, the others staying in
/// their buckets and order (`Raw.filter` filters each bucket in place).
pub fn hash_map_filter<K: slean_rt::containers::Key + Clone, V: lean_obj::Value>(
    m: lean_types::lean_std::data::hash_map::basic::HashMap<K, V>,
    keep: impl Fn(&K, &V) -> bool,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<K, V> {
    use slean_rt::containers::HashMapExt as _;
    let dropped: Vec<K> = m.fold(Vec::new(), |mut v, k, x| {
        if !keep(k, x) {
            v.push(k.clone());
        }
        v
    });
    dropped.iter().fold(m, |m, k| m.erase(k))
}

/// The entries of a Lean hash map in its iteration order (`for (k, v) in m`).
pub fn entries<K: slean_rt::containers::Key + Clone, V: lean_obj::Value + Clone>(
    m: &lean_types::lean_std::data::hash_map::basic::HashMap<K, V>,
) -> Vec<(K, V)> {
    use slean_rt::containers::HashMapExt as _;
    m.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    })
}

/// A `Nat`'s message (`toMessageData n`).
pub fn nat_msg(n: &Nat) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// A message's `(a, b)` (`ToMessageData (α × β)`: `.paren (a ++ "," ++ Format.line ++ b)`).
pub fn msg_pair(
    a: crate::core::rt::message::MessageData,
    b: crate::core::rt::message::MessageData,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::MessageData;
    crate::data::vocab::message::message_paren(MessageData::compose(
        MessageData::compose(
            MessageData::compose(a, crate::core::rt::message::of_str(",")),
            crate::core::rt::message::of_format(
                lean_types::init::data::format::basic::Format::line(),
            ),
        ),
        b,
    ))
}

/// A message's list `[a, b, …]` (`ToMessageData (Array α)`, through the list).
pub fn msg_list(
    items: Vec<crate::core::rt::message::MessageData>,
) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_list(lean_types::List::from_vec(items))
}

/// A sort's message in traces and errors: `(s.idx, sortInfo[s]!.type)`.
pub fn sort_msg(
    sort_info: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::lean::meta::tactic::bv_decide::epr::basic::SortId,
        SortInfo,
    >,
    s: &lean_types::lean::meta::tactic::bv_decide::epr::basic::SortId,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::ToMessageData as _;
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::SortIdApi as _;
    let ty = get_bang(sort_info, s, || {
        <SortInfo as lean_types::derive::Inhabited>::default_value()
    })
    .r#type()
    .clone();
    msg_pair(nat_msg(s.idx()), ty.to_message_data())
}

// ----- `SymM` lifts of the telescopes (`map2MetaM`): the binders opened in `MetaM`, then the
// continuation run in `SymM` under the local context they leave.

/// `k` under the local context and instances `lctx`/`insts`.
fn with_meta_context<R>(
    s: &mut SymM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    k: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    let meta_ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(lctx)
        .with_local_instances(insts);
    s.with_inner(|meta| meta.rebind(&meta_ctx), k)
}

/// `forallBoundedTelescope type maxFVars? k` at `SymM`.
pub fn sym_forall_bounded_telescope<R>(
    s: &mut SymM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: impl FnOnce(&mut SymM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    let (xs, body, lctx, insts) = s.inner_mut().forall_telescope_reducing_aux(
        ty,
        max_fvars,
        false,
        false,
        |mm, xs, body| {
            Ok((
                xs.to_vec(),
                body,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        },
    )?;
    with_meta_context(s, lctx, insts, |s| k(s, &xs, body))
}

/// `default`: the exception a failed `assert!` in a monadic definition throws (`panic!` returns
/// the monad's `Inhabited` value).
pub fn default_exception() -> lean_types::lean::exception::Exception {
    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone()
}

/// `withLocalDecl n bi type k` at `SymM`.
pub fn sym_with_local_decl<R>(
    s: &mut SymM<'_>,
    n: Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut SymM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    let (x, lctx, insts) = s.inner_mut().with_local_decl(n, bi, ty, |mm, x| {
        Ok((
            x,
            mm.ctx().lctx().clone(),
            mm.ctx().local_instances().clone(),
        ))
    })?;
    with_meta_context(s, lctx, insts, |s| k(s, x))
}

/// `withExistingLocalDecls decls k` at `SymM`.
pub fn sym_with_existing_local_decls<R>(
    s: &mut SymM<'_>,
    decls: &[lean_types::lean::local_context::LocalDecl],
    k: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::ContextApi;
    let (lctx, insts) = s.inner_mut().with_existing_local_decls(decls, |mm| {
        Ok((mm.ctx().lctx().clone(), mm.ctx().local_instances().clone()))
    })?;
    with_meta_context(s, lctx, insts, k)
}

/// `withLocalDeclsDND decls k` at `SymM`: the declarations (default binder info) opened one
/// after the other.
pub fn sym_with_local_decls_dnd<R>(
    s: &mut SymM<'_>,
    decls: &[(Name, Expr)],
    k: impl FnOnce(&mut SymM<'_>, &[Expr]) -> Res<R>,
) -> Res<R> {
    type Opened = (
        Vec<Expr>,
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    );
    fn open(
        mm: &mut lean_types::monad::MetaM<'_>,
        decls: &[(Name, Expr)],
        acc: Vec<Expr>,
    ) -> Res<Opened> {
        use crate::meta::basic::MetaOps;
        use lean_types::lean::meta::basic::ContextApi;
        if acc.len() < decls.len() {
            let (n, ty) = decls[acc.len()].clone();
            mm.with_local_decl(
                n,
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                move |mm, x| {
                    let mut acc = acc;
                    acc.push(x);
                    open(mm, decls, acc)
                },
            )
        } else {
            Ok((
                acc,
                mm.ctx().lctx().clone(),
                mm.ctx().local_instances().clone(),
            ))
        }
    }
    let (xs, lctx, insts) = open(s.inner_mut(), decls, Vec::new())?;
    with_meta_context(s, lctx, insts, |s| k(s, &xs))
}
