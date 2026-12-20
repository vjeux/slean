//! Port of Lean v4.37.0's `src/Lean/Meta/LazyDiscrTree.lean` (Copyright Lean FRO, Apache 2.0)
//! on SAFETY.md's safe API, first part: the keys (`Key.hash`), the cloned key computation of
//! `DiscrTree` (`MatchClone.*`) and the paths of patterns and targets (`pushArgs`, `rootKey`,
//! `buildPath`, `patternPath`, `targetPath`). The tries, the match loop and the import-time
//! construction stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::discr_tree::main as dt;
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::meta::basic::ParamInfo;
use lean_types::lean::meta::lazy_discr_tree::{Key, KeyView};
use slean_leanobj::statics::mix_hash;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_NAT = "Nat";
}

fn nat_hash(n: &Nat) -> u64 {
    slean_rt::containers::Key::key_hash(n)
}

/// `Key.hash k`.
pub fn key_hash(k: &Key) -> u64 {
    match k.view() {
        KeyView::Const { a0, a1 } => mix_hash(
            5237,
            mix_hash(slean_rt::containers::Key::key_hash(a0), nat_hash(a1)),
        ),
        // `FVarId`'s derived `Hashable`: `mixHash 0 (hash name)`.
        KeyView::Fvar { a0, a1 } => mix_hash(
            3541,
            mix_hash(
                mix_hash(0, slean_rt::containers::Key::key_hash(a0.name())),
                nat_hash(a1),
            ),
        ),
        KeyView::Lit { a0 } => mix_hash(1879, literal_hash(a0)),
        KeyView::Star => 7883,
        KeyView::Other => 2411,
        KeyView::Arrow => 17,
        KeyView::Proj { a0, a1, a2 } => mix_hash(
            nat_hash(a2),
            mix_hash(slean_rt::containers::Key::key_hash(a0), nat_hash(a1)),
        ),
        KeyView::_Phantom(..) => unreachable!(),
    }
}

/// `Literal.hash v`.
fn literal_hash(v: &Literal) -> u64 {
    match v.view() {
        lean_types::lean::expr::LiteralView::NatVal { val } => nat_hash(val),
        lean_types::lean::expr::LiteralView::StrVal { val } => {
            slean_leanobj::statics::string_hash(val.as_str().as_bytes())
        }
        lean_types::lean::expr::LiteralView::ByteArrayVal { val } => {
            let ba = lean_obj::LByteArray::from_obj(val.obj().clone());
            slean_leanobj::statics::string_hash(ba.as_slice())
        }
    }
}

/// `MatchClone.isNatOffset fName e` (`shouldAddAsStar`).
pub fn is_nat_offset(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
    dt::is_offset(m, f_name, e)
}

/// `MatchClone.elimLooseBVarsByBeta e`.
pub fn elim_loose_bvars_by_beta(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    use crate::meta::transform::Step;
    let mut pre = |_: &mut crate::core::rt::core_m::CoreM<'_>,
                   e: &Expr|
     -> crate::core::rt::core_m::CoreResult<Step> {
        if !crate::data::vocab::expr::has_loose_bvars(e) {
            Ok(Step::Done(e.clone()))
        } else if crate::data::vocab::expr2::is_head_beta_target(e, false) {
            Ok(Step::Visit(crate::data::vocab::expr2::head_beta(e.clone())))
        } else {
            Ok(Step::Continue(None))
        }
    };
    crate::meta::transform::core_transform(
        m.core_mut(),
        e,
        &mut pre,
        &mut crate::meta::transform::core_continue,
    )
}

const REDUCIBILITY_REDUCIBLE: u8 = 0;

/// `MatchClone.getKeyArgs e isMatch root`.
pub fn get_key_args(m: &mut MetaM<'_>, e: Expr, is_match: bool, root: bool) -> R<(Key, Vec<Expr>)> {
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
    let e = dt::reduce_dt(m, e, root)?;
    if !root {
        if let Some(v) = dt::to_nat_lit(&e) {
            return Ok((Key::lit(v), Vec::new()));
        }
    }
    let f = e.get_app_fn().clone();
    match f.view() {
        ExprView::Lit { a0 } => Ok((Key::lit(a0.clone()), Vec::new())),
        ExprView::Const { decl_name: c, .. } => {
            if m.config().is_def_eq_stuck_ex() && e.has_expr_mvar() {
                let env = m.env();
                if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                    env.clone(),
                    c.clone(),
                ) as u8)
                    == REDUCIBILITY_REDUCIBLE
                {
                    crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                } else if let Some(info) =
                    crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(
                        env.clone(),
                        &e,
                    )
                    .get()
                {
                    let args = e.get_app_args();
                    let start =
                        crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(info)
                            .to_u64()
                            .unwrap_or(u64::MAX) as usize;
                    let num = info.num_discrs().to_u64().unwrap_or(u64::MAX) as usize;
                    for arg in args.iter().skip(start).take(num) {
                        if arg.has_expr_mvar() {
                            crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                        }
                    }
                } else if crate::env::monad_env::is_rec_core(env, c.clone()) {
                    crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                }
            }
            let nargs = e.get_app_num_args();
            Ok((
                Key::r#const(c.clone(), Nat::small(nargs)),
                dt::app_rev_args(&e),
            ))
        }
        ExprView::Fvar { fvar_id } => {
            let nargs = e.get_app_num_args();
            Ok((
                Key::fvar(fvar_id.clone(), Nat::small(nargs)),
                dt::app_rev_args(&e),
            ))
        }
        ExprView::Mvar { mvar_id } => {
            if is_match {
                Ok((Key::other(), Vec::new()))
            } else if m.config().is_def_eq_stuck_ex() {
                Ok((Key::star(), Vec::new()))
            } else if crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
                m,
                mvar_id.clone(),
            )? {
                Ok((Key::other(), Vec::new()))
            } else {
                Ok((Key::star(), Vec::new()))
            }
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let nargs = e.get_app_num_args();
            let mut args = vec![r#struct.clone()];
            args.extend(dt::app_rev_args(&e));
            Ok((
                Key::proj(type_name.clone(), idx.clone(), Nat::small(nargs)),
                args,
            ))
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            let b = if crate::data::vocab::expr::has_loose_bvars(&b) {
                elim_loose_bvars_by_beta(m, &b)?
            } else {
                b
            };
            if crate::data::vocab::expr::has_loose_bvars(&b) {
                Ok((Key::other(), Vec::new()))
            } else {
                Ok((Key::arrow(), vec![d, b]))
            }
        }
        _ => Ok((Key::other(), Vec::new())),
    }
}

/// `pushArgs root todo e`.
pub fn push_args(
    m: &mut MetaM<'_>,
    root: bool,
    mut todo: Vec<Expr>,
    e: Expr,
) -> R<(Key, Vec<Expr>)> {
    if crate::meta::discr_tree::basic::has_noindex_annotation(&e) {
        return Ok((Key::star(), todo));
    }
    let e = dt::reduce_dt(m, e, root)?;
    let f = e.get_app_fn().clone();
    let push =
        |m: &mut MetaM<'_>, k: Key, nargs: usize, mut todo: Vec<Expr>| -> R<(Key, Vec<Expr>)> {
            let info = crate::meta::fun_info::get_fun_info(m, &f, Some(Nat::small(nargs)))?;
            let infos: LArray<ParamInfo> = info.param_info().clone();
            dt::push_args_aux(m, &infos, nargs.saturating_sub(1), &e, &mut todo)?;
            Ok((k, todo))
        };
    match f.view() {
        ExprView::Lit { a0 } => Ok((Key::lit(a0.clone()), todo)),
        ExprView::Const { decl_name: c, .. } => {
            let c = c.clone();
            if !root {
                if let Some(v) = dt::to_nat_lit(&e) {
                    return Ok((Key::lit(v), todo));
                }
                if is_nat_offset(m, &c, &e)? {
                    return Ok((Key::star(), todo));
                }
            }
            let nargs = e.get_app_num_args();
            push(m, Key::r#const(c, Nat::small(nargs)), nargs, todo)
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (s, i, a) = (type_name.clone(), idx.clone(), r#struct.clone());
            let a = if crate::env::class::is_class(m.env(), &s) {
                crate::meta::discr_tree::basic::mk_noindex_annotation(a)
            } else {
                a
            };
            let nargs = e.get_app_num_args();
            todo.push(a);
            push(m, Key::proj(s, i, Nat::small(nargs)), nargs, todo)
        }
        ExprView::Fvar { .. } => Ok((Key::star(), todo)),
        ExprView::Mvar { mvar_id } => {
            if *mvar_id == dt::tmp_mvar_id() {
                Ok((Key::star(), todo))
            } else {
                crate::meta::imports::throw_error_meta(m, crate::m!("failed"))
            }
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            let b = if crate::data::vocab::expr::has_loose_bvars(&b) {
                elim_loose_bvars_by_beta(m, &b)?
            } else {
                b
            };
            if crate::data::vocab::expr::has_loose_bvars(&b) {
                Ok((Key::other(), todo))
            } else {
                todo.push(d);
                todo.push(b);
                Ok((Key::arrow(), todo))
            }
        }
        _ => Ok((Key::other(), todo)),
    }
}

/// `buildPath op root todo keys`.
fn build_path(
    m: &mut MetaM<'_>,
    op: &dyn Fn(&mut MetaM<'_>, bool, Vec<Expr>, Expr) -> R<(Key, Vec<Expr>)>,
    mut root: bool,
    mut todo: Vec<Expr>,
    mut keys: Vec<Key>,
) -> R<Vec<Key>> {
    while let Some(e) = todo.pop() {
        let (k, t) = op(m, root, todo, e)?;
        todo = t;
        keys.push(k);
        root = false;
    }
    Ok(keys)
}

/// `patternPath e`.
pub fn pattern_path(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<Key>> {
    build_path(
        m,
        &|m, root, todo, e| push_args(m, root, todo, e),
        true,
        vec![e.clone()],
        Vec::new(),
    )
}

/// `targetPath e`.
pub fn target_path(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<Key>> {
    build_path(
        m,
        &|m, root, mut todo, e| {
            let (k, args) = get_key_args(m, e, true, root)?;
            todo.extend(args);
            Ok((k, todo))
        },
        true,
        vec![e.clone()],
        Vec::new(),
    )
}

// ---------------------------------------------------------------------------------------------
// Match results, pre-trees, initial entries

#[allow(unused_imports)]
use lean_types::lean::meta::lazy_discr_tree::{
    InitEntry, InitEntryApi as _, LazyDiscrTree, LazyDiscrTreeApi as _, MatchResult,
    MatchResultApi as _, PreDiscrTree, PreDiscrTreeApi as _, Trie, TrieApi as _,
};
use slean_rt::containers::hash_map::raw as hraw;
use slean_rt::containers::key::KeyOps;

/// `Key`'s `Hashable` (`Key.hash`) and derived `BEq`.
struct KeyOpsImpl;

impl KeyOps for KeyOpsImpl {
    fn hash(&self, k: &Obj) -> u64 {
        key_hash(Key::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        ::lean_types::lean::meta::lazy_discr_tree::lean_meta_lazy_discr_tree_inst_beq_key_beq::<
            crate::data::derive_rt::Rt,
        >(Key::cast_ref(a), Key::cast_ref(b))
    }
}

/// `MatchResult.push r score e`.
pub fn match_result_push(r: MatchResult<Obj>, score: usize, e: LArray<Obj>) -> MatchResult<Obj> {
    if e.is_empty() {
        return r;
    }
    let mut elts: Vec<LArray<LArray<Obj>>> = r.elts().iter().cloned().collect();
    if score < elts.len() {
        let slot = elts[score].clone().push(e);
        elts[score] = slot;
    } else {
        while elts.len() < score {
            elts.push(LArray::new());
        }
        elts.push(LArray::from_vec(vec![e]));
    }
    MatchResult::mk(LArray::from_vec(elts))
}

/// `MatchResult.size mr`.
pub fn match_result_size(mr: &MatchResult<Obj>) -> usize {
    mr.elts()
        .iter()
        .fold(0, |i, a| a.iter().fold(i, |n, a| n + a.len()))
}

/// `MatchResult.appendResultsAux mr a f`: the best scores first.
pub fn append_results_aux(
    mr: &MatchResult<Obj>,
    a: LArray<Obj>,
    f: &dyn Fn(usize, &Obj) -> Obj,
) -> LArray<Obj> {
    let aa: Vec<LArray<LArray<Obj>>> = mr.elts().iter().cloned().collect();
    let n = aa.len();
    let mut r: Vec<Obj> = a.iter().cloned().collect();
    for i in 0..n {
        let j = n - 1 - i;
        for x in aa[j].iter() {
            r.extend(x.iter().map(|v| f(j, v)));
        }
    }
    LArray::from_vec(r)
}

type Roots = lean_types::lean_std::data::hash_map::basic::HashMap<Key, Nat>;

fn roots_get(roots: &Roots, k: &Key) -> Option<usize> {
    hraw::find_entry(&KeyOpsImpl, roots.as_obj(), k.as_obj())
        .map(|(_, v)| Nat::cast_ref(v).to_u64().unwrap_or(u64::MAX) as usize)
}

fn roots_insert(roots: Roots, k: Key, v: usize) -> Roots {
    Roots::from_obj(hraw::insert(
        &KeyOpsImpl,
        roots.into_obj(),
        k.into_obj(),
        Nat::small(v).into_obj(),
        true,
    ))
}

/// `PreDiscrTree.modifyAt d k f`.
pub fn pre_modify_at(
    d: PreDiscrTree<Obj>,
    k: Key,
    f: &dyn Fn(LArray<Obj>) -> LArray<Obj>,
) -> PreDiscrTree<Obj> {
    // `let { roots, tries } := d`: the fields moved out of the tree, so that an exclusive tree is
    // updated in place as compiled Lean does (a copy of the arrays per entry made building a
    // tree quadratic).
    let mut o = d.into_obj();
    let (roots, mut tries) = {
        let mut c = o.make_mut().expect("PreDiscrTree: a constructor");
        (
            Roots::from_obj(c.take(0)),
            LArray::<LArray<Obj>>::from_obj(c.take(1)),
        )
    };
    drop(o);
    match roots_get(&roots, &k) {
        None => {
            let n = tries.len();
            let roots = roots_insert(roots, k, n);
            tries.make_mut().push(f(LArray::new()));
            PreDiscrTree::mk(roots, tries)
        }
        Some(i) => {
            // `tries.modify i f`: the element taken out first, so `f` may update it in place.
            if i < tries.len() {
                let mut a = tries.make_mut();
                let t = a.take(i);
                a.set(i, f(t));
            }
            PreDiscrTree::mk(roots, tries)
        }
    }
}

/// `PreDiscrTree.push d k e`.
pub fn pre_push(d: PreDiscrTree<Obj>, k: Key, e: Obj) -> PreDiscrTree<Obj> {
    pre_modify_at(d, k, &|a| a.push(e.clone()))
}

/// `PreDiscrTree.toLazy d`.
pub fn pre_to_lazy(d: &PreDiscrTree<Obj>) -> LazyDiscrTree<Obj> {
    let roots0 = d.roots().clone();
    let roots = hraw::fold(roots0.as_obj(), roots0.clone(), |m, k, n| {
        let n = Nat::cast_ref(n).to_u64().unwrap_or(u64::MAX) as usize;
        roots_insert(m, Key::cast_ref(k).clone(), n + 1)
    });
    let mut tries: Vec<Trie<Obj>> = vec![::lean_obj::retype(
        crate::meta::lazy_discr_tree::derived::lean_meta_lazy_discr_tree_inst_inhabited_trie_default(),
    )];
    for pending in d.tries().iter() {
        tries.push(Trie::mk(
            LArray::new(),
            Nat::small(0),
            Value::from_obj(hraw::empty(8)),
            pending.clone(),
        ));
    }
    LazyDiscrTree::mk(LArray::from_vec(tries), roots)
}

/// `PreDiscrTree.append x y`.
pub fn pre_append(x: PreDiscrTree<Obj>, y: PreDiscrTree<Obj>) -> PreDiscrTree<Obj> {
    let xs = hraw::size(x.roots().as_obj());
    let ys = hraw::size(y.roots().as_obj());
    // `(x, y, f)`: the larger tree receives; `f` keeps `x`'s entries first.
    let (big, small, small_first) = if xs >= ys {
        (x, y, false)
    } else {
        (y, x, true)
    };
    let ya: Vec<LArray<Obj>> = small.tries().iter().cloned().collect();
    let yk = small.roots().clone();
    hraw::fold(yk.as_obj(), big, |d, k, yi| {
        let yi = Nat::cast_ref(yi).to_u64().unwrap_or(u64::MAX) as usize;
        let ys = ya.get(yi).cloned().unwrap_or_else(LArray::new);
        pre_modify_at(d, Key::cast_ref(k).clone(), &|xs: LArray<Obj>| {
            if small_first {
                // `fun x y => x ++ y` applied as `f ya[yi]! d[k]`: the small tree's array, shared,
                // receives (copied, as Lean's `++` copies it).
                let mut v: Vec<Obj> = ys.iter().cloned().collect();
                v.extend(xs.iter().cloned());
                LArray::from_vec(v)
            } else {
                // `fun y x => x ++ y`: the big tree's array receives, in place when exclusive (it
                // was taken out of its tree), as Lean's `Array.append` pushes.
                let mut xs = xs;
                for y in ys.iter() {
                    xs = xs.push(y.clone());
                }
                xs
            }
        })
    })
}

fn lazy_entry(todo: Vec<Expr>, lctx: Obj, value: Obj) -> Obj {
    lean_types::Prod::new(LArray::from_vec(todo), lean_types::Prod::new(lctx, value)).into_obj()
}

/// `InitEntry.fromExpr expr value`.
pub fn init_entry_from_expr(m: &mut MetaM<'_>, expr: &Expr, value: Obj) -> R<InitEntry<Obj>> {
    let lctx = m.lctx().clone();
    let linst = m.local_instances().clone();
    let pair = lean_types::Prod::new(lctx, linst).into_obj();
    let (key, todo) = push_args(m, true, Vec::with_capacity(8), expr.clone())?;
    Ok(InitEntry::mk(key, lazy_entry(todo, pair, value)))
}

/// `InitEntry.mkSubEntry e idx value`.
pub fn init_entry_mk_sub_entry(
    m: &mut MetaM<'_>,
    e: &InitEntry<Obj>,
    idx: usize,
    value: Obj,
) -> R<InitEntry<Obj>> {
    let entry: lean_types::Prod<LArray<Expr>, lean_types::Prod<Obj, Obj>> =
        Value::from_obj(e.entry().clone());
    let todo = entry.fst();
    let lctx = entry.snd().fst().clone();
    let sub = todo.get(idx).cloned().unwrap_or_else(|| {
        lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Expr::bvar(Nat::small(0))),
            lean_obj::LString::new("Error: index out of bounds"),
        )
    });
    let (key, todo) = push_args(m, true, Vec::with_capacity(8), sub)?;
    Ok(InitEntry::mk(key, lazy_entry(todo, lctx, value)))
}

/// `isAccessiblePrivateName env declName`.
fn is_accessible_private_name(env: &Environment, decl_name: &Name) -> bool {
    use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
    use lean_types::lean::setup::ImportApi as _;
    if !crate::core::private_name::is_private_name(decl_name) {
        return false;
    }
    match crate::env::environment::get_module_idx_for_q(env, decl_name).get() {
        Some(idx) => {
            let header = crate::env::environment::header(env);
            let i = idx.to_u64().unwrap_or(u64::MAX) as usize;
            header.is_module()
                && header
                    .modules()
                    .get(i)
                    .is_some_and(|imp| imp.to_import().import_all())
        }
        None => true,
    }
}

/// `blacklistInsertion env declName`.
pub fn blacklist_insertion(env: &Environment, decl_name: &Name) -> bool {
    !crate::meta::completion_name::allow_completion(env, decl_name)
        || *decl_name == *N_SORRY_AX.get()
        || (crate::data::data::name::is_internal_detail(decl_name.clone())
            && !is_accessible_private_name(env, decl_name))
        || matches!(decl_name.view(), NameView::Str { str: s, .. } if s.as_str() == "inj")
        || matches!(decl_name.view(), NameView::Str { str: s, .. } if s.as_str() == "noConfusionType")
}

crate::static_name! {
    N_SORRY_AX = "sorryAx";
}

// ---------------------------------------------------------------------------------------------
// The match monad (`MatchM α := StateRefT (Array (Trie α)) MetaM`), as a Rust state

type Children = Roots;
type Entry = lean_types::Prod<
    LArray<Expr>,
    lean_types::Prod<lean_types::Prod<LocalContext, LArray<LocalInstance>>, Obj>,
>;

/// The tries, written copy-on-write as `Array.set!` does: a read-only match copies nothing, and
/// the first write to a shared array copies it once.
struct Tries {
    tries: LArray<Trie<Obj>>,
}

fn empty_children() -> Children {
    Value::from_obj(hraw::empty(8))
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn index_oob() -> ! {
    // `xs[i]!` out of bounds panics and returns the default; every caller indexes valid tries.
    unreachable!("LazyDiscrTree: trie index out of bounds")
}

impl Tries {
    fn get(&self, c: usize) -> &Trie<Obj> {
        self.tries.get(c).unwrap_or_else(|| index_oob())
    }
    fn set(&mut self, c: usize, v: Trie<Obj>) {
        if c < self.tries.len() {
            let a = std::mem::replace(&mut self.tries, LArray::new());
            self.tries = a.set(c, v);
        }
    }
    /// `newTrie e`.
    fn new_trie(&mut self, e: Obj) -> usize {
        let sz = self.tries.len();
        let a = std::mem::replace(&mut self.tries, LArray::new());
        self.tries = a.push(Trie::mk(
            LArray::new(),
            Nat::small(0),
            empty_children(),
            LArray::from_vec(vec![e]),
        ));
        sz
    }
    /// `addLazyEntryToTrie i e`: `modify i (fun t => { t with pending := t.pending.push e })`, in
    /// place as Lean's is. The trie is taken out of its slot and its pending array out of the trie,
    /// so both are exclusive when pushed to; a copy of the trie held its arrays shared, and every
    /// push copied the whole array (quadratic for a node collecting many entries: `exact?`'s first
    /// matching over Mathlib).
    fn add_lazy_entry(&mut self, i: usize, e: Obj) {
        if i >= self.tries.len() {
            return;
        }
        let t = self.tries.make_mut().take(i);
        let pending = t.pending().clone();
        let t = t.with_pending(LArray::new());
        let t = t.with_pending(pending.push(e));
        self.tries.make_mut().set(i, t);
    }
}

/// `evalLazyEntry p entry`.
fn eval_lazy_entry(
    m: &mut MetaM<'_>,
    st: &mut Tries,
    p: (Vec<Obj>, usize, Children),
    entry: &Obj,
) -> R<(Vec<Obj>, usize, Children)> {
    let (mut values, star_idx, children) = p;
    let entry: Entry = Value::from_obj(entry.clone());
    let todo: Vec<Expr> = entry.fst().iter().cloned().collect();
    let lctx = entry.snd().fst().clone();
    let v = entry.snd().snd().clone();
    if todo.is_empty() {
        values.push(v);
        return Ok((values, star_idx, children));
    }
    let mut todo = todo;
    let e = todo.pop().expect("not empty");
    let (k, todo) = m.with_local_context(lctx.fst().clone(), lctx.snd().clone(), |m| {
        push_args(m, false, todo, e)
    })?;
    let new_entry =
        lean_types::Prod::new(LArray::from_vec(todo), lean_types::Prod::new(lctx, v)).into_obj();
    if ::lean_types::lean::meta::lazy_discr_tree::lean_meta_lazy_discr_tree_inst_beq_key_beq::<
        crate::data::derive_rt::Rt,
    >(&k, &Key::star())
    {
        if star_idx == 0 {
            let star_idx = st.new_trie(new_entry);
            Ok((values, star_idx, children))
        } else {
            st.add_lazy_entry(star_idx, new_entry);
            Ok((values, star_idx, children))
        }
    } else {
        match roots_get(&children, &k) {
            None => {
                let idx = st.new_trie(new_entry);
                Ok((values, star_idx, roots_insert(children, k, idx)))
            }
            Some(idx) => {
                st.add_lazy_entry(idx, new_entry);
                Ok((values, star_idx, children))
            }
        }
    }
}

/// `evalNode c`.
fn eval_node(m: &mut MetaM<'_>, st: &mut Tries, c: usize) -> R<(LArray<Obj>, usize, Children)> {
    let t = st.get(c).clone();
    let (vs, star, cs, pending) = (
        t.values().clone(),
        nat_usize(t.star()),
        t.children().clone(),
        t.pending().clone(),
    );
    if pending.is_empty() {
        return Ok((vs, star, cs));
    }
    st.set(
        c,
        ::lean_obj::retype(crate::meta::lazy_discr_tree::derived::lean_meta_lazy_discr_tree_inst_inhabited_trie_default()),
    );
    // Lean's trie is released here (its slot reset): its arrays and children map are then this
    // evaluation's alone, and the inserts below update them in place.
    drop(t);
    let mut p = (vs.iter().cloned().collect::<Vec<Obj>>(), star, cs);
    for e in pending.iter() {
        p = eval_lazy_entry(m, st, p, e)?;
    }
    let (vs, star, cs) = p;
    let vs = LArray::from_vec(vs);
    st.set(
        c,
        Trie::mk(vs.clone(), Nat::small(star), cs.clone(), LArray::new()),
    );
    Ok((vs, star, cs))
}

/// `runMatch d m`: `m` under `withReducible`, on the tree's tries.
fn run_match<T>(
    m: &mut MetaM<'_>,
    d: &LazyDiscrTree<Obj>,
    f: impl FnOnce(&mut MetaM<'_>, &mut Tries) -> R<T>,
) -> R<(T, LazyDiscrTree<Obj>)> {
    let mut st = Tries {
        tries: d.tries().clone(),
    };
    let r = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Reducible,
        |m| f(m, &mut st),
    )?;
    Ok((r, LazyDiscrTree::mk(st.tries, d.roots().clone())))
}

/// `dropKeyAux next rest`.
fn drop_key_aux(m: &mut MetaM<'_>, st: &mut Tries, mut next: usize, rest: &[Key]) -> R<()> {
    let mut rest = rest;
    loop {
        if next == 0 {
            return Ok(());
        }
        let (_, star, children) = eval_node(m, st, next)?;
        match rest.split_first() {
            None => {
                st.set(
                    next,
                    Trie::mk(LArray::new(), Nat::small(star), children, LArray::new()),
                );
                return Ok(());
            }
            Some((k, r)) => {
                next = if ::lean_types::lean::meta::lazy_discr_tree::lean_meta_lazy_discr_tree_inst_beq_key_beq::<crate::data::derive_rt::Rt>(
                    k,
                    &Key::star(),
                ) {
                    star
                } else {
                    roots_get(&children, k).unwrap_or(0)
                };
                rest = r;
            }
        }
    }
}

/// `dropKey t path`.
pub fn drop_key(m: &mut MetaM<'_>, t: LazyDiscrTree<Obj>, path: &[Key]) -> R<LazyDiscrTree<Obj>> {
    let Some((root_key, rest)) = path.split_first() else {
        return Ok(t);
    };
    let idx = roots_get(t.roots(), root_key).unwrap_or(0);
    Ok(run_match(m, &t, |m, st| drop_key_aux(m, st, idx, rest))?.1)
}

struct PartialMatch {
    todo: Vec<Expr>,
    score: usize,
    c: usize,
}

/// `getMatchLoop cases result`.
fn get_match_loop(
    m: &mut MetaM<'_>,
    st: &mut Tries,
    mut cases: Vec<PartialMatch>,
    mut result: MatchResult<Obj>,
) -> R<MatchResult<Obj>> {
    while let Some(ca) = cases.pop() {
        let (vs, star, cs) = eval_node(m, st, ca.c)?;
        if ca.todo.is_empty() {
            result = match_result_push(result, ca.score, vs);
            continue;
        }
        if star == 0 && hraw::size(cs.as_obj()) == 0 {
            continue;
        }
        let mut todo = ca.todo;
        let e = todo.pop().expect("not empty");
        if star != 0 {
            cases.push(PartialMatch {
                todo: todo.clone(),
                score: ca.score,
                c: star,
            });
        }
        let push_non_star = |cases: &mut Vec<PartialMatch>, k: &Key, args: &[Expr]| {
            if let Some(c) = roots_get(&cs, k) {
                let mut t = todo.clone();
                t.extend(args.iter().cloned());
                cases.push(PartialMatch {
                    todo: t,
                    score: ca.score + 1,
                    c,
                });
            }
        };
        let (k, args) = get_key_args(m, e, true, false)?;
        match k.view() {
            KeyView::Star => {}
            KeyView::Arrow => {
                push_non_star(&mut cases, &Key::other(), &[]);
                push_non_star(&mut cases, &k, &args);
            }
            _ => push_non_star(&mut cases, &k, &args),
        }
    }
    Ok(result)
}

/// `getMatchCore root e`.
fn get_match_core(
    m: &mut MetaM<'_>,
    st: &mut Tries,
    root: &Roots,
    e: &Expr,
) -> R<MatchResult<Obj>> {
    let empty = MatchResult::mk(LArray::new());
    // `getStarResult root`.
    let result = match roots_get(root, &Key::star()) {
        None => empty,
        Some(idx) => {
            let (vs, _, _) = eval_node(m, st, idx)?;
            match_result_push(empty, 1, vs)
        }
    };
    let (k, args) = get_key_args(m, e.clone(), true, true)?;
    let mut cases = Vec::new();
    let mut push_root = |k: &Key, args: Vec<Expr>| {
        if let Some(c) = roots_get(root, k) {
            cases.push(PartialMatch {
                todo: args,
                score: 1,
                c,
            });
        }
    };
    match k.view() {
        KeyView::Star => {}
        KeyView::Arrow => {
            push_root(&Key::other(), Vec::new());
            push_root(&k, args);
        }
        _ => push_root(&k, args),
    }
    get_match_loop(m, st, cases, result)
}

/// `getMatch d e`.
pub fn get_match(
    m: &mut MetaM<'_>,
    d: &LazyDiscrTree<Obj>,
    e: &Expr,
) -> R<(MatchResult<Obj>, LazyDiscrTree<Obj>)> {
    let roots = d.roots().clone();
    m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Reducible,
        |m| run_match(m, d, |m, st| get_match_core(m, st, &roots, e)),
    )
}

/// `collectSubtreeAux next`.
fn collect_subtree_aux(m: &mut MetaM<'_>, st: &mut Tries, next: usize) -> R<Vec<Obj>> {
    if next == 0 {
        return Ok(Vec::new());
    }
    let (values, star, children) = eval_node(m, st, next)?;
    let star_vals = collect_subtree_aux(m, st, star)?;
    let mut child_vals = Vec::new();
    let idxs: Vec<usize> = hraw::fold(children.as_obj(), Vec::new(), |mut v, _k, i| {
        v.push(nat_usize(Nat::cast_ref(i)));
        v
    });
    for i in idxs {
        child_vals.extend(collect_subtree_aux(m, st, i)?);
    }
    st.set(
        next,
        Trie::mk(LArray::new(), Nat::small(star), children, LArray::new()),
    );
    let mut out: Vec<Obj> = values.iter().cloned().collect();
    out.extend(star_vals);
    out.extend(child_vals);
    Ok(out)
}

/// `extractKeyAux next rest`.
fn extract_key_aux(
    m: &mut MetaM<'_>,
    st: &mut Tries,
    mut next: usize,
    rest: &[Key],
) -> R<Vec<Obj>> {
    let mut rest = rest;
    loop {
        if next == 0 {
            return Ok(Vec::new());
        }
        let (_, star, children) = eval_node(m, st, next)?;
        match rest.split_first() {
            None => return collect_subtree_aux(m, st, next),
            Some((k, r)) => {
                next = if ::lean_types::lean::meta::lazy_discr_tree::lean_meta_lazy_discr_tree_inst_beq_key_beq::<crate::data::derive_rt::Rt>(
                    k,
                    &Key::star(),
                ) {
                    star
                } else {
                    roots_get(&children, k).unwrap_or(0)
                };
                rest = r;
            }
        }
    }
}

/// `extractKey t path`.
pub fn extract_key(
    m: &mut MetaM<'_>,
    t: LazyDiscrTree<Obj>,
    path: &[Key],
) -> R<(Vec<Obj>, LazyDiscrTree<Obj>)> {
    let Some((root_key, rest)) = path.split_first() else {
        return Ok((Vec::new(), t));
    };
    let idx = roots_get(t.roots(), root_key).unwrap_or(0);
    run_match(m, &t, |m, st| extract_key_aux(m, st, idx, rest))
}

/// `InitResults.append x y`: `x`'s fields moved out (not cloned), so its tree, exclusive here, is
/// appended to in place as compiled Lean's is (a clone kept it shared, and every combination of a
/// task's results copied the whole accumulated tree).
pub fn init_results_append(
    x: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
    y: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
) -> lean_types::lean::meta::lazy_discr_tree::InitResults<Obj> {
    use lean_types::lean::meta::lazy_discr_tree::{InitResults, InitResultsApi as _};
    let mut o = x.into_obj();
    let (x_tree, x_errors) = {
        let mut c = o.make_mut().expect("InitResults: a constructor");
        (
            PreDiscrTree::<Obj>::from_obj(c.take(0)),
            LArray::<lean_types::lean::meta::lazy_discr_tree::ImportFailure>::from_obj(c.take(1)),
        )
    };
    drop(o);
    let tree = pre_append(x_tree, y.tree().clone());
    let errs = if y.errors().is_empty() {
        x_errors
    } else {
        let mut errs = x_errors;
        for e in y.errors().iter() {
            errs = errs.push(e.clone());
        }
        errs
    };
    InitResults::mk(tree, errs)
}

// ---------------------------------------------------------------------------------------------
// The trees' construction (the imported modules in tasks, the current module's declarations)
// and the entry points `findMatches`, `findMatchesExt`, `createModuleTreeRef`

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_types::init::meta_types::NameGenerator;
use lean_types::lean::core_m::{
    Cache as CoreCache, Context as CoreContext, DeclNameGenerator, State as CoreState,
};
use lean_types::lean::environment::{AsyncConstantInfo, ModuleData};
use lean_types::lean::meta::lazy_discr_tree::{
    Cache, ImportData, ImportFailure, InitResults, ModuleDiscrTreeRef,
};

type ImportFailures = LArray<ImportFailure>;

/// `{}`: an empty `PreDiscrTree`.
fn pre_empty() -> PreDiscrTree<Obj> {
    PreDiscrTree::mk(empty_children(), LArray::new())
}

/// `Cache.empty ngen`: `{ ngen, core := {}, meta := {} }`.
pub fn cache_empty(ngen: NameGenerator) -> Cache {
    use slean_rt::containers::PersistentHashMapExt as _;
    let empty = || lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    Cache::mk(
        ngen,
        CoreCache::mk(empty(), empty()),
        crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone(),
    )
}

/// `ImportData.new`: `{ errors := ← IO.mkRef #[] }`.
pub fn import_data_new() -> ImportData {
    ImportData::mk(LeanRef::alloc(ImportFailures::new()).as_obj().clone())
}

fn errors_ref(d: &ImportData) -> LeanRef<ImportFailures> {
    LeanRef::new(d.errors().clone()).expect("ImportData.errors: an IO.Ref")
}

/// `toFlat d tree`: the tree and the errors collected so far, the error list emptied.
pub fn to_flat(d: &ImportData, tree: PreDiscrTree<Obj>) -> InitResults<Obj> {
    let r = errors_ref(d);
    let de = r.get();
    r.set(ImportFailures::new());
    InitResults::mk(tree, de)
}

/// `{ env, cache, ngen : Core.State }`, every other field its declared default (Lean/CoreM.lean):
/// those, as Lean's closed terms, are built once.
fn core_state(env: Environment, cache: CoreCache, ngen: NameGenerator) -> CoreState {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    static NEXT_MACRO_SCOPE: lean_obj::LeanLazy<Nat> = lean_obj::LeanLazy::new(|| {
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1))
    });
    static AUX_DECL_NGEN: lean_obj::LeanLazy<DeclNameGenerator> = lean_obj::LeanLazy::new(|| {
        DeclNameGenerator::mk(Name::anonymous(), Nat::small(1), List::nil())
    });
    static TRACE_STATE: lean_obj::LeanLazy<TraceState> = lean_obj::LeanLazy::new(|| {
        TraceState::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        )
    });
    let recorded_deps: Obj = {
        use lean_types::lean::core_m::RecordedDeps;
        static RECORDED_DEPS: lean_obj::LeanLazy<RecordedDeps> = lean_obj::LeanLazy::new(|| {
            lean_types::lean::core_m::RecordedDeps::mk(
                LArray::new(),
                crate::lean_globals::lean::data::options::EMPTY
                    .get()
                    .clone(),
                LArray::new(),
                Nat::small(0),
                Nat::small(0),
                Nat::small(0),
                lean_obj::LArray::new(),
                lean_obj::LArray::new(),
            )
        });
        RECORDED_DEPS.get().clone().into_obj()
    };
    static INFO_STATE: lean_obj::LeanLazy<InfoState> = lean_obj::LeanLazy::new(|| {
        InfoState::mk(
            true,
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        )
    });
    lean_types::lean::core_m::State::mk(
        env,
        NEXT_MACRO_SCOPE.get().clone(),
        ngen,
        AUX_DECL_NGEN.get().clone(),
        TRACE_STATE.get().clone(),
        cache,
        lean_obj::Value::from_obj(recorded_deps),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        INFO_STATE.get().clone(),
        LArray::new(),
    )
}

/// `addConstImportData cctx env modName d cacheRef tree act c`: the entries `act c.name c` makes
/// (run in `MetaM` on a fresh state over `cctx`, the shared caches and name generator threaded
/// through `cacheRef`) pushed onto `tree`; an exception is recorded in `d` instead.
#[allow(clippy::too_many_arguments)]
pub fn add_const_import_data(
    cctx: &CoreContext,
    env: &Environment,
    mod_name: &Name,
    d: &ImportData,
    cache_ref: &LeanRef<Cache>,
    tree: PreDiscrTree<Obj>,
    act: &Obj,
    c: AsyncConstantInfo,
) -> PreDiscrTree<Obj> {
    match const_import_entries(cctx, env, mod_name, cache_ref, act, c) {
        None => tree,
        Some(Ok(entries)) => push_entries(tree, &entries),
        Some(Err(i)) => {
            errors_ref(d).modify(|es| es.push(i));
            tree
        }
    }
}

/// `a.foldl (fun t e => t.push e.key e.entry) tree`.
fn push_entries(tree: PreDiscrTree<Obj>, entries: &LArray<InitEntry<Obj>>) -> PreDiscrTree<Obj> {
    let mut tree = tree;
    for e in entries.iter() {
        tree = pre_push(tree, e.key().clone(), e.entry().clone());
    }
    tree
}

/// The entries `addConstImportData` pushes for `c` (`Some(Ok)`), the failure it records instead
/// (`Some(Err)`), or `None` for a constant it skips (unsafe or blacklisted).
fn const_import_entries(
    cctx: &CoreContext,
    env: &Environment,
    mod_name: &Name,
    cache_ref: &LeanRef<Cache>,
    act: &Obj,
    c: AsyncConstantInfo,
) -> Option<Result<LArray<InitEntry<Obj>>, ImportFailure>> {
    if crate::env::environment::aci_is_unsafe(c.clone()) {
        return None;
    }
    let name = c.name().clone();
    if blacklist_insertion(env, &name) {
        return None;
    }
    let cache = cache_ref.get();
    let (ngen, core_cache, meta_cache) = (
        cache.ngen().clone(),
        cache.core().clone(),
        cache.meta().clone(),
    );
    let mstate = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone()
        .with_cache(meta_cache);
    cache_ref.set(cache_empty(ngen.clone()));
    // `{ keyedConfig := Config.toConfigWithKey { transparency := .reducible } }`, a closed term.
    static MCTX: lean_obj::LeanLazy<lean_types::lean::meta::basic::Context> =
        lean_obj::LeanLazy::new(|| {
            let cfg = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONFIG_DEFAULT
                .get()
                .clone()
                .with_transparency(lean_types::init::meta_types::TransparencyMode::Reducible);
            crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
                .get()
                .clone()
                .with_keyed_config(
                    crate::meta::basic_state::exports::config_to_config_with_key(cfg),
                )
        });
    let mctx = MCTX.get().clone();
    let cstate = core_state(env.clone(), core_cache, ngen);
    // `((act c.name c).run ctx mstate).run cctx cstate |>.toBaseIO`
    let mref = LeanRef::alloc(mstate);
    let cref = LeanRef::alloc(cstate);
    let r = lean_obj::closure::decode_est_out(Closure::cast_ref(act).apply(vec![
        name.clone().into_obj(),
        c.into_obj(),
        mctx.into_obj(),
        mref.as_obj().clone(),
        cctx.clone().into_obj(),
        cref.as_obj().clone(),
        Obj::boxed(0),
    ]));
    match r {
        Ok(a) => {
            let (ms, cs) = (mref.get(), cref.get());
            cache_ref.set(Cache::mk(
                cs.ngen().clone(),
                cs.cache().clone(),
                ms.cache().clone(),
            ));
            Some(Ok(Value::from_obj(a)))
        }
        // `(cm.run cctx cstate).toBaseIO`'s `.error e`: Lean catches every exception here.
        Err(e) => Some(Err(ImportFailure::mk(
            mod_name.clone(),
            name,
            lean_types::lean::exception::Exception::from_obj(e),
        ))),
    }
}

/// `loadImportedModule cctx env act d cacheRef tree mname mdata i`: the entries of `mdata`'s
/// constants from the `i`-th on.
#[allow(clippy::too_many_arguments)]
fn load_imported_module(
    cctx: &CoreContext,
    env: &Environment,
    act: &Obj,
    d: &ImportData,
    cache_ref: &LeanRef<Cache>,
    tree: PreDiscrTree<Obj>,
    mname: &Name,
    mdata: &ModuleData,
    i: usize,
) -> PreDiscrTree<Obj> {
    let mut tree = tree;
    for c in mdata.constants().iter().skip(i) {
        let c = crate::env::environment::aci_of_constant_info(c.clone());
        tree = add_const_import_data(cctx, env, mname, d, cache_ref, tree, act, c);
    }
    tree
}

/// `createImportedEnvironmentSeq cctx ngen env act start stop`: the entries of the imported
/// modules `start ≤ i < stop`, and the failures met.
pub fn create_imported_environment_seq(
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    act: &Obj,
    start: usize,
    stop: usize,
) -> InitResults<Obj> {
    let cache_ref = LeanRef::alloc(cache_empty(ngen));
    let d = import_data_new();
    create_imported_environment_seq_go(cctx, env, act, &d, &cache_ref, pre_empty(), start, stop)
}

/// `createImportedEnvironmentSeq.go d cacheRef tree start stop`.
#[allow(clippy::too_many_arguments)]
fn create_imported_environment_seq_go(
    cctx: &CoreContext,
    env: &Environment,
    act: &Obj,
    d: &ImportData,
    cache_ref: &LeanRef<Cache>,
    tree: PreDiscrTree<Obj>,
    start: usize,
    stop: usize,
) -> InitResults<Obj> {
    let header = crate::env::environment::header(env);
    let mut tree = tree;
    for i in start..stop {
        // `env.header.moduleNames[start]!` and `moduleData[start]!`: in range for the imports.
        let mname = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .get(i)
            .cloned()
            .unwrap_or_else(lean_types::init::prelude::Name::anonymous);
        let Some(mdata) = header.module_data().get(i).cloned() else {
            index_oob()
        };
        tree = load_imported_module(cctx, env, act, d, cache_ref, tree, &mname, &mdata, 0);
    }
    to_flat(d, tree)
}

/// [`create_imported_environment_seq`] through the import's slices (spec 027 FR9): a module whose
/// slice was saved pushes its entries and records its failures from the slice; any other module
/// is computed as Lean does, its pushes recorded and saved as its slice.
#[allow(clippy::too_many_arguments)]
fn create_imported_environment_seq_slices(
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    act: &Obj,
    start: usize,
    stop: usize,
    slices: &crate::meta::exact_index::Slices,
) -> InitResults<Obj> {
    let cache_ref = LeanRef::alloc(cache_empty(ngen));
    let d = import_data_new();
    let header = crate::env::environment::header(env);
    let mut tree = pre_empty();
    let mut computed = Vec::new();
    for i in start..stop {
        let mname = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .get(i)
            .cloned()
            .unwrap_or_else(lean_types::init::prelude::Name::anonymous);
        let Some(mdata) = header.module_data().get(i).cloned() else {
            index_oob()
        };
        let (entries, failures) = match slices.load(i, header.regions()) {
            Some(s) => (
                LArray::<InitEntry<Obj>>::from_obj(s.entries.into_obj()),
                LArray::<ImportFailure>::from_obj(s.failures.into_obj()),
            ),
            None => {
                let (entries, failures) =
                    module_entries(cctx, env, act, &cache_ref, &mname, &mdata);
                if slices.saves() {
                    computed.push((
                        i,
                        LArray::<Obj>::from_obj(entries.clone().into_obj()),
                        LArray::<Obj>::from_obj(failures.clone().into_obj()),
                    ));
                }
                (entries, failures)
            }
        };
        tree = push_entries(tree, &entries);
        if !failures.is_empty() {
            errors_ref(&d).modify(|es| {
                let mut es = es;
                for f in failures.iter() {
                    es = es.push(f.clone());
                }
                es
            });
        }
    }
    slices.save_in_background(header.regions(), computed);
    to_flat(&d, tree)
}

/// The entries `loadImportedModule` pushes for a module's constants, in order, and the failures
/// it records (`addConstImportData` constant by constant).
fn module_entries(
    cctx: &CoreContext,
    env: &Environment,
    act: &Obj,
    cache_ref: &LeanRef<Cache>,
    mname: &Name,
    mdata: &ModuleData,
) -> (LArray<InitEntry<Obj>>, LArray<ImportFailure>) {
    let (mut entries, mut failures) = (Vec::new(), Vec::new());
    for c in mdata.constants().iter() {
        let c = crate::env::environment::aci_of_constant_info(c.clone());
        match const_import_entries(cctx, env, mname, cache_ref, act, c) {
            None => {}
            Some(Ok(es)) => entries.extend(es.iter().cloned()),
            Some(Err(f)) => failures.push(f),
        }
    }
    (LArray::from_vec(entries), LArray::from_vec(failures))
}

/// `createImportedEnvironmentSeq cctx ngen env act start stop |>.asTask`: a task over a Rust
/// closure that captures only Lean values (as its fixed arguments), so it may run on any thread.
fn spawn_imported_environment_seq(
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    act: &Obj,
    start: usize,
    stop: usize,
    slices: Option<&Obj>,
) -> lean_obj::LTask<InitResults<Obj>> {
    let body = Closure::from_fn_with(
        vec![
            cctx.clone().into_obj(),
            ngen.into_obj(),
            env.clone().into_obj(),
            act.clone(),
            Nat::small(start).into_obj(),
            Nat::small(stop).into_obj(),
            slices.cloned().unwrap_or_else(|| Obj::boxed(0)),
        ],
        1,
        |caps, _world| {
            let (cctx, ngen, env) = (
                CoreContext::cast_ref(&caps[0]),
                NameGenerator::cast_ref(&caps[1]).clone(),
                Environment::cast_ref(&caps[2]),
            );
            let (start, stop) = (
                nat_usize(Nat::cast_ref(&caps[4])),
                nat_usize(Nat::cast_ref(&caps[5])),
            );
            let r = match crate::meta::exact_index::slices_class().get(&caps[6]) {
                Some(s) => create_imported_environment_seq_slices(
                    cctx, ngen, env, &caps[3], start, stop, s,
                ),
                None => create_imported_environment_seq(cctx, ngen, env, &caps[3], start, stop),
            };
            // A `BaseIO` action returns its value itself (no `EST.Out`).
            r.into_obj()
        },
    );
    let t: lean_types::Task<InitResults<Obj>> =
        lean_types::externs::init::system::io::base_io_as_task(body.into_obj(), Nat::small(0));
    lean_obj::LTask::from_obj(t.into_obj())
}

/// `combineGet default tasks` for `InitResults`: the tasks' results appended in order.
fn combine_get(tasks: &[lean_obj::LTask<InitResults<Obj>>]) -> InitResults<Obj> {
    let mut acc = InitResults::mk(pre_empty(), LArray::new());
    for t in tasks {
        acc = init_results_append(acc, t.get().clone());
    }
    acc
}

/// `getChildNgen` in `CoreM`: a child of the name generator, which moves on.
fn get_child_ngen(core: &mut crate::core::rt::core_m::CoreM<'_>) -> NameGenerator {
    let ngen = core.get_state().ngen().clone();
    let p = slean_init::core_data::init::meta::defs::name_generator_mk_child(ngen);
    let next = p.snd().clone();
    core.state().update(|s| s.with_ngen(next));
    p.fst().clone()
}

/// `logImportFailure f`: `logError m!"Processing failure with {f.const} in {f.module}:\n  {f.exception.toMessageData}"`,
/// logged in `CoreM` (from `MetaM` too: the message carries the failing run's own context).
fn log_import_failure(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    f: &ImportFailure,
) -> crate::core::rt::core_m::CoreResult<()> {
    let msg = crate::m!(
        "Processing failure with ",
        f.r#const(),
        " in ",
        f.module(),
        ":\n  ",
        crate::core::rt::imports::exception_to_message_data(f.exception().clone())
    );
    crate::core::rt::log::log_error(core, msg)
}

/// `createImportedDiscrTree`'s tasks and their merged results (the tree before `toLazy`, and the
/// failures, not logged yet).
fn create_imported_init_results(
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    act: &Obj,
    constants_per_task: &Nat,
    slices: Option<&Obj>,
) -> R<InitResults<Obj>> {
    let header = crate::env::environment::header(env);
    let module_data = header.module_data();
    let n = module_data.len();
    let cpt = nat_usize(constants_per_task);
    let mut tasks = Vec::new();
    let mut ngen = ngen;
    let (mut start, mut cnt) = (0usize, 0usize);
    for idx in 0..n {
        let Some(mdata) = module_data.get(idx) else {
            index_oob()
        };
        cnt += mdata.constants().len();
        if cnt > cpt {
            let p = slean_init::core_data::init::meta::defs::name_generator_mk_child(ngen);
            ngen = p.snd().clone();
            tasks.push(spawn_imported_environment_seq(
                cctx,
                p.fst().clone(),
                env,
                act,
                start,
                idx + 1,
                slices,
            ));
            start = idx + 1;
            cnt = 0;
        }
    }
    if start < n {
        let p = slean_init::core_data::init::meta::defs::name_generator_mk_child(ngen);
        tasks.push(spawn_imported_environment_seq(
            cctx,
            p.fst().clone(),
            env,
            act,
            start,
            n,
            slices,
        ));
    }
    let r = combine_get(&tasks);
    Ok(r)
}

/// `createImportedDiscrTree cctx ngen env act constantsPerTask` in `MetaM`: the imported modules
/// split into tasks of more than `constantsPerTask` constants each (the last one smaller), their
/// trees merged, and the failures logged.
pub fn create_imported_discr_tree(
    m: &mut MetaM<'_>,
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    act: &Obj,
    constants_per_task: &Nat,
) -> R<LazyDiscrTree<Obj>> {
    let r = create_imported_init_results(cctx, ngen, env, act, constants_per_task, None)?;
    for f in r.errors().iter() {
        log_import_failure(m.inner_mut(), f)?;
    }
    Ok(pre_to_lazy(r.tree()))
}

/// `createTreeCtx ctx`: the file, options, recursion limit and reference of `ctx`, no heartbeat
/// limit, every other field its declared default.
pub fn create_tree_ctx(ctx: &CoreContext) -> CoreContext {
    let cold = ctx.to_cold();
    let options = cold.options().clone();
    let cold = lean_types::lean::core_m::Cold::mk(
        cold.file_name().clone(),
        cold.file_map().clone(),
        options.clone(),
        cold.max_rec_depth().clone(),
        Name::anonymous(),
        List::nil(),
        Nat::small(0),
        Nat::small(0),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        crate::data::data::name_map::basic::name_hash_set_empty(),
    );
    lean_types::lean::core_m::Context::mk(
        cold,
        Nat::small(0),
        ctx.r#ref().clone(),
        crate::env::core_m::option_flags_of_options(&options),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    )
}

/// `(← getOptions)` in `MetaM`.
fn meta_options(m: &MetaM<'_>) -> lean_types::lean::data::options::Options {
    crate::env::core_m_ops::checked_options(m.inner().ctx())
}

/// The dropped keys' entries taken out of `t` and appended to `droppedRef`'s, or (without a
/// reference) dropped (`findImportMatches` and `createModuleTreeRef`).
fn drop_or_extract(
    m: &mut MetaM<'_>,
    t: LazyDiscrTree<Obj>,
    dropped_keys: &List<List<Key>>,
    dropped_entries_ref: &lean_types::Option<Obj>,
) -> R<LazyDiscrTree<Obj>> {
    let (tree, extracted) = drop_keys_of(m, t, dropped_keys, dropped_entries_ref.get().is_some())?;
    if let Some(r) = dropped_entries_ref.get() {
        append_dropped(r, extracted);
    }
    Ok(tree)
}

/// `t` without the dropped keys: their entries taken out (`extract`, then returned), or dropped.
fn drop_keys_of(
    m: &mut MetaM<'_>,
    t: LazyDiscrTree<Obj>,
    dropped_keys: &List<List<Key>>,
    extract: bool,
) -> R<(LazyDiscrTree<Obj>, Vec<Obj>)> {
    let paths: Vec<Vec<Key>> = dropped_keys
        .iter()
        .map(|p| p.iter().cloned().collect())
        .collect();
    let mut extracted = Vec::new();
    let mut tree = t;
    for path in &paths {
        if extract {
            let (v, t) = extract_key(m, tree, path)?;
            extracted.extend(v);
            tree = t;
        } else {
            tree = drop_key(m, tree, path)?;
        }
    }
    Ok((tree, extracted))
}

/// The extracted entries appended to `droppedRef`'s.
fn append_dropped(r: &Obj, extracted: Vec<Obj>) {
    let r: LeanRef<lean_types::Option<LArray<Obj>>> =
        LeanRef::new(r.clone()).expect("droppedEntriesRef: an IO.Ref");
    let mut all: Vec<Obj> = match r.get().get() {
        Some(a) => a.iter().cloned().collect(),
        None => Vec::new(),
    };
    all.extend(extracted);
    r.set(lean_types::Option::some(LArray::from_vec(all)));
}

/// `findImportMatches`'s tree on first use, through a saved index when the exact index (`SLEAN_TUNE=exact-index-dir`, the cache) has
/// one for this import (`crate::meta::exact_index`): mapped when it is saved, else built (with the
/// index's name generator) and saved.
#[allow(clippy::too_many_arguments)]
fn import_tree(
    m: &mut MetaM<'_>,
    cctx: &CoreContext,
    c_ngen: NameGenerator,
    add_entry: &Obj,
    dropped_keys: &List<List<Key>>,
    cpt: &Nat,
    dropped_entries_ref: &lean_types::Option<Obj>,
) -> R<LazyDiscrTree<Obj>> {
    let env = m.env();
    let tree_ctx = create_tree_ctx(cctx);
    let keeps = dropped_entries_ref.get().is_some();
    // (the index's own work costs no heartbeats: see below)
    let start = crate::meta::exact_index::heartbeats();
    let index = {
        let cold = tree_ctx.to_cold();
        crate::meta::exact_index::for_import(
            &env,
            cold.options().as_obj(),
            cold.max_rec_depth(),
            add_entry,
            dropped_keys.as_obj(),
            cpt,
            keeps,
        )
    };
    let Some(index) = index else {
        crate::meta::exact_index::set_heartbeats(start);
        let t = create_imported_discr_tree(m, &tree_ctx, c_ngen, &env, add_entry, cpt)?;
        return drop_or_extract(m, t, dropped_keys, dropped_entries_ref);
    };
    // An index charges the heartbeats its construction took on this thread (recorded when it was
    // saved), so that a search under a limit stops where it would have: when they would pass the
    // limit, the tree is built as without an index. Its own lookups and saves cost none.
    if let Some(saved) = index.load(&env) {
        let (max, init) = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let cold = m.inner().ctx().to_cold();
            (
                cold.max_heartbeats().to_u64().unwrap_or(u64::MAX),
                cold.init_heartbeats().to_u64().unwrap_or(0),
            )
        };
        if max == 0 || start.saturating_sub(init).saturating_add(saved.heartbeats) <= max {
            for f in saved.failures.iter() {
                log_import_failure(m.inner_mut(), ImportFailure::cast_ref(f))?;
            }
            if let Some(r) = dropped_entries_ref.get() {
                append_dropped(r, saved.extracted.iter().cloned().collect());
            }
            crate::meta::exact_index::set_heartbeats(start + saved.heartbeats);
            return Ok(LazyDiscrTree::<Obj>::from_obj(saved.tree));
        }
        crate::meta::exact_index::set_heartbeats(start);
        let t = create_imported_discr_tree(m, &tree_ctx, c_ngen, &env, add_entry, cpt)?;
        return drop_or_extract(m, t, dropped_keys, dropped_entries_ref);
    }
    crate::meta::exact_index::set_heartbeats(start);
    let began = std::time::Instant::now();
    let ngen = crate::meta::exact_index::name_generator();
    // The modules some earlier process computed are mapped from their slices (spec 027 FR9).
    let slices = {
        let cold = tree_ctx.to_cold();
        crate::meta::exact_index::slices_for_import(
            &env,
            cold.options().as_obj(),
            cold.max_rec_depth(),
            add_entry,
        )
    }
    .map(|s| crate::meta::exact_index::slices_class().wrap(s));
    let r = create_imported_init_results(&tree_ctx, ngen, &env, add_entry, cpt, slices.as_ref())?;
    for f in r.errors().iter() {
        log_import_failure(m.inner_mut(), f)?;
    }
    let t = pre_to_lazy(r.tree());
    let (tree, extracted) = drop_keys_of(m, t, dropped_keys, keeps)?;
    if let Some(r) = dropped_entries_ref.get() {
        append_dropped(r, extracted.clone());
    }
    let end = crate::meta::exact_index::heartbeats();
    index.save_in_background(
        &env,
        tree.as_obj(),
        &LArray::from_vec(extracted),
        &LArray::from_vec(r.errors().iter().map(|f| f.as_obj().clone()).collect()),
        end.saturating_sub(start),
        began.elapsed().as_millis() as u64,
    );
    crate::meta::exact_index::set_heartbeats(end);
    Ok(tree)
}

/// `findImportMatches ref addEntry droppedKeys constantsPerTask droppedEntriesRef ty`: the import
/// tree's candidates for `ty`, the tree built (in tasks) on first use and cached in `ref`.
pub fn find_import_matches(
    m: &mut MetaM<'_>,
    r: &Obj,
    add_entry: &Obj,
    dropped_keys: &List<List<Key>>,
    constants_per_task: &Nat,
    dropped_entries_ref: &lean_types::Option<Obj>,
    ty: &Expr,
) -> R<MatchResult<Obj>> {
    let cctx = m.inner().ctx().clone();
    let c_ngen = get_child_ngen(m.inner_mut());
    let r: LeanRef<lean_types::Option<LazyDiscrTree<Obj>>> =
        LeanRef::new(r.clone()).expect("findImportMatches: an IO.Ref");
    let import_tree = match r.get().get().cloned() {
        Some(t) => t,
        None => {
            let opts = meta_options(m);
            let add_entry = add_entry.clone();
            let dropped_keys = dropped_keys.clone();
            let dropped_entries_ref = dropped_entries_ref.clone();
            let cpt = constants_per_task.clone();
            crate::meta::imports::profileit_meta(
                m,
                "lazy discriminator import initialization",
                &opts,
                Name::anonymous(),
                move |m| {
                    import_tree(
                        m,
                        &cctx,
                        c_ngen.clone(),
                        &add_entry,
                        &dropped_keys,
                        &cpt,
                        &dropped_entries_ref,
                    )
                    .map(Some)
                },
            )?
            .expect("profileitM: the action's result")
        }
    };
    let (cands, import_tree) = get_match(m, &import_tree, ty)?;
    r.set(lean_types::Option::some(import_tree));
    Ok(cands)
}

/// `createLocalPreDiscrTree cctx ngen env d act`: the entries of the current module's
/// declarations (their signatures, without waiting for theorem bodies).
pub fn create_local_pre_discr_tree(
    cctx: &CoreContext,
    ngen: NameGenerator,
    env: &Environment,
    d: &ImportData,
    act: &Obj,
) -> PreDiscrTree<Obj> {
    let mod_name = crate::env::environment::header(env).main_module().clone();
    let cache_ref = LeanRef::alloc(cache_empty(ngen));
    let mut tree = pre_empty();
    for c in crate::env::environment::get_local_constant_infos(env, true).iter() {
        tree = add_const_import_data(cctx, env, &mod_name, d, &cache_ref, tree, act, c.clone());
    }
    tree
}

/// `createModuleDiscrTree entriesForConst` in `CoreM`: the current module's tree, its failures
/// logged.
pub fn create_module_discr_tree(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    entries_for_const: &Obj,
) -> crate::core::rt::core_m::CoreResult<LazyDiscrTree<Obj>> {
    use crate::core::rt::core_m::CoreOps as _;
    let env = core.env();
    let ngen = get_child_ngen(core);
    let d = import_data_new();
    let ctx = core.ctx().clone();
    let t = create_local_pre_discr_tree(&ctx, ngen, &env, &d, entries_for_const);
    for f in errors_ref(&d).get().iter() {
        log_import_failure(core, f)?;
    }
    Ok(pre_to_lazy(&t))
}

/// `createModuleTreeRef entriesForConst droppedKeys droppedEntriesRef`: a reference to the
/// current module's tree, the dropped keys' entries dropped or moved to `droppedEntriesRef`.
pub fn create_module_tree_ref(
    m: &mut MetaM<'_>,
    entries_for_const: &Obj,
    dropped_keys: &List<List<Key>>,
    dropped_entries_ref: &lean_types::Option<Obj>,
) -> R<ModuleDiscrTreeRef<Obj>> {
    let opts = meta_options(m);
    let entries_for_const = entries_for_const.clone();
    let dropped_keys = dropped_keys.clone();
    let dropped_entries_ref = dropped_entries_ref.clone();
    let r = crate::meta::imports::profileit_meta(
        m,
        "build module discriminator tree",
        &opts,
        Name::anonymous(),
        move |m| {
            let t = create_module_discr_tree(m.inner_mut(), &entries_for_const)?;
            let t = drop_or_extract(m, t, &dropped_keys, &dropped_entries_ref)?;
            Ok(Some(ModuleDiscrTreeRef::mk(
                LeanRef::alloc(t).as_obj().clone(),
            )))
        },
    )?;
    Ok(r.expect("profileitM: the action's result"))
}

/// `findModuleMatches moduleRef ty`: the current module tree's candidates for `ty`.
pub fn find_module_matches(
    m: &mut MetaM<'_>,
    module_ref: &ModuleDiscrTreeRef<Obj>,
    ty: &Expr,
) -> R<MatchResult<Obj>> {
    let opts = meta_options(m);
    let r = module_ref.r#ref().clone();
    let ty = ty.clone();
    let res = crate::meta::imports::profileit_meta(
        m,
        "lazy discriminator local search",
        &opts,
        Name::anonymous(),
        move |m| {
            let r: LeanRef<LazyDiscrTree<Obj>> =
                LeanRef::new(r.clone()).expect("ModuleDiscrTreeRef.ref: an IO.Ref");
            let tree = r.get();
            let (cands, tree) = get_match(m, &tree, &ty)?;
            r.set(tree);
            Ok(Some(cands))
        },
    )?;
    Ok(res.expect("profileitM: the action's result"))
}

/// `findMatchesExt moduleTreeRef ref addEntry droppedKeys constantsPerTask droppedEntriesRef
/// adjustResult ty`: the module's candidates, then the imports', through `adjustResult`.
#[allow(clippy::too_many_arguments)]
pub fn find_matches_ext(
    m: &mut MetaM<'_>,
    module_tree_ref: &ModuleDiscrTreeRef<Obj>,
    r: &Obj,
    add_entry: &Obj,
    dropped_keys: &List<List<Key>>,
    constants_per_task: &Nat,
    dropped_entries_ref: &lean_types::Option<Obj>,
    adjust_result: &dyn Fn(usize, &Obj) -> Obj,
    ty: &Expr,
) -> R<LArray<Obj>> {
    let module_matches = find_module_matches(m, module_tree_ref, ty)?;
    let import_matches = find_import_matches(
        m,
        r,
        add_entry,
        dropped_keys,
        constants_per_task,
        dropped_entries_ref,
        ty,
    )?;
    // `Array.mkEmpty (moduleMatches.size + importMatches.size)`: the capacity is only a hint.
    let a = LArray::new();
    let a = append_results_aux(&module_matches, a, adjust_result);
    Ok(append_results_aux(&import_matches, a, adjust_result))
}

/// `findMatches ref addEntry droppedKeys constantsPerTask droppedEntriesRef ty`.
pub fn find_matches(
    m: &mut MetaM<'_>,
    r: &Obj,
    add_entry: &Obj,
    dropped_keys: &List<List<Key>>,
    constants_per_task: &Nat,
    dropped_entries_ref: &lean_types::Option<Obj>,
    ty: &Expr,
) -> R<LArray<Obj>> {
    let module_tree_ref = create_module_tree_ref(m, add_entry, dropped_keys, dropped_entries_ref)?;
    find_matches_ext(
        m,
        &module_tree_ref,
        r,
        add_entry,
        dropped_keys,
        constants_per_task,
        dropped_entries_ref,
        &|_, v| v.clone(),
        ty,
    )
}

/// `Trie.pushPending t e`.
pub fn trie_push_pending(t: Trie<Obj>, e: Obj) -> Trie<Obj> {
    Trie::mk(
        t.values().clone(),
        t.star().clone(),
        t.children().clone(),
        t.pending().clone().push(e),
    )
}

/// `pushRootCase r k args cases`.
pub fn push_root_case(
    r: &Roots,
    k: &Key,
    args: LArray<Expr>,
    cases: LArray<lean_types::lean::meta::lazy_discr_tree::PartialMatch>,
) -> LArray<lean_types::lean::meta::lazy_discr_tree::PartialMatch> {
    use lean_types::lean::meta::lazy_discr_tree::{PartialMatch as PM, PartialMatchApi as _};
    match roots_get(r, k) {
        None => cases,
        Some(c) => cases.push(PM::mk(args, Nat::small(1), Nat::small(c))),
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;
    use lean_types::Prod;

    fn pair(r: (Key, Vec<Expr>)) -> Prod<Key, LArray<Expr>> {
        Prod::new(r.0, LArray::from_vec(r.1))
    }

    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.Key.hash", boxed)]
    pub fn key_hash(k: &Key) -> u64 {
        super::key_hash(k)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.ignoreArg", boxed)]
    pub fn ignore_arg(m: &mut MetaM<'_>, a: Expr, i: &Nat, infos: &LArray<ParamInfo>) -> R<bool> {
        dt::ignore_arg(m, &a, i.to_u64().unwrap_or(u64::MAX) as usize, infos)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.pushArgsAux", boxed)]
    pub fn push_args_aux(
        m: &mut MetaM<'_>,
        infos: &LArray<ParamInfo>,
        i: Nat,
        e: Expr,
        todo: LArray<Expr>,
    ) -> R<LArray<Expr>> {
        let mut t: Vec<Expr> = todo.iter().cloned().collect();
        dt::push_args_aux(
            m,
            infos,
            i.to_u64().unwrap_or(u64::MAX) as usize,
            &e,
            &mut t,
        )?;
        Ok(LArray::from_vec(t))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.isNumeral", boxed)]
    pub fn is_numeral(e: Expr) -> bool {
        dt::is_numeral(&e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.toNatLit?")]
    pub fn to_nat_lit_q(e: Expr) -> lean_types::Option<Literal> {
        lean_types::Option::from_option(dt::to_nat_lit(&e))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.isNatType", boxed)]
    pub fn is_nat_type(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        dt::is_nat_type(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.isNatOffset", boxed)]
    pub fn is_nat_offset(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
        super::is_nat_offset(m, f_name, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.shouldAddAsStar", boxed)]
    pub fn should_add_as_star(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
        super::is_nat_offset(m, f_name, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.elimLooseBVarsByBeta", boxed)]
    pub fn elim_loose_bvars_by_beta(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        e: Expr,
    ) -> crate::core::rt::core_m::CoreResult<Expr> {
        use crate::meta::transform::Step;
        let mut pre = |_: &mut crate::core::rt::core_m::CoreM<'_>,
                       e: &Expr|
         -> crate::core::rt::core_m::CoreResult<Step> {
            if !crate::data::vocab::expr::has_loose_bvars(e) {
                Ok(Step::Done(e.clone()))
            } else if crate::data::vocab::expr2::is_head_beta_target(e, false) {
                Ok(Step::Visit(crate::data::vocab::expr2::head_beta(e.clone())))
            } else {
                Ok(Step::Continue(None))
            }
        };
        crate::meta::transform::core_transform(
            m,
            &e,
            &mut pre,
            &mut crate::meta::transform::core_continue,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.getKeyArgs", boxed)]
    pub fn get_key_args(
        m: &mut MetaM<'_>,
        e: Expr,
        is_match: bool,
        root: bool,
    ) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::get_key_args(m, e, is_match, root)?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchClone.getMatchKeyArgs", boxed)]
    pub fn get_match_key_args(
        m: &mut MetaM<'_>,
        e: Expr,
        root: bool,
    ) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::get_key_args(m, e, true, root)?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.pushArgs", boxed)]
    pub fn push_args(
        m: &mut MetaM<'_>,
        root: bool,
        todo: LArray<Expr>,
        e: Expr,
    ) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::push_args(
            m,
            root,
            todo.iter().cloned().collect(),
            e,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.rootKey", boxed)]
    pub fn root_key(m: &mut MetaM<'_>, e: Expr) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::push_args(m, true, Vec::with_capacity(8), e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.patternPath", boxed)]
    pub fn pattern_path(m: &mut MetaM<'_>, e: Expr) -> R<LArray<Key>> {
        Ok(LArray::from_vec(super::pattern_path(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.targetPath", boxed)]
    pub fn target_path(m: &mut MetaM<'_>, e: Expr) -> R<LArray<Key>> {
        Ok(LArray::from_vec(super::target_path(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchResult.push", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
    pub fn match_result_push(r: MatchResult<Obj>, score: &Nat, e: LArray<Obj>) -> MatchResult<Obj> {
        super::match_result_push(r, score.to_u64().unwrap_or(u64::MAX) as usize, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchResult.size", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn match_result_size(mr: &MatchResult<Obj>) -> Nat {
        Nat::small(super::match_result_size(mr))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchResult.appendResults", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
    pub fn append_results(mr: &MatchResult<Obj>, a: LArray<Obj>) -> LArray<Obj> {
        super::append_results_aux(mr, a, &|_, v| v.clone())
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.MatchResult.appendResultsAux", erased = [0, 1], red_arg(x2, x3, x4))]
    pub fn append_results_aux(mr: MatchResult<Obj>, a: LArray<Obj>, f: Obj) -> LArray<Obj> {
        super::append_results_aux(&mr, a, &|j, v| {
            lean_obj::closure::Closure::cast_ref(&f).apply2(Nat::small(j).into_obj(), v.clone())
        })
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.PreDiscrTree.modifyAt", erased = [0], red_arg(x1, x2, x3))]
    pub fn pre_modify_at(d: PreDiscrTree<Obj>, k: Key, f: Obj) -> PreDiscrTree<Obj> {
        super::pre_modify_at(d, k, &|a| {
            LArray::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(a.into_obj()))
        })
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.PreDiscrTree.push", erased = [0], red_arg(x1, x2, x3))]
    pub fn pre_push(d: PreDiscrTree<Obj>, k: Key, e: Obj) -> PreDiscrTree<Obj> {
        super::pre_push(d, k, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.PreDiscrTree.toLazy", erased = [0], red_arg(x1))]
    pub fn pre_to_lazy(d: PreDiscrTree<Obj>) -> LazyDiscrTree<Obj> {
        super::pre_to_lazy(&d)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.PreDiscrTree.append", erased = [0], red_arg(x1, x2))]
    pub fn pre_append(x: PreDiscrTree<Obj>, y: PreDiscrTree<Obj>) -> PreDiscrTree<Obj> {
        super::pre_append(x, y)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.InitEntry.fromExpr", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn init_entry_from_expr(m: &mut MetaM<'_>, expr: Expr, value: Obj) -> R<InitEntry<Obj>> {
        super::init_entry_from_expr(m, &expr, value)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.InitEntry.mkSubEntry", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn init_entry_mk_sub_entry(
        m: &mut MetaM<'_>,
        e: InitEntry<Obj>,
        idx: &Nat,
        value: Obj,
    ) -> R<InitEntry<Obj>> {
        super::init_entry_mk_sub_entry(m, &e, idx.to_u64().unwrap_or(u64::MAX) as usize, value)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.LazyDiscrTree.0.Lean.Meta.LazyDiscrTree.isAccessiblePrivateName",
        boxed
    )]
    pub fn is_accessible_private_name(env: &Environment, decl_name: &Name) -> bool {
        super::is_accessible_private_name(env, decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.blacklistInsertion", boxed)]
    pub fn blacklist_insertion(env: Environment, decl_name: Name) -> bool {
        super::blacklist_insertion(&env, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.InitResults.append", erased = [0], red_arg(x1, x2))]
    pub fn init_results_append(
        x: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
        y: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
    ) -> lean_types::lean::meta::lazy_discr_tree::InitResults<Obj> {
        super::init_results_append(x, y)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.dropKey", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn drop_key(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        path: List<Key>,
    ) -> R<LazyDiscrTree<Obj>> {
        let path: Vec<Key> = path.iter().cloned().collect();
        super::drop_key(m, t, &path)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.dropKeys", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn drop_keys(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        keys: List<List<Key>>,
    ) -> R<LazyDiscrTree<Obj>> {
        let mut t = t;
        for path in keys.iter() {
            let path: Vec<Key> = path.iter().cloned().collect();
            t = super::drop_key(m, t, &path)?;
        }
        Ok(t)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.getMatch", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match(
        m: &mut MetaM<'_>,
        d: LazyDiscrTree<Obj>,
        e: Expr,
    ) -> R<Prod<MatchResult<Obj>, LazyDiscrTree<Obj>>> {
        let (r, d) = super::get_match(m, &d, &e)?;
        Ok(Prod::new(r, d))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.extractKey", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn extract_key(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        path: List<Key>,
    ) -> R<Prod<LArray<Obj>, LazyDiscrTree<Obj>>> {
        let path: Vec<Key> = path.iter().cloned().collect();
        let (v, t) = super::extract_key(m, t, &path)?;
        Ok(Prod::new(LArray::from_vec(v), t))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.extractKeys", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn extract_keys(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        keys: &List<List<Key>>,
    ) -> R<Prod<LArray<Obj>, LazyDiscrTree<Obj>>> {
        let mut all = Vec::new();
        let mut tree = t;
        for path in keys.iter() {
            let path: Vec<Key> = path.iter().cloned().collect();
            let (v, t) = super::extract_key(m, tree, &path)?;
            all.extend(v);
            tree = t;
        }
        Ok(Prod::new(LArray::from_vec(all), tree))
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.Trie.pushPending", erased = [0], red_arg(x1, x2))]
    pub fn trie_push_pending(t: Trie<Obj>, e: Obj) -> Trie<Obj> {
        super::trie_push_pending(t, e)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.pushRootCase", boxed)]
    pub fn push_root_case(
        r: &Roots,
        k: &Key,
        args: LArray<Expr>,
        cases: LArray<lean_types::lean::meta::lazy_discr_tree::PartialMatch>,
    ) -> LArray<lean_types::lean::meta::lazy_discr_tree::PartialMatch> {
        super::push_root_case(r, k, args, cases)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.ImportData.new", world, boxed)]
    pub fn import_data_new() -> ImportData {
        super::import_data_new()
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.Cache.empty")]
    pub fn cache_empty(ngen: NameGenerator) -> Cache {
        super::cache_empty(ngen)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.toFlat", erased = [0], world, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed)]
    pub fn to_flat(d: &ImportData, tree: PreDiscrTree<Obj>) -> InitResults<Obj> {
        super::to_flat(d, tree)
    }
    fn cache_ref(r: &Obj) -> LeanRef<Cache> {
        LeanRef::new(r.clone()).expect("cacheRef: an IO.Ref")
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.addConstImportData", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6, x7, x8, void), red_arg_boxed)]
    pub fn add_const_import_data(
        cctx: CoreContext,
        env: Environment,
        mod_name: Name,
        d: &ImportData,
        cache_ref_: &Obj,
        tree: PreDiscrTree<Obj>,
        act: Obj,
        c: AsyncConstantInfo,
    ) -> PreDiscrTree<Obj> {
        super::add_const_import_data(
            &cctx,
            &env,
            &mod_name,
            d,
            &cache_ref(cache_ref_),
            tree,
            &act,
            c,
        )
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.loadImportedModule", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6, x7, x8 borrowed, x9, void), red_arg_boxed)]
    pub fn load_imported_module(
        cctx: CoreContext,
        env: Environment,
        act: Obj,
        d: &ImportData,
        cache_ref_: &Obj,
        tree: PreDiscrTree<Obj>,
        mname: Name,
        mdata: &ModuleData,
        i: Nat,
    ) -> PreDiscrTree<Obj> {
        super::load_imported_module(
            &cctx,
            &env,
            &act,
            d,
            &cache_ref(cache_ref_),
            tree,
            &mname,
            mdata,
            nat_usize(&i),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.createImportedEnvironmentSeq", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, void), red_arg_boxed)]
    pub fn create_imported_environment_seq(
        cctx: CoreContext,
        ngen: NameGenerator,
        env: Environment,
        act: Obj,
        start: Nat,
        stop: &Nat,
    ) -> InitResults<Obj> {
        super::create_imported_environment_seq(
            &cctx,
            ngen,
            &env,
            &act,
            nat_usize(&start),
            nat_usize(stop),
        )
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.LazyDiscrTree.0.Lean.Meta.LazyDiscrTree.createImportedEnvironmentSeq.go", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6, x7, x8 borrowed, void), red_arg_boxed)]
    pub fn create_imported_environment_seq_go(
        cctx: CoreContext,
        env: Environment,
        act: Obj,
        d: &ImportData,
        cache_ref_: &Obj,
        tree: PreDiscrTree<Obj>,
        start: Nat,
        stop: &Nat,
    ) -> InitResults<Obj> {
        super::create_imported_environment_seq_go(
            &cctx,
            &env,
            &act,
            d,
            &cache_ref(cache_ref_),
            tree,
            nat_usize(&start),
            nat_usize(stop),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.createLocalPreDiscrTree", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5, void), red_arg_boxed)]
    pub fn create_local_pre_discr_tree(
        cctx: CoreContext,
        ngen: NameGenerator,
        env: Environment,
        d: &ImportData,
        act: Obj,
    ) -> PreDiscrTree<Obj> {
        super::create_local_pre_discr_tree(&cctx, ngen, &env, d, &act)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.createTreeCtx")]
    pub fn create_tree_ctx(ctx: CoreContext) -> CoreContext {
        super::create_tree_ctx(&ctx)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.findImportMatches", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn find_import_matches(
        m: &mut MetaM<'_>,
        r: &Obj,
        add_entry: Obj,
        dropped_keys: List<List<Key>>,
        constants_per_task: Nat,
        dropped_entries_ref: lean_types::Option<Obj>,
        ty: Expr,
    ) -> R<MatchResult<Obj>> {
        super::find_import_matches(
            m,
            r,
            &add_entry,
            &dropped_keys,
            &constants_per_task,
            &dropped_entries_ref,
            &ty,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.createModuleDiscrTree", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn create_module_discr_tree(
        core: &mut crate::core::rt::core_m::CoreM<'_>,
        entries_for_const: Obj,
    ) -> crate::core::rt::core_m::CoreResult<LazyDiscrTree<Obj>> {
        super::create_module_discr_tree(core, &entries_for_const)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.createModuleTreeRef", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn create_module_tree_ref(
        m: &mut MetaM<'_>,
        entries_for_const: Obj,
        dropped_keys: List<List<Key>>,
        dropped_entries_ref: lean_types::Option<Obj>,
    ) -> R<ModuleDiscrTreeRef<Obj>> {
        super::create_module_tree_ref(m, &entries_for_const, &dropped_keys, &dropped_entries_ref)
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.findModuleMatches", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn find_module_matches(
        m: &mut MetaM<'_>,
        module_ref: ModuleDiscrTreeRef<Obj>,
        ty: Expr,
    ) -> R<MatchResult<Obj>> {
        super::find_module_matches(m, &module_ref, &ty)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.findMatchesExt", erased = [0, 1], boxed, red_arg(x2, x3 borrowed, x4, x5, x6, x7, x8, x9, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
    pub fn find_matches_ext(
        m: &mut MetaM<'_>,
        module_tree_ref: ModuleDiscrTreeRef<Obj>,
        r: &Obj,
        add_entry: Obj,
        dropped_keys: List<List<Key>>,
        constants_per_task: Nat,
        dropped_entries_ref: lean_types::Option<Obj>,
        adjust_result: Obj,
        ty: Expr,
    ) -> R<LArray<Obj>> {
        super::find_matches_ext(
            m,
            &module_tree_ref,
            r,
            &add_entry,
            &dropped_keys,
            &constants_per_task,
            &dropped_entries_ref,
            &|j, v| Closure::cast_ref(&adjust_result).apply2(Nat::small(j).into_obj(), v.clone()),
            &ty,
        )
    }
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.findMatches", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn find_matches(
        m: &mut MetaM<'_>,
        r: &Obj,
        add_entry: Obj,
        dropped_keys: List<List<Key>>,
        constants_per_task: Nat,
        dropped_entries_ref: lean_types::Option<Obj>,
        ty: Expr,
    ) -> R<LArray<Obj>> {
        super::find_matches(
            m,
            r,
            &add_entry,
            &dropped_keys,
            &constants_per_task,
            &dropped_entries_ref,
            &ty,
        )
    }
    lean_obj::import! {
        /// `PreDiscrTree.append` and `InitResults.append` over their erased type argument: the
        /// instances' closures.
        pap fn pre_append_pap(alpha: Obj) -> Closure = "l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append" / 3;
        pap fn init_results_append_pap(alpha: Obj) -> Closure =
            "l_Lean_Meta_LazyDiscrTree_InitResults_append" / 3;
    }
    /// `PreDiscrTree.instAppend`: `⟨PreDiscrTree.append⟩`.
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.PreDiscrTree.instAppend", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn pre_inst_append() -> lean_types::init::prelude::Append<PreDiscrTree<Obj>> {
        Value::from_obj(pre_append_pap(Obj::boxed(0)).into_obj())
    }
    /// `InitResults.instAppend`: `⟨InitResults.append⟩`.
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.InitResults.instAppend", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn init_results_inst_append() -> lean_types::init::prelude::Append<InitResults<Obj>> {
        Value::from_obj(init_results_append_pap(Obj::boxed(0)).into_obj())
    }
    /// `instEmptyCollectionTrie`: `⟨.node #[] 0 {} #[]⟩`.
    #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.instEmptyCollectionTrie", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_empty_collection_trie() -> lean_types::init::core::EmptyCollection<Trie<Obj>> {
        let t: Trie<Obj> = Trie::mk(
            LArray::new(),
            Nat::small(0),
            empty_children(),
            LArray::new(),
        );
        Value::from_obj(t.into_obj())
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_meta_lazydiscrtree_key_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_LazyDiscrTree_Key_hash___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.LazyDiscrTree.Key.instHashable", module = "Lean.Meta.LazyDiscrTree")] pub c_l_lean_meta_lazydiscrtree_key_insthashable "Lean.Meta.LazyDiscrTree.Key.instHashable" = { obj(p_l_lean_meta_lazydiscrtree_key_hash_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "lazy_discr_tree/derived.rs"]
pub mod derived;
