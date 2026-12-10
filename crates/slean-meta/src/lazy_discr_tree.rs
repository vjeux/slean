//! Port of Lean v4.36.0's `src/Lean/Meta/LazyDiscrTree.lean` (Copyright Lean FRO, Apache 2.0)
//! on SAFETY.md's safe API, first part: the keys (`Key.hash`), the cloned key computation of
//! `DiscrTree` (`MatchClone.*`) and the paths of patterns and targets (`pushArgs`, `rootKey`,
//! `buildPath`, `patternPath`, `targetPath`). The tries, the match loop and the import-time
//! construction stay compiled.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::discr_tree::main as dt;
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::{LArray, Nat, Obj};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfo};
use lean_types::lean::meta::lazy_discr_tree::{Key, KeyApi as _, KeyView};
use slean_core::rt::views::*;
use slean_leanobj::statics::mix_hash;

type R<T> = MetaResult<T>;

slean_core::static_name! {
    N_NAT = "Nat";
}

fn nat_hash(n: &Nat) -> u64 {
    lean_containers::Key::key_hash(n)
}

/// `Key.hash k`.
pub fn key_hash(k: &Key) -> u64 {
    match k.view() {
        KeyView::Const { a0, a1 } => mix_hash(
            5237,
            mix_hash(lean_containers::Key::key_hash(a0), nat_hash(a1)),
        ),
        // `FVarId`'s derived `Hashable`: `mixHash 0 (hash name)`.
        KeyView::Fvar { a0, a1 } => mix_hash(
            3541,
            mix_hash(
                mix_hash(0, lean_containers::Key::key_hash(a0.name())),
                nat_hash(a1),
            ),
        ),
        KeyView::Lit { a0 } => mix_hash(1879, literal_hash(a0)),
        KeyView::Star => 7883,
        KeyView::Other => 2411,
        KeyView::Arrow => 17,
        KeyView::Proj { a0, a1, a2 } => mix_hash(
            nat_hash(a2),
            mix_hash(lean_containers::Key::key_hash(a0), nat_hash(a1)),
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
    }
}

/// `MatchClone.isNatOffset fName e` (`shouldAddAsStar`).
pub fn is_nat_offset(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
    dt::is_offset(m, f_name, e)
}

/// `MatchClone.elimLooseBVarsByBeta e`.
pub fn elim_loose_bvars_by_beta(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    use crate::transform::Step;
    let mut pre = |_: &mut slean_core::rt::core_m::CoreM<'_>,
                   e: &Expr|
     -> slean_core::rt::core_m::CoreResult<Step> {
        if !lc::expr::has_loose_b_vars(e) {
            Ok(Step::Done(e.clone()))
        } else if lc::expr::is_head_beta_target(e, false) {
            Ok(Step::Visit(lc::expr::head_beta(e.clone())))
        } else {
            Ok(Step::Continue(None))
        }
    };
    crate::transform::core_transform(
        m.core_mut(),
        e,
        &mut pre,
        &mut crate::transform::core_continue,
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
                if lc::reducibility_attrs::get_reducibility_status_core(env.clone(), c.clone())
                    == REDUCIBILITY_REDUCIBLE
                {
                    lc::meta::basic::throw_is_def_eq_stuck::<Obj>(m)?;
                } else if let Some(info) =
                    lc::meta::r#match::matcher_info::is_matcher_app_core_q(env.clone(), &e).get()
                {
                    let args = e.get_app_args();
                    let start = lc::meta::r#match::matcher_info::get_first_discr_pos(info)
                        .to_u64()
                        .unwrap_or(u64::MAX) as usize;
                    let num = info.num_discrs().to_u64().unwrap_or(u64::MAX) as usize;
                    for arg in args.iter().skip(start).take(num) {
                        if arg.has_expr_mvar() {
                            lc::meta::basic::throw_is_def_eq_stuck::<Obj>(m)?;
                        }
                    }
                } else if lc::monad_env::is_rec_core(env, c.clone()) {
                    lc::meta::basic::throw_is_def_eq_stuck::<Obj>(m)?;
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
            } else if lc::meta::basic::is_read_only_or_synthetic_opaque(m, mvar_id.clone())? {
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
            let b = if lc::expr::has_loose_b_vars(&b) {
                elim_loose_bvars_by_beta(m, &b)?
            } else {
                b
            };
            if lc::expr::has_loose_b_vars(&b) {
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
    if crate::discr_tree::basic::has_noindex_annotation(&e) {
        return Ok((Key::star(), todo));
    }
    let e = dt::reduce_dt(m, e, root)?;
    let f = e.get_app_fn().clone();
    let push =
        |m: &mut MetaM<'_>, k: Key, nargs: usize, mut todo: Vec<Expr>| -> R<(Key, Vec<Expr>)> {
            let info = crate::fun_info::get_fun_info(m, &f, Some(Nat::small(nargs)))?;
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
            let a = if lc::class::is_class(m.env(), &s) {
                crate::discr_tree::basic::mk_noindex_annotation(a)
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
                crate::imports::throw_error_meta(m, slean_core::m!("failed"))
            }
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (d, b) = (binder_type.clone(), body.clone());
            let b = if lc::expr::has_loose_b_vars(&b) {
                elim_loose_bvars_by_beta(m, &b)?
            } else {
                b
            };
            if lc::expr::has_loose_b_vars(&b) {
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

use lean_containers::hash_map::raw as hraw;
use lean_containers::key::KeyOps;
#[allow(unused_imports)]
use lean_types::lean::meta::lazy_discr_tree::{
    InitEntry, InitEntryApi as _, LazyDiscrTree, LazyDiscrTreeApi as _, MatchResult,
    MatchResultApi as _, PreDiscrTree, PreDiscrTreeApi as _, Trie, TrieApi as _,
};

/// `Key`'s `Hashable` (`Key.hash`) and derived `BEq`.
struct KeyOpsImpl;

impl KeyOps for KeyOpsImpl {
    fn hash(&self, k: &Obj) -> u64 {
        key_hash(Key::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        lc::meta::lazy_discr_tree::beq(Key::cast_ref(a), Key::cast_ref(b))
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
    let roots = d.roots().clone();
    let mut tries: Vec<LArray<Obj>> = d.tries().iter().cloned().collect();
    match roots_get(&roots, &k) {
        None => {
            let roots = roots_insert(roots, k, tries.len());
            tries.push(f(LArray::new()));
            PreDiscrTree::mk(roots, LArray::from_vec(tries))
        }
        Some(i) => {
            if i < tries.len() {
                let t = std::mem::replace(&mut tries[i], LArray::new());
                tries[i] = f(t);
            }
            PreDiscrTree::mk(roots, LArray::from_vec(tries))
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
    let mut tries: Vec<Trie<Obj>> =
        vec![lc::meta::lazy_discr_tree::inst_inhabited_trie_default::<Obj>()];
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
                // `fun x y => x ++ y` applied as `f ya[yi]! d[k]`.
                let mut v: Vec<Obj> = ys.iter().cloned().collect();
                v.extend(xs.iter().cloned());
                LArray::from_vec(v)
            } else {
                // `fun y x => x ++ y`.
                let mut v: Vec<Obj> = xs.iter().cloned().collect();
                v.extend(ys.iter().cloned());
                LArray::from_vec(v)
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
        lean_calls::init::prelude::panic_core(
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
    if !lc::private_name::is_private_name(decl_name) {
        return false;
    }
    match lc::environment::get_module_idx_for_q(env, decl_name).get() {
        Some(idx) => {
            let header = lc::environment::header(env);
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
    !crate::completion_name::allow_completion(env, decl_name)
        || *decl_name == *N_SORRY_AX.get()
        || (lc::data::name::is_internal_detail(decl_name.clone())
            && !is_accessible_private_name(env, decl_name))
        || matches!(decl_name.view(), NameView::Str { str: s, .. } if s.as_str() == "inj")
        || matches!(decl_name.view(), NameView::Str { str: s, .. } if s.as_str() == "noConfusionType")
}

slean_core::static_name! {
    N_SORRY_AX = "sorryAx";
}

// ---------------------------------------------------------------------------------------------
// The match monad (`MatchM α := StateRefT (Array (Trie α)) MetaM`), as a Rust state

type Children = Roots;
type Entry = lean_types::Prod<
    LArray<Expr>,
    lean_types::Prod<lean_types::Prod<LocalContext, LArray<LocalInstance>>, Obj>,
>;

struct Tries {
    tries: Vec<Trie<Obj>>,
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
            self.tries[c] = v;
        }
    }
    /// `newTrie e`.
    fn new_trie(&mut self, e: Obj) -> usize {
        let sz = self.tries.len();
        self.tries.push(Trie::mk(
            LArray::new(),
            Nat::small(0),
            empty_children(),
            LArray::from_vec(vec![e]),
        ));
        sz
    }
    /// `addLazyEntryToTrie i e`.
    fn add_lazy_entry(&mut self, i: usize, e: Obj) {
        if i < self.tries.len() {
            let t = self.tries[i].clone();
            let pending = t.pending().clone().push(e);
            self.tries[i] = Trie::mk(
                t.values().clone(),
                t.star().clone(),
                t.children().clone(),
                pending,
            );
        }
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
    if lc::meta::lazy_discr_tree::beq(&k, &Key::star()) {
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
        lc::meta::lazy_discr_tree::inst_inhabited_trie_default::<Obj>(),
    );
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
        tries: d.tries().iter().cloned().collect(),
    };
    let r = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Reducible,
        |m| f(m, &mut st),
    )?;
    Ok((
        r,
        LazyDiscrTree::mk(LArray::from_vec(st.tries), d.roots().clone()),
    ))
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
                next = if lc::meta::lazy_discr_tree::beq(k, &Key::star()) {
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
                next = if lc::meta::lazy_discr_tree::beq(k, &Key::star()) {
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

/// `InitResults.append x y`.
pub fn init_results_append(
    x: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
    y: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
) -> lean_types::lean::meta::lazy_discr_tree::InitResults<Obj> {
    use lean_types::lean::meta::lazy_discr_tree::{InitResults, InitResultsApi as _};
    let tree = pre_append(x.tree().clone(), y.tree().clone());
    let mut errs: Vec<_> = x.errors().iter().cloned().collect();
    errs.extend(y.errors().iter().cloned());
    InitResults::mk(tree, LArray::from_vec(errs))
}

/// The compiled entries.
pub mod exports {
    use super::*;
    use lean_types::Prod;

    fn pair(r: (Key, Vec<Expr>)) -> Prod<Key, LArray<Expr>> {
        Prod::new(r.0, LArray::from_vec(r.1))
    }

    pub fn key_hash(k: &Key) -> u64 {
        super::key_hash(k)
    }
    pub fn ignore_arg(m: &mut MetaM<'_>, a: Expr, i: &Nat, infos: &LArray<ParamInfo>) -> R<bool> {
        dt::ignore_arg(m, &a, i.to_u64().unwrap_or(u64::MAX) as usize, infos)
    }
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
    pub fn is_numeral(e: Expr) -> bool {
        dt::is_numeral(&e)
    }
    pub fn to_nat_lit_q(e: Expr) -> lean_types::Option<Literal> {
        lean_types::Option::from_option(dt::to_nat_lit(&e))
    }
    pub fn is_nat_type(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        dt::is_nat_type(m, e)
    }
    pub fn is_nat_offset(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
        super::is_nat_offset(m, f_name, e)
    }
    pub fn should_add_as_star(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> R<bool> {
        super::is_nat_offset(m, f_name, e)
    }
    pub fn elim_loose_bvars_by_beta(
        m: &mut slean_core::rt::core_m::CoreM<'_>,
        e: Expr,
    ) -> slean_core::rt::core_m::CoreResult<Expr> {
        use crate::transform::Step;
        let mut pre = |_: &mut slean_core::rt::core_m::CoreM<'_>,
                       e: &Expr|
         -> slean_core::rt::core_m::CoreResult<Step> {
            if !lc::expr::has_loose_b_vars(e) {
                Ok(Step::Done(e.clone()))
            } else if lc::expr::is_head_beta_target(e, false) {
                Ok(Step::Visit(lc::expr::head_beta(e.clone())))
            } else {
                Ok(Step::Continue(None))
            }
        };
        crate::transform::core_transform(m, &e, &mut pre, &mut crate::transform::core_continue)
    }
    pub fn get_key_args(
        m: &mut MetaM<'_>,
        e: Expr,
        is_match: bool,
        root: bool,
    ) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::get_key_args(m, e, is_match, root)?))
    }
    pub fn get_match_key_args(
        m: &mut MetaM<'_>,
        e: Expr,
        root: bool,
    ) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::get_key_args(m, e, true, root)?))
    }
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
    pub fn root_key(m: &mut MetaM<'_>, e: Expr) -> R<Prod<Key, LArray<Expr>>> {
        Ok(pair(super::push_args(m, true, Vec::with_capacity(8), e)?))
    }
    pub fn pattern_path(m: &mut MetaM<'_>, e: Expr) -> R<LArray<Key>> {
        Ok(LArray::from_vec(super::pattern_path(m, &e)?))
    }
    pub fn target_path(m: &mut MetaM<'_>, e: Expr) -> R<LArray<Key>> {
        Ok(LArray::from_vec(super::target_path(m, &e)?))
    }
    pub fn match_result_push(r: MatchResult<Obj>, score: &Nat, e: LArray<Obj>) -> MatchResult<Obj> {
        super::match_result_push(r, score.to_u64().unwrap_or(u64::MAX) as usize, e)
    }
    pub fn match_result_size(mr: &MatchResult<Obj>) -> Nat {
        Nat::small(super::match_result_size(mr))
    }
    pub fn append_results(mr: &MatchResult<Obj>, a: LArray<Obj>) -> LArray<Obj> {
        super::append_results_aux(mr, a, &|_, v| v.clone())
    }
    pub fn append_results_aux(mr: MatchResult<Obj>, a: LArray<Obj>, f: Obj) -> LArray<Obj> {
        super::append_results_aux(&mr, a, &|j, v| {
            lean_obj::closure::Closure::cast_ref(&f).apply2(Nat::small(j).into_obj(), v.clone())
        })
    }
    pub fn pre_modify_at(d: PreDiscrTree<Obj>, k: Key, f: Obj) -> PreDiscrTree<Obj> {
        super::pre_modify_at(d, k, &|a| {
            LArray::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(a.into_obj()))
        })
    }
    pub fn pre_push(d: PreDiscrTree<Obj>, k: Key, e: Obj) -> PreDiscrTree<Obj> {
        super::pre_push(d, k, e)
    }
    pub fn pre_to_lazy(d: PreDiscrTree<Obj>) -> LazyDiscrTree<Obj> {
        super::pre_to_lazy(&d)
    }
    pub fn pre_append(x: PreDiscrTree<Obj>, y: PreDiscrTree<Obj>) -> PreDiscrTree<Obj> {
        super::pre_append(x, y)
    }
    pub fn init_entry_from_expr(m: &mut MetaM<'_>, expr: Expr, value: Obj) -> R<InitEntry<Obj>> {
        super::init_entry_from_expr(m, &expr, value)
    }
    pub fn init_entry_mk_sub_entry(
        m: &mut MetaM<'_>,
        e: InitEntry<Obj>,
        idx: &Nat,
        value: Obj,
    ) -> R<InitEntry<Obj>> {
        super::init_entry_mk_sub_entry(m, &e, idx.to_u64().unwrap_or(u64::MAX) as usize, value)
    }
    pub fn is_accessible_private_name(env: &Environment, decl_name: &Name) -> bool {
        super::is_accessible_private_name(env, decl_name)
    }
    pub fn blacklist_insertion(env: Environment, decl_name: Name) -> bool {
        super::blacklist_insertion(&env, &decl_name)
    }
    pub fn init_results_append(
        x: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
        y: lean_types::lean::meta::lazy_discr_tree::InitResults<Obj>,
    ) -> lean_types::lean::meta::lazy_discr_tree::InitResults<Obj> {
        super::init_results_append(x, y)
    }
    pub fn drop_key(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        path: List<Key>,
    ) -> R<LazyDiscrTree<Obj>> {
        let path: Vec<Key> = path.iter().cloned().collect();
        super::drop_key(m, t, &path)
    }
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
    pub fn get_match(
        m: &mut MetaM<'_>,
        d: LazyDiscrTree<Obj>,
        e: Expr,
    ) -> R<Prod<MatchResult<Obj>, LazyDiscrTree<Obj>>> {
        let (r, d) = super::get_match(m, &d, &e)?;
        Ok(Prod::new(r, d))
    }
    pub fn extract_key(
        m: &mut MetaM<'_>,
        t: LazyDiscrTree<Obj>,
        path: List<Key>,
    ) -> R<Prod<LArray<Obj>, LazyDiscrTree<Obj>>> {
        let path: Vec<Key> = path.iter().cloned().collect();
        let (v, t) = super::extract_key(m, t, &path)?;
        Ok(Prod::new(LArray::from_vec(v), t))
    }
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
}
