//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Primitives.lean`
//! (Copyright Lean FRO, Apache 2.0): `TaggedDoc` constructors, range tagging, metadata
//! (`Sticky`, `SelfDelimited`, `RawFallback`, `PseudoAligned`, `PseudoDedented`),
//! `combine`, `stickyCombine`, `SepArray`, and `withStickyAlt`.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::fmt::core_basic::{self as cb, FillSep, FmtDoc};
use crate::fmt::error::R;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::fmt::core::basic::Assertion;
use lean_types::lean::fmt::fmt_m::attribute::{
    BacktrackableState, BacktrackableStateApi as _, MetaData, MetaDataApi as _, RangeKind,
    StateApi as _, TaggedDoc, TaggedDocApi as _,
};
use lean_types::lean::fmt::fmt_m::primitives::{
    PseudoDedented, PseudoDedentedApi as _, RawFallback, RawFallbackApi as _, Sticky,
    StickyApi as _, StickynessKind,
};
use lean_types::lean::syntax::Range;
use lean_types::monad::FmtM;
use lean_types::{Boxed, BoxedApi as _, List, ListApi as _, OptionApi as _, Prod, ProdApi as _};
use slean_rt::containers::hash_map::HashMapExt as _;

pub const MULTI_LINE_RAW_TAG_ID: u64 = 0;
pub const FIRST_SYNTAX_TAG_ID: u64 = 1;

crate::static_name! {
    N_STICKY = "Lean.Fmt.TaggedDoc.Sticky";
    N_SELF_DELIMITED = "Lean.Fmt.TaggedDoc.SelfDelimited";
    N_RAW_FALLBACK = "Lean.Fmt.TaggedDoc.RawFallback";
    N_PSEUDO_ALIGNED = "Lean.Fmt.TaggedDoc.PseudoAligned";
    N_PSEUDO_DEDENTED = "Lean.Fmt.TaggedDoc.PseudoDedented";
}

pub fn untagged(doc: FmtDoc) -> TaggedDoc {
    TaggedDoc::mk(doc, List::nil())
}

pub fn syntax_range(stx: &Syntax) -> Option<Range> {
    crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()
}

pub fn tagged_with_range(
    m: &mut FmtM<'_>,
    doc: FmtDoc,
    range: Range,
    kind: RangeKind,
) -> TaggedDoc {
    let mut out = untagged(cb::doc_failure());
    m.modify_state(|s| {
        let tag_id = s.fresh_tag_id().clone();
        let next_tag = tag_id.add(&Nat::small(1));
        let bs = s.to_backtrackable_state().clone();
        let tags = bs.tags().clone();
        let new_val = match tags.get(&range) {
            None => Prod::new(LArray::from_vec(vec![tag_id.clone()]), Boxed::new(kind)),
            Some(existing) => Prod::new(
                existing.fst().clone().push(tag_id.clone()),
                existing.snd().clone(),
            ),
        };
        let tags = tags.insert(range, new_val);
        out = untagged(cb::doc_tagged(tag_id, doc));
        s.with_fresh_tag_id(next_tag)
            .with_to_backtrackable_state(BacktrackableState::mk(tags))
    });
    out
}

pub fn tagged_text(m: &mut FmtM<'_>, doc: FmtDoc, r: &Syntax) -> TaggedDoc {
    match syntax_range(r) {
        Some(range) => tagged_with_range(m, doc, range, RangeKind::Text),
        None => untagged(doc),
    }
}

pub fn tagged_node(m: &mut FmtM<'_>, doc: FmtDoc, r: &Syntax) -> TaggedDoc {
    match syntax_range(r) {
        Some(range) => tagged_with_range(m, doc, range, RangeKind::Node),
        None => untagged(doc),
    }
}

pub fn tagged_raw(m: &mut FmtM<'_>, doc: FmtDoc, r: &Syntax) -> TaggedDoc {
    match syntax_range(r) {
        Some(range) => tagged_with_range(m, doc, range, RangeKind::Raw),
        None => untagged(doc),
    }
}

pub fn tagged_whitespace(m: &mut FmtM<'_>, doc: FmtDoc, range: Range) -> TaggedDoc {
    tagged_with_range(m, doc, range, RangeKind::Whitespace)
}

pub fn is_tagged(d: &TaggedDoc) -> bool {
    d.doc().as_obj().tag() == Some(3)
}

pub fn mark_multi_line_raw(d: TaggedDoc) -> TaggedDoc {
    let doc = cb::doc_tagged(Nat::small(MULTI_LINE_RAW_TAG_ID as usize), d.doc().clone());
    d.with_doc(doc)
}

pub fn tag(m: &mut FmtM<'_>, d: TaggedDoc, r: &Syntax) -> TaggedDoc {
    if is_tagged(&d) {
        return d;
    }
    let meta = d.meta_data().clone();
    let t = tagged_node(m, d.doc().clone(), r);
    t.with_meta_data(meta)
}

// ---- Dynamic metadata helpers ----

/// `TaggedDoc.getMetaData? α d`: the value of `d`'s metadata of type `type_name` (`TypeName α`).
pub fn get_meta_data_q(d: &TaggedDoc, type_name: &Name) -> Option<Obj> {
    for md in d.meta_data().iter() {
        let c = md.v().ctor().expect("Dynamic");
        if Name::cast_ref(c.field(0)) == type_name {
            return Some(c.field(1).clone());
        }
    }
    None
}

/// `TaggedDoc.addMetaData d v propagate`: `v`, of type `type_name` (`TypeName α`), added to
/// `d`'s metadata.
pub fn add_meta_data(
    d: TaggedDoc,
    type_name: Name,
    val: Obj,
    propagate: impl Fn(Obj, &Closure) -> Obj + 'static,
) -> TaggedDoc {
    let tn = type_name.clone();
    let prop_cl = Closure::from_fn_local(2, move |args| {
        let c = args[0].ctor().expect("Dynamic");
        let f_cl = Closure::from_obj(args[1].clone());
        let new_val = propagate(c.field(1).clone(), &f_cl);
        Obj::new_ctor(0, [tn.clone().into_obj(), new_val], 0).finish()
    })
    .into_obj();
    let dyn_obj = Obj::new_ctor(0, [type_name.into_obj(), val], 0).finish();
    let md = MetaData::mk(dyn_obj, prop_cl);
    let new_list = List::cons(md, d.meta_data().clone());
    d.with_meta_data(new_list)
}

pub fn propagate_meta_data(d: TaggedDoc, f: impl Fn(FmtDoc) -> FmtDoc + 'static) -> TaggedDoc {
    let new_doc = f(d.doc().clone());
    let f_rc = std::rc::Rc::new(f);
    let f_cl = Closure::from_fn_local(1, move |args| {
        f_rc(FmtDoc::from_obj(args[0].clone())).into_obj()
    })
    .into_obj();
    let new_meta: Vec<MetaData> = d
        .meta_data()
        .iter()
        .map(|md| {
            let prop = md.propagate().clone();
            let nv = Closure::from_obj(prop.clone()).apply(vec![md.v().clone(), f_cl.clone()]);
            MetaData::mk(nv, prop)
        })
        .collect();
    TaggedDoc::mk(new_doc, List::from_vec(new_meta))
}

pub fn propagate_array_meta_data(
    ds: &[TaggedDoc],
    f: impl FnOnce(&[FmtDoc]) -> FmtDoc,
) -> TaggedDoc {
    if ds.len() == 1 {
        ds[0].clone()
    } else {
        let docs: Vec<FmtDoc> = ds.iter().map(|d| d.doc().clone()).collect();
        untagged(f(&docs))
    }
}

// ---- Core TaggedDoc constructors & combinators ----

pub fn failure() -> TaggedDoc {
    untagged(cb::doc_failure())
}
pub fn newline(flattened: &str) -> TaggedDoc {
    untagged(cb::doc_newline(LString::new(flattened)))
}
pub fn nl() -> TaggedDoc {
    untagged(cb::doc_nl())
}
pub fn brk() -> TaggedDoc {
    untagged(cb::doc_break())
}
pub fn hard_nl() -> TaggedDoc {
    untagged(cb::doc_hard_nl())
}
pub fn text(m: &mut FmtM<'_>, s: &str, r: &Syntax) -> TaggedDoc {
    tagged_text(m, cb::doc_text(LString::new(s)), r)
}
pub fn untagged_text(s: &str) -> TaggedDoc {
    untagged(cb::doc_text(LString::new(s)))
}
pub fn empty() -> TaggedDoc {
    untagged(cb::doc_empty())
}
pub fn space() -> TaggedDoc {
    untagged(cb::doc_text(LString::new(" ")))
}
pub fn nested(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_nested)
}
pub fn hard_nested(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_hard_nested)
}
pub fn doubly_nested(d: TaggedDoc) -> TaggedDoc {
    hard_nested(nested(d))
}
pub fn aligned(d: TaggedDoc) -> TaggedDoc {
    // Deliberately does not propagate metadata (see Primitives.lean:123).
    untagged(cb::doc_aligned(d.doc().clone()))
}
pub fn unflattenable(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_unflattenable)
}
pub fn flattened(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_flattened)
}
pub fn maybe_flattened(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_maybe_flattened)
}
pub fn unindented(d: TaggedDoc, only_non_cumulative: bool) -> TaggedDoc {
    propagate_meta_data(d, move |doc| cb::doc_unindented(only_non_cumulative, doc))
}
pub fn final_doc(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_final)
}
pub fn initial_doc(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_initial)
}
pub fn free(d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, cb::doc_free)
}
pub fn guarded(p: Assertion, d: TaggedDoc) -> TaggedDoc {
    propagate_meta_data(d, move |doc| cb::doc_guarded(p.clone(), doc))
}
pub fn with_failure_fallback_penalty(d: TaggedDoc, amount: usize) -> TaggedDoc {
    let c = cb::cost_of_failure_fallback_penalty(amount);
    propagate_meta_data(d, move |doc| cb::doc_costing(c.clone(), doc))
}
pub fn with_overflow_fallback_penalty(d: TaggedDoc, amount: usize) -> TaggedDoc {
    let c = cb::cost_of_overflow_fallback_penalty(amount);
    propagate_meta_data(d, move |doc| cb::doc_costing(c.clone(), doc))
}
pub fn with_height_fallback_penalty(d: TaggedDoc, amount: usize) -> TaggedDoc {
    let c = cb::cost_of_height_fallback_penalty(amount);
    propagate_meta_data(d, move |doc| cb::doc_costing(c.clone(), doc))
}
pub fn either(a: TaggedDoc, b: TaggedDoc) -> TaggedDoc {
    untagged(cb::doc_either(a.doc().clone(), b.doc().clone()))
}
pub fn one_of(ds: &[TaggedDoc]) -> TaggedDoc {
    propagate_array_meta_data(ds, cb::doc_one_of)
}
pub fn fallback_on_failure(d: TaggedDoc, fallback: TaggedDoc) -> TaggedDoc {
    one_of(&[d, with_failure_fallback_penalty(fallback, 1)])
}
pub fn fallback_on_overflow(d: TaggedDoc, fallback: TaggedDoc) -> TaggedDoc {
    one_of(&[d, with_overflow_fallback_penalty(fallback, 1)])
}
pub fn fallback_on_height(d: TaggedDoc, fallback: TaggedDoc) -> TaggedDoc {
    one_of(&[d, with_height_fallback_penalty(fallback, 1)])
}
pub fn soft_space() -> TaggedDoc {
    one_of(&[space(), hard_nl()])
}
pub fn append(a: TaggedDoc, b: TaggedDoc) -> TaggedDoc {
    if is_always_empty(&a) {
        b
    } else if is_always_empty(&b) {
        a
    } else {
        untagged(cb::doc_append(a.doc().clone(), b.doc().clone()))
    }
}
pub fn join(ds: &[TaggedDoc]) -> TaggedDoc {
    propagate_array_meta_data(ds, cb::doc_join)
}
pub fn join_using(sep: &TaggedDoc, ds: &[TaggedDoc]) -> TaggedDoc {
    propagate_array_meta_data(ds, |docs| cb::doc_join_using(sep.doc(), docs))
}
pub fn fill_with(ds: &[TaggedDoc], sep: impl Fn(usize) -> FillSep<TaggedDoc>) -> TaggedDoc {
    propagate_array_meta_data(ds, |docs| {
        cb::doc_fill_with(docs, |i| {
            let s = sep(i);
            FillSep {
                flat: s.flat.doc().clone(),
                broken: s.broken.doc().clone(),
            }
        })
    })
}
pub fn fill(ds: &[TaggedDoc]) -> TaggedDoc {
    propagate_array_meta_data(ds, cb::doc_fill)
}
pub fn fill_wrapping(ds: &[TaggedDoc], wrap: impl Fn(TaggedDoc) -> TaggedDoc) -> TaggedDoc {
    propagate_array_meta_data(ds, |docs| {
        cb::doc_fill_wrapping(docs, |d| wrap(untagged(d)).doc().clone())
    })
}
pub fn fill_using_space(ds: &[TaggedDoc]) -> TaggedDoc {
    propagate_array_meta_data(ds, cb::doc_fill_using_space)
}
pub fn fill_using_space_wrapping(
    ds: &[TaggedDoc],
    wrap: impl Fn(TaggedDoc) -> TaggedDoc,
) -> TaggedDoc {
    propagate_array_meta_data(ds, |docs| {
        cb::doc_fill_using_space_wrapping(docs, |d| wrap(untagged(d)).doc().clone())
    })
}
pub fn fill_using_space_with_soft_boundaries(dss: &[Vec<TaggedDoc>]) -> TaggedDoc {
    let flat_len: usize = dss.iter().map(|g| g.len()).sum();
    if flat_len == 1 {
        for g in dss {
            if let Some(d) = g.first() {
                return d.clone();
            }
        }
    }
    let penalty = cb::cost_of_height_fallback_penalty(1);
    let doc_groups: Vec<Vec<FmtDoc>> = dss
        .iter()
        .map(|g| g.iter().map(|d| d.doc().clone()).collect())
        .collect();
    untagged(cb::doc_fill_using_space_with_soft_boundaries(
        &penalty,
        &doc_groups,
    ))
}
pub fn fill_some_using_space(ds: &[(TaggedDoc, bool)]) -> TaggedDoc {
    if ds.len() == 1 {
        return ds[0].0.clone();
    }
    let pairs: Vec<(FmtDoc, bool)> = ds.iter().map(|(d, a)| (d.doc().clone(), *a)).collect();
    untagged(cb::doc_fill_some_using_space(&pairs))
}
pub fn fill_some_using_space_wrapping(
    ds: &[(TaggedDoc, bool)],
    wrap: impl Fn(TaggedDoc) -> TaggedDoc,
) -> TaggedDoc {
    if ds.len() == 1 {
        return ds[0].0.clone();
    }
    let pairs: Vec<(FmtDoc, bool)> = ds.iter().map(|(d, a)| (d.doc().clone(), *a)).collect();
    untagged(cb::doc_fill_some_using_space_wrapping(&pairs, |d| {
        wrap(untagged(d)).doc().clone()
    }))
}

pub fn is_always_empty(d: &TaggedDoc) -> bool {
    cb::doc_is_always_empty(d.doc())
}
pub fn is_always_non_empty(d: &TaggedDoc) -> bool {
    cb::doc_is_always_non_empty(d.doc())
}
pub fn is_compound_atomic(d: &TaggedDoc) -> bool {
    cb::doc_is_compound_atomic(d.doc())
}
pub fn is_atomic(d: &TaggedDoc) -> bool {
    cb::doc_is_atomic(d.doc())
}

// ---- Metadata: Sticky, SelfDelimited, RawFallback, PseudoAligned, PseudoDedented ----

pub fn sticky(non_sticky: TaggedDoc, sticky_variant: TaggedDoc, kind: StickynessKind) -> TaggedDoc {
    let val = Sticky::mk(sticky_variant, kind).into_obj();
    add_meta_data(non_sticky, N_STICKY.get().clone(), val, |v, f| {
        let s = Sticky::from_obj(v);
        let f_cl = f.clone();
        let sv = propagate_meta_data(s.sticky_variant().clone(), move |d| {
            FmtDoc::from_obj(f_cl.apply1(d.into_obj()))
        });
        Sticky::mk(sv, s.kind()).into_obj()
    })
}

pub fn get_sticky_q(doc: &TaggedDoc) -> Option<Sticky> {
    get_meta_data_q(doc, N_STICKY.get()).map(Sticky::from_obj)
}

pub fn get_stickyness_kind_q(doc: &TaggedDoc) -> Option<StickynessKind> {
    get_sticky_q(doc).map(|s| s.kind())
}

pub fn propagate_stickyness(
    inner: TaggedDoc,
    f: impl Fn(TaggedDoc) -> TaggedDoc,
    kind_q: Option<StickynessKind>,
) -> TaggedDoc {
    let sticky_inner = get_sticky_q(&inner);
    let non_sticky_outer = f(inner);
    let Some(si) = sticky_inner else {
        return non_sticky_outer;
    };
    let sticky_outer = f(si.sticky_variant().clone());
    let kind = kind_q.unwrap_or_else(|| si.kind());
    sticky(non_sticky_outer, sticky_outer, kind)
}

#[derive(Clone, Copy, Debug)]
pub enum WithStickyAltConfig {
    Coequal,
    PreferUnsticky,
    PreferSticky { allow_flattening: bool },
}

impl WithStickyAltConfig {
    pub fn of_sticky(s: &Sticky, allow_flattening: bool) -> Self {
        match s.kind() {
            StickynessKind::Coequal => Self::Coequal,
            StickynessKind::PreferSticky => Self::PreferSticky { allow_flattening },
            StickynessKind::PreferUnsticky => Self::PreferUnsticky,
        }
    }
}

pub fn with_sticky_alt(
    doc: TaggedDoc,
    sticky_doc: TaggedDoc,
    cfg: WithStickyAltConfig,
) -> TaggedDoc {
    match cfg {
        WithStickyAltConfig::Coequal => one_of(&[unflattenable(sticky_doc), doc]),
        WithStickyAltConfig::PreferUnsticky => one_of(&[
            doc,
            with_height_fallback_penalty(unflattenable(sticky_doc), 1),
        ]),
        WithStickyAltConfig::PreferSticky {
            allow_flattening: true,
        } => one_of(&[
            unflattenable(sticky_doc),
            flattened(doc.clone()),
            with_overflow_fallback_penalty(doc, 1),
        ]),
        WithStickyAltConfig::PreferSticky {
            allow_flattening: false,
        } => one_of(&[
            unflattenable(sticky_doc),
            with_overflow_fallback_penalty(doc, 1),
        ]),
    }
}

pub struct Sep {
    pub s: TaggedDoc,
    pub wrap: Box<dyn Fn(TaggedDoc) -> TaggedDoc>,
}

impl Sep {
    pub fn plain(s: TaggedDoc) -> Self {
        Self {
            s,
            wrap: Box::new(|d| d),
        }
    }
    pub fn wrapped(s: TaggedDoc, wrap: impl Fn(TaggedDoc) -> TaggedDoc + 'static) -> Self {
        Self {
            s,
            wrap: Box::new(wrap),
        }
    }
}

pub struct Component {
    pub sep_before: Option<Sep>,
    pub doc: Option<TaggedDoc>,
    pub sep_after: Option<Sep>,
}

impl Component {
    pub fn of(doc: Option<TaggedDoc>) -> Self {
        Self {
            sep_before: None,
            doc,
            sep_after: None,
        }
    }
    pub fn some(doc: TaggedDoc) -> Self {
        Self::of(Some(doc))
    }
    pub fn with_sep_before(doc: Option<TaggedDoc>, sep: Sep) -> Self {
        Self {
            sep_before: Some(sep),
            doc,
            sep_after: None,
        }
    }
    pub fn with_sep_after(doc: Option<TaggedDoc>, sep: Sep) -> Self {
        Self {
            sep_before: None,
            doc,
            sep_after: Some(sep),
        }
    }
}

pub fn combine(cs: Vec<Component>) -> TaggedDoc {
    let mut entries: Vec<(Option<Sep>, TaggedDoc, Option<Sep>)> = cs
        .into_iter()
        .filter_map(|c| {
            let d = c.doc?;
            if is_always_empty(&d) {
                None
            } else {
                Some((c.sep_before, d, c.sep_after))
            }
        })
        .collect();
    if entries.is_empty() {
        return empty();
    }
    if entries.len() == 1 {
        return entries.pop().unwrap().1;
    }
    entries[0].0 = None;
    let last = entries.len() - 1;
    entries[last].2 = None;
    for i in 0..last {
        if entries[i].2.is_some() && entries[i + 1].0.is_some() {
            entries[i].2 = None;
        }
    }
    for i in 0..last {
        if let Some(sep) = entries[i].2.take() {
            entries[i + 1].0 = Some(sep);
        }
    }
    let mut combined = empty();
    for (sep_before, doc, _) in entries.into_iter().rev() {
        match sep_before {
            None => combined = append(doc, combined),
            Some(sep) => {
                let separated = append(sep.s, doc);
                combined = append(separated, combined);
                combined = (sep.wrap)(combined);
            }
        }
    }
    combined
}

pub fn sticky_combine(
    lhs: TaggedDoc,
    sep_doc: TaggedDoc,
    wrap: impl Fn(TaggedDoc) -> TaggedDoc + Clone + 'static,
    rhs: TaggedDoc,
    allow_flattening: bool,
) -> TaggedDoc {
    let sticky_rhs = get_sticky_q(&rhs);
    let non_sticky = combine(vec![
        Component::with_sep_after(Some(lhs.clone()), Sep::wrapped(sep_doc, wrap.clone())),
        Component::some(rhs),
    ]);
    let Some(sr) = sticky_rhs else {
        return non_sticky;
    };
    let sticky_doc = combine(vec![
        Component::with_sep_after(Some(lhs), Sep::wrapped(space(), wrap)),
        Component::some(sr.sticky_variant().clone()),
    ]);
    with_sticky_alt(
        non_sticky,
        sticky_doc,
        WithStickyAltConfig::of_sticky(&sr, allow_flattening),
    )
}

pub fn with_position(body: TaggedDoc) -> TaggedDoc {
    aligned(body)
}

#[derive(Clone)]
pub struct SepArray {
    pub elems_and_seps: Vec<TaggedDoc>,
}

impl SepArray {
    pub fn new(elems_and_seps: Vec<TaggedDoc>) -> Self {
        Self { elems_and_seps }
    }
    pub fn map_elems(mut self, f: impl Fn(TaggedDoc) -> TaggedDoc) -> Self {
        for (i, d) in self.elems_and_seps.iter_mut().enumerate() {
            if i % 2 == 0 {
                let cur = std::mem::replace(d, empty());
                *d = f(cur);
            }
        }
        self
    }
    pub fn push_elem(mut self, sep: &str, elem: TaggedDoc) -> Self {
        if self.elems_and_seps.len() % 2 == 0 {
            self.elems_and_seps.push(elem);
        } else {
            self.elems_and_seps.push(untagged_text(sep));
            self.elems_and_seps.push(elem);
        }
        self
    }
    pub fn num_elems(&self) -> usize {
        (self.elems_and_seps.len() + 1) / 2
    }
}

pub fn mk_self_delimited(doc: TaggedDoc, is_bracketed: bool) -> TaggedDoc {
    add_meta_data(
        doc,
        N_SELF_DELIMITED.get().clone(),
        Obj::boxed(usize::from(is_bracketed)),
        |v, _| v,
    )
}

pub fn is_self_delimited(doc: &TaggedDoc) -> bool {
    get_meta_data_q(doc, N_SELF_DELIMITED.get()).is_some()
}

pub fn is_bracketed(doc: &TaggedDoc) -> bool {
    get_meta_data_q(doc, N_SELF_DELIMITED.get())
        .map(|o| o.unbox() == Some(1))
        .unwrap_or(false)
}

pub fn mk_raw_fallback(doc: TaggedDoc) -> TaggedDoc {
    add_meta_data(
        doc,
        N_RAW_FALLBACK.get().clone(),
        RawFallback::mk_().into_obj(),
        |v, _| v,
    )
}

pub fn is_raw_fallback(doc: &TaggedDoc) -> bool {
    get_meta_data_q(doc, N_RAW_FALLBACK.get()).is_some()
}

pub fn pseudo_aligned(doc: TaggedDoc, must_be_respected: bool) -> TaggedDoc {
    add_meta_data(
        doc,
        N_PSEUDO_ALIGNED.get().clone(),
        Obj::boxed(usize::from(must_be_respected)),
        |v, _| v,
    )
}

/// Returns `Some(must_be_respected)` if `doc` carries `PseudoAligned` metadata.
pub fn get_pseudo_aligned_q(doc: &TaggedDoc) -> Option<bool> {
    get_meta_data_q(doc, N_PSEUDO_ALIGNED.get()).map(|o| o.unbox() == Some(1))
}

pub fn needs_app_brackets(doc: &TaggedDoc) -> bool {
    is_raw_fallback(doc) || (!is_compound_atomic(doc) && !is_self_delimited(doc))
}

pub fn pseudo_dedented(indented: TaggedDoc, dedented: TaggedDoc) -> TaggedDoc {
    add_meta_data(
        indented,
        N_PSEUDO_DEDENTED.get().clone(),
        PseudoDedented::mk(dedented).into_obj(),
        |v, f| {
            let pd = PseudoDedented::from_obj(v);
            let f_cl = f.clone();
            let dv = propagate_meta_data(pd.dedented_variant().clone(), move |d| {
                FmtDoc::from_obj(f_cl.apply1(d.into_obj()))
            });
            PseudoDedented::mk(dv).into_obj()
        },
    )
}

pub fn get_pseudo_dedented_q(doc: &TaggedDoc) -> Option<PseudoDedented> {
    get_meta_data_q(doc, N_PSEUDO_DEDENTED.get()).map(PseudoDedented::from_obj)
}

/// Ensure a syntax argument exists and is not `.missing` (`getStxArg!`).
pub fn get_stx_arg_bang(stx: &Syntax, i: usize) -> R<Syntax> {
    let arg = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i as u64));
    if matches!(arg.view(), lean_types::init::prelude::SyntaxView::Missing) {
        Err(crate::fmt::error::partial_formatter())
    } else {
        Ok(arg)
    }
}

pub fn is_kind(stx: &Syntax, parts: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &name(parts))
}
// ---- Instances (their lambdas; the instances are closed constants) ----

/// `Lean.Fmt.TaggedDoc.instAppend._lam_0`: `a ++ b`.
#[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instAppend._lam_0")]
pub fn inst_append_lam_0(a: TaggedDoc, b: TaggedDoc) -> TaggedDoc {
    append(a, b)
}

/// `Lean.Fmt.TaggedDoc.instCoeOptionComponent._lam_0`: the `Component` `{ doc? := d? }`, with no
/// separators (`Component` has no Rust view: its constructor's fields are `sepBefore?`, `doc?`
/// and `sepAfter?`).
#[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instCoeOptionComponent._lam_0")]
pub fn inst_coe_option_component_lam_0(doc_q: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), doc_q, Obj::boxed(0)], 0).finish()
}

/// `Lean.Fmt.TaggedDoc.instCoeSep._lam_0`: the `Sep` `{ s := d }`, whose wrapper defaults to `id`
/// (`Sep` has no Rust view: its constructor's fields are `s` and `wrap`).
#[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instCoeSep._lam_0")]
pub fn inst_coe_sep_lam_0(s: TaggedDoc) -> Obj {
    Obj::new_ctor(
        0,
        [
            s.into_obj(),
            lean_consts::c_l_lean_fmt_taggeddoc_instcoesep_lam_0_closed_0(),
        ],
        0,
    )
    .finish()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_fmt_taggeddoc_instappend_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_TaggedDoc_instAppend___lam__0" / 2;
        pap fn p_l_lean_fmt_taggeddoc_instcoeoptioncomponent_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_TaggedDoc_instCoeOptionComponent___lam__0" / 1;
        pap fn p_l_lean_fmt_taggeddoc_instcoesep_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_TaggedDoc_instCoeSep___lam__0" / 1;
        pap fn p_l_id_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_id___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instAppend", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instappend "Lean.Fmt.TaggedDoc.instAppend" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instappend_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instappend_closed_0 "Lean.Fmt.TaggedDoc.instAppend._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_taggeddoc_instappend_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instCoeOptionComponent", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instcoeoptioncomponent "Lean.Fmt.TaggedDoc.instCoeOptionComponent" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instcoeoptioncomponent_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instcoeoptioncomponent_closed_0 "Lean.Fmt.TaggedDoc.instCoeOptionComponent._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_taggeddoc_instcoeoptioncomponent_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instCoeSep", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instcoesep "Lean.Fmt.TaggedDoc.instCoeSep" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instcoesep_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instcoesep_closed_0 "Lean.Fmt.TaggedDoc.instCoeSep._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_taggeddoc_instcoesep_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_4_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2686743071._hygCtx._hyg.14", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2686743071._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2727796885._hygCtx._hyg.13", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13 "Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2727796885._hygCtx._hyg.13" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2951978202._hygCtx._hyg.14", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.2951978202._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.697857363._hygCtx._hyg.14", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._@.Lean.Fmt.FmtM.Primitives.697857363._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._closed_0._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_0._@.Lean.Fmt.FmtM.Primitives.2686743071._hygCtx._hyg.14" = {
        let x_1 = s("PseudoAligned");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13 "Lean.Fmt.TaggedDoc.instImpl._closed_0._@.Lean.Fmt.FmtM.Primitives.2727796885._hygCtx._hyg.13" = {
        let x_1 = s("RawFallback");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_0._@.Lean.Fmt.FmtM.Primitives.2951978202._hygCtx._hyg.14" = {
        let x_1 = s("PseudoDedented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_0._@.Lean.Fmt.FmtM.Primitives.697857363._hygCtx._hyg.14" = {
        let x_1 = s("SelfDelimited");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._closed_1._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = s("Fmt");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_1._@.Lean.Fmt.FmtM.Primitives.2686743071._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14();
        let x_2 = c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_3 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_4 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13 "Lean.Fmt.TaggedDoc.instImpl._closed_1._@.Lean.Fmt.FmtM.Primitives.2727796885._hygCtx._hyg.13" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13();
        let x_2 = c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_3 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_4 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_1._@.Lean.Fmt.FmtM.Primitives.2951978202._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14();
        let x_2 = c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_3 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_4 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14 "Lean.Fmt.TaggedDoc.instImpl._closed_1._@.Lean.Fmt.FmtM.Primitives.697857363._hygCtx._hyg.14" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14();
        let x_2 = c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_3 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_4 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._closed_2._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = s("TaggedDoc");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_3_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._closed_3._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = s("Sticky");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instimpl_closed_4_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16 "Lean.Fmt.TaggedDoc.instImpl._closed_4._@.Lean.Fmt.FmtM.Primitives.1739244372._hygCtx._hyg.16" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_closed_3_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_2 = c_l_lean_fmt_taggeddoc_instimpl_closed_2_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_3 = c_l_lean_fmt_taggeddoc_instimpl_closed_1_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_4 = c_l_lean_fmt_taggeddoc_instimpl_closed_0_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instTypeNamePseudoAligned", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_insttypenamepseudoaligned "Lean.Fmt.TaggedDoc.instTypeNamePseudoAligned" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2686743071_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instTypeNamePseudoDedented", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_insttypenamepseudodedented "Lean.Fmt.TaggedDoc.instTypeNamePseudoDedented" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2951978202_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instTypeNameRawFallback", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_insttypenamerawfallback "Lean.Fmt.TaggedDoc.instTypeNameRawFallback" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_2727796885_hygctx_hyg_13();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instTypeNameSelfDelimited", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_insttypenameselfdelimited "Lean.Fmt.TaggedDoc.instTypeNameSelfDelimited" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_697857363_hygctx_hyg_14();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instTypeNameSticky", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_insttypenamesticky "Lean.Fmt.TaggedDoc.instTypeNameSticky" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instimpl_00_x40_lean_fmt_fmtm_primitives_1739244372_hygctx_hyg_16();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instcoesep_lam_0_closed_0 "Lean.Fmt.TaggedDoc.instCoeSep._lam_0._closed_0" = {
        let x_1 = obj(p_l_id_boxed_1(boxed(0)));
        x_1
    } }
}
