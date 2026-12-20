//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Layouts.lean` (Copyright Lean FRO, Apache 2.0):
//! the layouts that the formatters build their renderings from.
//!
//! A `SepArray sep` carries its separator `sep` in its type in Lean; here the functions that read
//! it take it as an argument.

#![forbid(unsafe_code)]

use crate::fmt::core_basic::{FillSep, FmtDoc};
use crate::fmt::primitives::{
    self as p, Component, Sep, SepArray, WithStickyAltConfig, append, empty, flattened,
    hard_nested, hard_nl, is_always_empty, join, maybe_flattened, nested, nl, one_of, space,
};
use lean_obj::Value as _;
use lean_types::lean::fmt::core::basic::{Assertion, AssertionApi as _};
use lean_types::lean::fmt::fmt_m::attribute::{TaggedDoc, TaggedDocApi as _};
use lean_types::lean::fmt::fmt_m::primitives::{StickyApi as _, StickynessKind};
use std::collections::HashMap;

// ---- General ----

/// `Types.ArrayFormat`
#[derive(Clone, Copy)]
pub enum ArrayFormat {
    Join,
    JoinUsingSpace,
    JoinUsingSoftSpace,
    JoinUsingNl { allow_flattening: bool },
    JoinUsingBreak,
    Fill,
}

fn non_empty(docs: &[TaggedDoc]) -> Vec<TaggedDoc> {
    docs.iter()
        .filter(|d| !is_always_empty(d))
        .cloned()
        .collect()
}

/// `array`
pub fn array(array: &[TaggedDoc], format: ArrayFormat) -> TaggedDoc {
    let array = non_empty(array);
    if array.is_empty() {
        return empty();
    }
    if array.len() == 1 {
        return array[0].clone();
    }
    let joined = |sep: TaggedDoc| {
        p::combine(
            array
                .iter()
                .map(|d| Component::with_sep_after(Some(d.clone()), Sep::plain(sep.clone())))
                .collect(),
        )
    };
    match format {
        ArrayFormat::Join => joined(empty()),
        ArrayFormat::JoinUsingSpace => joined(space()),
        ArrayFormat::JoinUsingSoftSpace => joined(p::soft_space()),
        ArrayFormat::JoinUsingNl {
            allow_flattening: true,
        } => maybe_flattened(joined(nl())),
        ArrayFormat::JoinUsingNl {
            allow_flattening: false,
        } => joined(hard_nl()),
        ArrayFormat::JoinUsingBreak => maybe_flattened(joined(p::brk())),
        ArrayFormat::Fill => p::fill_using_space(&array),
    }
}

/// `lines`
pub fn lines(lines: &[TaggedDoc]) -> TaggedDoc {
    array(
        lines,
        ArrayFormat::JoinUsingNl {
            allow_flattening: false,
        },
    )
}

/// `spacedLines`
pub fn spaced_lines(lines: &[TaggedDoc]) -> TaggedDoc {
    p::combine(
        lines
            .iter()
            .map(|d| {
                Component::with_sep_after(Some(d.clone()), Sep::plain(append(hard_nl(), hard_nl())))
            })
            .collect(),
    )
}

/// `atomic`
pub fn atomic(terms: &[TaggedDoc]) -> TaggedDoc {
    array(terms, ArrayFormat::Join)
}

/// `atomicInfixOperator`
pub fn atomic_infix_operator(terms: &[TaggedDoc]) -> TaggedDoc {
    let terms = non_empty(terms);
    if terms.len() == 1 {
        return terms[0].clone();
    }
    nested(atomic(&terms))
}

/// `spacedAtomic`
pub fn spaced_atomic(terms: &[TaggedDoc]) -> TaggedDoc {
    array(terms, ArrayFormat::JoinUsingSpace)
}

/// `softSpacedAtomic`
pub fn soft_spaced_atomic(terms: &[TaggedDoc]) -> TaggedDoc {
    array(terms, ArrayFormat::JoinUsingSoftSpace)
}

/// `fill`
pub fn fill(terms: &[TaggedDoc]) -> TaggedDoc {
    array(terms, ArrayFormat::Fill)
}

/// `horizontalOrVertical` (`spacing` defaults to `true` in Lean).
pub fn horizontal_or_vertical(terms: &[TaggedDoc], spacing: bool) -> TaggedDoc {
    if spacing {
        array(
            terms,
            ArrayFormat::JoinUsingNl {
                allow_flattening: true,
            },
        )
    } else {
        array(terms, ArrayFormat::JoinUsingBreak)
    }
}

/// `Types.SepArrayFormat.TrailingSep`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TrailingSep {
    IncludeTrailingSep,
    ExcludeTrailingSep,
    RetainTrailingSep,
}

/// `Types.SepArrayFormat` (each `trailing_sep` defaults to `ExcludeTrailingSep` in Lean, and
/// `JoinUsingNl`'s `after_elem` to `None`).
#[derive(Clone)]
pub enum SepArrayFormat {
    JoinUsingSep {
        after_elem: Option<TaggedDoc>,
        after_sep: Option<TaggedDoc>,
        trailing_sep: TrailingSep,
    },
    JoinUsingNl {
        allow_flattening: bool,
        after_elem: Option<TaggedDoc>,
        trailing_sep: TrailingSep,
    },
    FillUsingSep {
        after_elem: Option<TaggedDoc>,
        after_sep: Option<TaggedDoc>,
        trailing_sep: TrailingSep,
    },
    FillUsingSpacedSep {
        after_elem: Option<TaggedDoc>,
        trailing_sep: TrailingSep,
    },
}

impl SepArrayFormat {
    /// `Types.SepArrayFormat.trailingSep`
    pub fn trailing_sep(&self) -> TrailingSep {
        match self {
            SepArrayFormat::JoinUsingSep { trailing_sep, .. }
            | SepArrayFormat::JoinUsingNl { trailing_sep, .. }
            | SepArrayFormat::FillUsingSep { trailing_sep, .. }
            | SepArrayFormat::FillUsingSpacedSep { trailing_sep, .. } => *trailing_sep,
        }
    }
}

/// `sepArray`
pub fn sep_array(sep: &str, sep_array: SepArray, format: &SepArrayFormat) -> TaggedDoc {
    let a = sep_array_normalize(sep, sep_array, format.trailing_sep());
    if a.elems_and_seps.is_empty() {
        return empty();
    }
    if a.elems_and_seps.len() == 1 {
        return a.elems_and_seps[0].clone();
    }
    match format {
        SepArrayFormat::JoinUsingSep {
            after_elem,
            after_sep,
            ..
        } => join_using_sep(sep, &a, after_elem, after_sep),
        SepArrayFormat::JoinUsingNl {
            allow_flattening,
            after_elem,
            ..
        } => {
            let joined_using_nl = join_using_nl(sep, &a, after_elem);
            if *allow_flattening {
                one_of(&[
                    flattened(join_using_sep(sep, &a, after_elem, &Some(space()))),
                    joined_using_nl,
                ])
            } else {
                joined_using_nl
            }
        }
        SepArrayFormat::FillUsingSep {
            after_elem,
            after_sep,
            ..
        } => fill_using_sep(sep, &a, after_elem, after_sep),
        SepArrayFormat::FillUsingSpacedSep { after_elem, .. } => {
            fill_using_spaced_sep(sep, &a, after_elem)
        }
    }
}

fn sep_text(sep: &str, doc: &TaggedDoc) -> TaggedDoc {
    if is_always_empty(doc) {
        p::untagged_text(sep)
    } else {
        doc.clone()
    }
}

/// `sepArray.normalize`
pub fn sep_array_normalize(sep: &str, sep_array: SepArray, trailing_sep: TrailingSep) -> SepArray {
    let a = sep_array.elems_and_seps;
    let mut r = Vec::with_capacity(a.len() + 1);
    for i in (0..a.len()).step_by(2) {
        let elem = &a[i];
        if is_always_empty(elem) {
            continue;
        }
        r.push(elem.clone());
        if trailing_sep == TrailingSep::RetainTrailingSep && i == a.len() - 1 {
            break;
        }
        r.push(sep_text(sep, a.get(i + 1).unwrap_or(&empty())));
    }
    if trailing_sep == TrailingSep::ExcludeTrailingSep && r.len() % 2 == 0 {
        r.pop();
    }
    SepArray::new(r)
}

fn join_using_sep(
    sep: &str,
    a: &SepArray,
    after_elem: &Option<TaggedDoc>,
    after_sep: &Option<TaggedDoc>,
) -> TaggedDoc {
    let n = a.elems_and_seps.len();
    let docs: Vec<TaggedDoc> = a
        .elems_and_seps
        .iter()
        .enumerate()
        .map(|(i, doc)| {
            if i == n - 1 {
                return doc.clone();
            }
            let is_elem = i % 2 == 0;
            let after_doc = if is_elem { after_elem } else { after_sep };
            let doc = if is_elem {
                doc.clone()
            } else {
                sep_text(sep, doc)
            };
            match after_doc {
                Some(after) => append(doc, after.clone()),
                None => doc,
            }
        })
        .collect();
    join(&docs)
}

fn join_using_nl(sep: &str, a: &SepArray, after_elem: &Option<TaggedDoc>) -> TaggedDoc {
    let (mut elems, _) = split(sep, a);
    if let Some(after_elem) = after_elem {
        let n = elems.len();
        for (i, elem) in elems.iter_mut().enumerate() {
            if i != n - 1 {
                *elem = append(elem.clone(), after_elem.clone());
            }
        }
    }
    p::join_using(&hard_nl(), &elems)
}

fn fill_using_sep(
    sep: &str,
    a: &SepArray,
    after_elem: &Option<TaggedDoc>,
    after_sep: &Option<TaggedDoc>,
) -> TaggedDoc {
    let after_elem = after_elem.clone().unwrap_or_else(empty);
    let after_sep = after_sep.clone().unwrap_or_else(empty);
    let (elems, seps) = split_attaching_trailing_sep(sep, a, &after_elem);
    p::fill_with(&elems, |i| {
        let sep = join(&[after_elem.clone(), seps[i].clone(), after_sep.clone()]);
        FillSep {
            flat: sep.clone(),
            broken: sep,
        }
    })
}

fn fill_using_spaced_sep(sep: &str, a: &SepArray, after_elem: &Option<TaggedDoc>) -> TaggedDoc {
    let after_elem = after_elem.clone().unwrap_or_else(empty);
    let (elems, seps) = split_attaching_trailing_sep(sep, a, &after_elem);
    p::fill_with(&elems, |i| {
        let sep = join(&[after_elem.clone(), seps[i].clone()]);
        FillSep {
            flat: join(&[sep.clone(), space()]),
            broken: sep,
        }
    })
}

/// Like [`split`], but appends a trailing separator to the last element.
fn split_attaching_trailing_sep(
    sep: &str,
    a: &SepArray,
    after_elem: &TaggedDoc,
) -> (Vec<TaggedDoc>, Vec<TaggedDoc>) {
    let (mut elems, mut seps) = split(sep, a);
    if !seps.is_empty() && seps.len() == elems.len() {
        let last = elems.len() - 1;
        let trailing = seps.pop().expect("a trailing separator");
        elems[last] = join(&[elems[last].clone(), after_elem.clone(), trailing]);
    }
    (elems, seps)
}

fn split(sep: &str, a: &SepArray) -> (Vec<TaggedDoc>, Vec<TaggedDoc>) {
    let mut elems = Vec::new();
    let mut seps = Vec::new();
    for (i, doc) in a.elems_and_seps.iter().enumerate() {
        if i % 2 == 0 {
            elems.push(doc.clone());
        } else {
            seps.push(sep_text(sep, doc));
        }
    }
    (elems, seps)
}

/// `sepLines`
pub fn sep_lines(sep: &str, lines: SepArray, include_seps: bool) -> TaggedDoc {
    let format = if include_seps {
        SepArrayFormat::JoinUsingSep {
            after_elem: None,
            after_sep: Some(hard_nl()),
            trailing_sep: TrailingSep::ExcludeTrailingSep,
        }
    } else {
        SepArrayFormat::JoinUsingNl {
            allow_flattening: false,
            after_elem: None,
            trailing_sep: TrailingSep::ExcludeTrailingSep,
        }
    };
    sep_array(sep, lines, &format)
}

/// `sepFill`
pub fn sep_fill(sep: &str, elems: SepArray) -> TaggedDoc {
    sep_array(
        sep,
        elems,
        &SepArrayFormat::FillUsingSpacedSep {
            after_elem: None,
            trailing_sep: TrailingSep::ExcludeTrailingSep,
        },
    )
}

/// `sepHorizontalOrVertical`
pub fn sep_horizontal_or_vertical(sep: &str, elems: SepArray, include_seps: bool) -> TaggedDoc {
    let elems = sep_array_normalize(sep, elems, TrailingSep::ExcludeTrailingSep);
    if elems.elems_and_seps.len() == 1 {
        return elems.elems_and_seps[0].clone();
    }
    if include_seps {
        maybe_flattened(sep_array(
            sep,
            elems,
            &SepArrayFormat::JoinUsingSep {
                after_elem: None,
                after_sep: Some(nl()),
                trailing_sep: TrailingSep::ExcludeTrailingSep,
            },
        ))
    } else {
        sep_array(
            sep,
            elems,
            &SepArrayFormat::JoinUsingNl {
                allow_flattening: true,
                after_elem: None,
                trailing_sep: TrailingSep::ExcludeTrailingSep,
            },
        )
    }
}

// ---- Lean ----

/// `retainedWhitespace`
pub fn retained_whitespace(docs_with_intermediate_whitespace: &[TaggedDoc]) -> TaggedDoc {
    let docs = docs_with_intermediate_whitespace;
    if docs.is_empty() {
        return empty();
    }
    if docs.len() == 1 {
        return docs[0].clone();
    }
    let components = (0..docs.len())
        .step_by(2)
        .map(|i| {
            let trailing = docs.get(i + 1).cloned().unwrap_or_else(empty);
            Component::with_sep_after(Some(docs[i].clone()), Sep::plain(trailing))
        })
        .collect();
    p::combine(components)
}

/// `isAligned`: whether layouts must treat `v` as an aligned block, `v` being `aligned` or the
/// rendering of syntax that keeps the layout of the input and spans several lines
/// (`TaggedDoc.markMultiLineRaw`). Memoized by address, as Lean's `PtrKey` cache.
pub fn is_aligned(v: &FmtDoc) -> bool {
    fn go(v: &lean_obj::Obj, memo: &mut HashMap<usize, bool>) -> bool {
        let Some(c) = v.ctor() else {
            return false; // `failure`
        };
        if let Some(&r) = memo.get(&v.addr()) {
            return r;
        }
        let r = match c.tag() {
            7 => true,
            3 => {
                let id = lean_obj::Nat::cast_ref(c.field(1));
                *id == lean_obj::Nat::small(p::MULTI_LINE_RAW_TAG_ID as usize)
                    || go(c.field(2), memo)
            }
            4 | 5 | 8 | 9 | 10 | 11 => go(c.field(1), memo),
            6 | 12 | 13 => go(c.field(2), memo),
            14 => go(c.field(1), memo) && go(c.field(2), memo),
            _ => false,
        };
        memo.insert(v.addr(), r);
        r
    }
    go(v.as_obj(), &mut HashMap::new())
}

/// `Types.PrefixOperatorFormat`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrefixOperatorFormat {
    WithoutSpacing,
    WithoutSpacingIfAtomic,
    WithSpacing,
}

/// `prefixOperator`
pub fn prefix_operator(
    prefix_operator_tk: TaggedDoc,
    operand: TaggedDoc,
    format: PrefixOperatorFormat,
) -> TaggedDoc {
    if is_always_empty(&prefix_operator_tk) {
        return operand;
    }
    let operand_aligned = is_aligned(operand.doc());
    let unspaced = format == PrefixOperatorFormat::WithoutSpacing
        || format == PrefixOperatorFormat::WithoutSpacingIfAtomic
            && (p::is_atomic(&operand) || p::is_self_delimited(&operand))
            && !p::is_raw_fallback(&operand);
    let doc = if unspaced {
        nested(atomic(&[prefix_operator_tk, operand]))
    } else {
        nested(spaced_atomic(&[prefix_operator_tk, operand]))
    };
    if operand_aligned {
        p::pseudo_aligned(doc, false)
    } else {
        doc
    }
}

/// `Types.PostfixOperatorFormat`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PostfixOperatorFormat {
    WithoutSpacing,
    WithSpacing,
}

/// `postfixOperator`
pub fn postfix_operator(
    operand: TaggedDoc,
    postfix_operator_tk: TaggedDoc,
    format: PostfixOperatorFormat,
) -> TaggedDoc {
    if is_always_empty(&postfix_operator_tk) {
        return operand;
    }
    if format == PostfixOperatorFormat::WithSpacing {
        nested(spaced_atomic(&[operand, postfix_operator_tk]))
    } else {
        nested(atomic(&[operand, postfix_operator_tk]))
    }
}

/// `Types.InfixOperatorFormat`; [`InfixOperatorFormat::dense`] and [`InfixOperatorFormat::sparse`]
/// give Lean's defaults.
#[derive(Clone, Copy)]
pub enum InfixOperatorFormat {
    Dense {
        hard_nested_first_operand: bool,
        trailing_operator: bool,
        spacing: bool,
        respect_pseudo_alignment: bool,
    },
    Sparse {
        hard_nested_first_operand: bool,
        trailing_operator: bool,
        spacing: bool,
        aligned_operators: bool,
        separate_final_operand: bool,
    },
}

impl InfixOperatorFormat {
    /// `.dense` with Lean's defaults.
    pub fn dense() -> Self {
        InfixOperatorFormat::Dense {
            hard_nested_first_operand: true,
            trailing_operator: false,
            spacing: true,
            respect_pseudo_alignment: true,
        }
    }

    /// `.sparse` with Lean's defaults.
    pub fn sparse() -> Self {
        InfixOperatorFormat::Sparse {
            hard_nested_first_operand: true,
            trailing_operator: false,
            spacing: true,
            aligned_operators: false,
            separate_final_operand: false,
        }
    }

    pub fn hard_nested_first_operand(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense {
                hard_nested_first_operand,
                ..
            }
            | InfixOperatorFormat::Sparse {
                hard_nested_first_operand,
                ..
            } => hard_nested_first_operand,
        }
    }

    pub fn trailing_operator(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense {
                trailing_operator, ..
            }
            | InfixOperatorFormat::Sparse {
                trailing_operator, ..
            } => trailing_operator,
        }
    }

    pub fn spacing(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense { spacing, .. }
            | InfixOperatorFormat::Sparse { spacing, .. } => spacing,
        }
    }

    pub fn aligned_operators(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense { .. } => false,
            InfixOperatorFormat::Sparse {
                trailing_operator,
                aligned_operators,
                ..
            } => !trailing_operator && aligned_operators,
        }
    }

    pub fn separate_final_operand(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense { .. } => false,
            InfixOperatorFormat::Sparse {
                trailing_operator,
                separate_final_operand,
                ..
            } => !trailing_operator && separate_final_operand,
        }
    }

    pub fn respect_pseudo_alignment(&self) -> bool {
        match *self {
            InfixOperatorFormat::Dense {
                respect_pseudo_alignment,
                ..
            } => respect_pseudo_alignment,
            InfixOperatorFormat::Sparse { .. } => true,
        }
    }
}

/// `permitDenseLayout`
pub fn permit_dense_layout(doc: &TaggedDoc, respect_pseudo_alignment: bool) -> bool {
    let pseudo_aligned = p::get_pseudo_aligned_q(doc);
    if respect_pseudo_alignment {
        pseudo_aligned.is_none() && !is_aligned(doc.doc())
    } else {
        pseudo_aligned != Some(true) && !is_aligned(doc.doc())
    }
}

crate::static_name! {
    N_COMPACT_FIRST_OPERATION_ASSERTION =
        "Lean.Fmt.Layouts.infixOperator.compactFirstOperationAssertion";
}

/// `infixOperator.compactFirstOperationAssertion`
fn compact_first_operation_assertion() -> Assertion {
    let f = lean_obj::closure::Closure::from_fn(3, |args| {
        let n = |i: usize| lean_obj::Nat::cast_ref(&args[i]).clone();
        let (column_pos, indentation, non_cumulative) = (n(0), n(1), n(2));
        lean_obj::Obj::boxed(usize::from(column_pos <= indentation.add(&non_cumulative)))
    });
    Assertion::mk(
        f.into_obj(),
        N_COMPACT_FIRST_OPERATION_ASSERTION.get().clone(),
    )
}

/// `infixOperator` (`format` defaults to `.sparse` in Lean).
pub fn infix_operator(chain: &[TaggedDoc], format: InfixOperatorFormat) -> TaggedDoc {
    let f = Infix { format };
    let (chain, is_headless, is_tailless) = f.normalize(chain);
    if chain.is_empty() {
        return empty();
    }
    let mut combined_chain = f.combine_chain(&chain, is_headless);
    if combined_chain.len() == 1 {
        return combined_chain.pop().expect("one link");
    }
    if !format.trailing_operator() && format.hard_nested_first_operand() {
        combined_chain[0] = hard_nested(combined_chain[0].clone());
    } else if format.trailing_operator() && format.hard_nested_first_operand() {
        let n = combined_chain.len();
        for link in &mut combined_chain[..n - 1] {
            *link = hard_nested(link.clone());
        }
    }
    let mut doc = if !format.trailing_operator() {
        f.fill(&combined_chain)
    } else {
        f.fill_wrapping(&combined_chain, nested)
    };
    if !is_headless && !format.trailing_operator() {
        doc = one_of(&[f.compact_first_operation(&combined_chain), doc]);
    }
    let last_operand = &chain[chain.len() - 1];
    let coequal_or_sticky = [StickynessKind::Coequal, StickynessKind::PreferSticky];
    if let Some(d) = f.add_sticky_alt(
        &doc,
        last_operand,
        is_tailless,
        &combined_chain,
        &coequal_or_sticky,
    ) {
        doc = d;
    } else if let Some(d) = f.add_dense_alt(&doc, last_operand, is_tailless, &combined_chain) {
        doc = d;
    } else if let Some(d) = f.add_sticky_alt(
        &doc,
        last_operand,
        is_tailless,
        &combined_chain,
        &[StickynessKind::PreferUnsticky],
    ) {
        doc = d;
    }
    if !format.trailing_operator() {
        doc = p::pseudo_aligned(doc, is_aligned(chain[0].doc()));
    }
    nested(doc)
}

/// `infixOperator`'s local functions over its format.
struct Infix {
    format: InfixOperatorFormat,
}

impl Infix {
    fn add_sticky_alt(
        &self,
        doc: &TaggedDoc,
        last_operand: &TaggedDoc,
        is_tailless: bool,
        combined_chain: &[TaggedDoc],
        eligible_kinds: &[StickynessKind],
    ) -> Option<TaggedDoc> {
        if !self.format.trailing_operator() || is_tailless {
            return None;
        }
        let kind = p::get_stickyness_kind_q(last_operand)?;
        if !eligible_kinds.contains(&kind) {
            return None;
        }
        let last_operand_sticky = p::get_sticky_q(last_operand).expect("a sticky operand");
        let n = combined_chain.len();
        let mut sticky_combined_chain = combined_chain[..n - 1].to_vec();
        if let Some(link) = sticky_combined_chain.get_mut(n - 2) {
            *link = self.combine_flat(&[
                flattened(link.clone()),
                last_operand_sticky.sticky_variant().clone(),
            ]);
        }
        let sticky_doc = self.fill_wrapping_last_inline(&sticky_combined_chain, nested);
        Some(p::with_sticky_alt(
            doc.clone(),
            sticky_doc,
            WithStickyAltConfig::of_sticky(&last_operand_sticky, true),
        ))
    }

    fn add_dense_alt(
        &self,
        doc: &TaggedDoc,
        last_operand: &TaggedDoc,
        is_tailless: bool,
        combined_chain: &[TaggedDoc],
    ) -> Option<TaggedDoc> {
        if !matches!(self.format, InfixOperatorFormat::Dense { .. }) || is_tailless {
            return None;
        }
        if !(self.format.trailing_operator() || combined_chain.len() == 2) {
            return None;
        }
        if !permit_dense_layout(last_operand, self.format.respect_pseudo_alignment()) {
            return None;
        }
        let n = combined_chain.len();
        Some(p::fallback_on_height(
            doc.clone(),
            self.combine_flat(&[
                flattened(self.combine_flat(&combined_chain[..n - 1])),
                combined_chain[n - 1].clone(),
            ]),
        ))
    }

    fn normalize(&self, chain: &[TaggedDoc]) -> (Vec<TaggedDoc>, bool, bool) {
        let mut end = chain.len();
        while end > 0 && is_always_empty(&chain[end - 1]) {
            end -= 1;
        }
        let is_tailless = (chain.len() - end) % 2 != 0;
        let mut start = 0;
        while start < end && is_always_empty(&chain[start]) {
            start += 1;
        }
        let is_headless = start % 2 != 0;
        let chain = &chain[start..end];
        if chain.is_empty() {
            return (Vec::new(), false, false);
        }
        let mut normalized = Vec::with_capacity(chain.len());
        if !self.format.trailing_operator() {
            let mut i = if is_headless {
                0
            } else {
                normalized.push(chain[0].clone());
                1
            };
            while i < chain.len() {
                let operator = &chain[i];
                let Some(operand) = chain.get(i + 1) else {
                    normalized.push(operator.clone());
                    break;
                };
                if !is_always_empty(operand) {
                    normalized.push(operator.clone());
                    normalized.push(operand.clone());
                }
                i += 2;
            }
        } else {
            let mut i = if is_headless {
                normalized.push(chain[0].clone());
                1
            } else {
                0
            };
            while i < chain.len() {
                let operand = &chain[i];
                let Some(operator) = chain.get(i + 1) else {
                    normalized.push(operand.clone());
                    break;
                };
                if !is_always_empty(operand) {
                    normalized.push(operand.clone());
                    normalized.push(operator.clone());
                }
                i += 2;
            }
        }
        (normalized, is_headless, is_tailless)
    }

    fn combine_chain(&self, chain: &[TaggedDoc], is_headless: bool) -> Vec<TaggedDoc> {
        let mut combined_chain = Vec::with_capacity(chain.len() / 2 + 1);
        let operand_at = |i: usize| chain.get(i).cloned().unwrap_or_else(empty);
        if !self.format.trailing_operator() {
            let mut i = if is_headless {
                0
            } else {
                combined_chain.push(chain[0].clone());
                1
            };
            while i < chain.len() {
                let combined = self.combine_flat(&[chain[i].clone(), nested(operand_at(i + 1))]);
                combined_chain.push(combined);
                i += 2;
            }
        } else {
            let mut i = if is_headless {
                combined_chain.push(chain[0].clone());
                1
            } else {
                0
            };
            while i < chain.len() {
                let combined = self.combine_flat(&[nested(chain[i].clone()), operand_at(i + 1)]);
                combined_chain.push(combined);
                i += 2;
            }
        }
        combined_chain
    }

    fn compact_first_operation(&self, combined_chain: &[TaggedDoc]) -> TaggedDoc {
        let first_operand = combined_chain[0].clone();
        let second_operand = if self.format.hard_nested_first_operand() && combined_chain.len() > 2
        {
            hard_nested(combined_chain[1].clone())
        } else {
            combined_chain[1].clone()
        };
        let compact_first_operation = self.combine_flat(&[
            first_operand,
            p::guarded(compact_first_operation_assertion(), second_operand),
        ]);
        let mut compacted_chain = vec![compact_first_operation];
        compacted_chain.extend_from_slice(&combined_chain[2..]);
        self.fill(&compacted_chain)
    }

    fn combine_flat(&self, docs: &[TaggedDoc]) -> TaggedDoc {
        if self.format.spacing() {
            spaced_atomic(docs)
        } else {
            atomic(docs)
        }
    }

    fn fill(&self, docs: &[TaggedDoc]) -> TaggedDoc {
        if self.format.aligned_operators() {
            lines(docs)
        } else if self.format.separate_final_operand() {
            let n = docs.len();
            if self.format.spacing() {
                horizontal_or_vertical(
                    &[p::fill_using_space(&docs[..n - 1]), docs[n - 1].clone()],
                    true,
                )
            } else {
                horizontal_or_vertical(&[p::fill(&docs[..n - 1]), docs[n - 1].clone()], false)
            }
        } else if self.format.spacing() {
            p::fill_using_space(docs)
        } else {
            p::fill(docs)
        }
    }

    fn fill_wrapping(&self, docs: &[TaggedDoc], wrap: fn(TaggedDoc) -> TaggedDoc) -> TaggedDoc {
        if self.format.spacing() {
            p::fill_using_space_wrapping(docs, wrap)
        } else {
            p::fill_wrapping(docs, wrap)
        }
    }

    /// Like `fill_wrapping`, but the last document may also start on the current line when it is
    /// not flattened: `fill_wrapping` always places a document that is not flattened on a new
    /// line, which would move the sticky last link of the chain to a new line whenever it spans
    /// several lines.
    fn fill_wrapping_last_inline(
        &self,
        docs: &[TaggedDoc],
        wrap: fn(TaggedDoc) -> TaggedDoc,
    ) -> TaggedDoc {
        use crate::fmt::core_basic as cb;
        if docs.len() == 1 {
            return docs[0].clone();
        }
        // `wrap` only ever sees untagged internal documents, so it lifts to `Doc`.
        let wrap = |d: FmtDoc| wrap(p::untagged(d)).doc().clone();
        let sep = if self.format.spacing() {
            cb::doc_text(lean_obj::LString::new(" "))
        } else {
            cb::doc_empty()
        };
        // Built right to left, since `wrap` encloses everything right of each separator or
        // newline: `rest_inline` starts on the current line (its first document flattened unless
        // it is the last one) and `rest` is it or the rendering whose first document is not
        // flattened.
        let last = docs[docs.len() - 1].doc().clone();
        let mut rest_inline = last.clone();
        let mut rest = last;
        for d in docs[..docs.len() - 1].iter().rev() {
            let d = d.doc().clone();
            let wrapped_broken_rest = wrap(cb::doc_join(&[cb::doc_hard_nl(), rest.clone()]));
            rest_inline = cb::doc_one_of(&[
                cb::doc_join(&[
                    cb::doc_flattened(d.clone()),
                    wrap(cb::doc_join(&[sep.clone(), rest_inline])),
                ]),
                cb::doc_join(&[cb::doc_flattened(d.clone()), wrapped_broken_rest.clone()]),
            ]);
            let rest_broken = cb::doc_join(&[d, wrapped_broken_rest]);
            rest = cb::doc_one_of(&[rest_inline.clone(), rest_broken]);
        }
        p::untagged(rest)
    }
}

/// `typeAscription` (`format` defaults to `.dense` in Lean).
pub fn type_ascription(
    lhs: TaggedDoc,
    type_ascription_tk: TaggedDoc,
    rhs: TaggedDoc,
    format: InfixOperatorFormat,
) -> TaggedDoc {
    infix_operator(&[lhs, type_ascription_tk, rhs], format)
}

/// `Types.BracketFormat`; [`BracketFormat::dense`] and [`BracketFormat::sparse`] give Lean's
/// defaults.
#[derive(Clone)]
pub enum BracketFormat {
    Dense {
        spacing: bool,
        always_propagate_stickiness: bool,
    },
    Sparse {
        sep: TaggedDoc,
        unindented_rb: bool,
        stickyness_kind: StickynessKind,
    },
}

impl BracketFormat {
    /// `.dense` with Lean's defaults.
    pub fn dense() -> Self {
        BracketFormat::Dense {
            spacing: false,
            always_propagate_stickiness: true,
        }
    }

    /// `.sparse sep` with Lean's defaults.
    pub fn sparse(sep: TaggedDoc) -> Self {
        BracketFormat::Sparse {
            sep,
            unindented_rb: true,
            stickyness_kind: StickynessKind::PreferSticky,
        }
    }
}

/// `bracketed`
pub fn bracketed(
    lb: TaggedDoc,
    body: TaggedDoc,
    rb: TaggedDoc,
    format: BracketFormat,
) -> TaggedDoc {
    if is_always_empty(&body) {
        return atomic(&[lb, rb]);
    }
    let is_body_aligned = is_aligned(body.doc());
    let body_pseudo_aligned = p::get_pseudo_aligned_q(&body);
    match format {
        BracketFormat::Dense {
            spacing,
            always_propagate_stickiness,
        } => {
            if spacing {
                return spaced_atomic(&[lb, nested(body), rb]);
            }
            let f = move |body: TaggedDoc| {
                let mut doc = atomic(&[lb.clone(), nested(body), rb.clone()]);
                if is_body_aligned {
                    doc = p::aligned(doc);
                } else if let Some(must_be_respected) = body_pseudo_aligned {
                    doc = p::pseudo_aligned(doc, must_be_respected);
                }
                p::mk_self_delimited(doc, true)
            };
            if always_propagate_stickiness || p::is_bracketed(&body) {
                p::propagate_stickyness(body, f, Some(StickynessKind::PreferUnsticky))
            } else {
                f(body)
            }
        }
        BracketFormat::Sparse {
            sep,
            unindented_rb,
            stickyness_kind,
        } => {
            let body = p::aligned(body);
            let mut sparse = append(
                append(append(lb, hard_nested(append(sep.clone(), body))), sep),
                rb,
            );
            if unindented_rb {
                sparse = p::unindented(sparse, true);
            }
            // The less indented variant dominates, so the closing bracket is rendered at the
            // minimum of the indentation and the column of the opening bracket.
            let sticky_variant =
                p::mk_self_delimited(one_of(&[sparse.clone(), p::aligned(sparse)]), true);
            let non_sticky_variant = maybe_flattened(sticky_variant.clone());
            p::sticky(non_sticky_variant, sticky_variant, stickyness_kind)
        }
    }
}

/// `parens`
pub fn parens(lb_tk: TaggedDoc, body: TaggedDoc, rb_tk: TaggedDoc) -> TaggedDoc {
    bracketed(lb_tk, body, rb_tk, BracketFormat::dense())
}

/// `parenthesizedSeq`
pub fn parenthesized_seq(lb_tk: TaggedDoc, seq: TaggedDoc, rb_tk: TaggedDoc) -> TaggedDoc {
    bracketed(lb_tk, seq, rb_tk, BracketFormat::sparse(p::brk()))
}

/// `Types.Alt`
#[derive(Clone)]
pub struct Alt {
    pub flat: TaggedDoc,
    pub non_flat: TaggedDoc,
}

/// `alt` (`is_complex` defaults to `false` in Lean).
pub fn alt(sub_alts: &[TaggedDoc], arrow_tk: TaggedDoc, rhs: TaggedDoc, is_complex: bool) -> Alt {
    let combine_sub_alts = |sub_alts: &[TaggedDoc]| {
        if is_complex {
            lines(sub_alts)
        } else {
            horizontal_or_vertical(sub_alts, true)
        }
    };
    if is_always_empty(&arrow_tk) && is_always_empty(&rhs) {
        let sub_alts = combine_sub_alts(sub_alts);
        return Alt {
            flat: flattened(sub_alts.clone()),
            non_flat: sub_alts,
        };
    }
    let mut sub_alts: Vec<TaggedDoc> = sub_alts.iter().cloned().map(nested).collect();
    if let Some(last) = sub_alts.last_mut() {
        *last = hard_nested(last.clone());
    }
    let lhs = spaced_atomic(&[combine_sub_alts(&sub_alts), arrow_tk]);
    let non_sticky_doc = p::combine(vec![
        Component::with_sep_after(Some(lhs.clone()), Sep::wrapped(nl(), nested)),
        Component::some(rhs.clone()),
    ]);
    let flat = flattened(non_sticky_doc.clone());
    let Some(sticky_rhs) = p::get_sticky_q(&rhs) else {
        return Alt {
            flat,
            non_flat: non_sticky_doc,
        };
    };
    let sticky_doc = p::combine(vec![
        Component::with_sep_after(Some(lhs), Sep::wrapped(space(), nested)),
        Component::some(sticky_rhs.sticky_variant().clone()),
    ]);
    Alt {
        flat,
        non_flat: p::with_sticky_alt(
            non_sticky_doc,
            sticky_doc,
            WithStickyAltConfig::of_sticky(&sticky_rhs, false),
        ),
    }
}

/// `alts`: one alternative per line. With `allow_flattened_alts` (Lean's default), a block of
/// consecutive alternatives at the start and one at the end can be flattened, but not the
/// alternatives between them.
pub fn alts(alts: &[Alt], allow_flattened_alts: bool) -> TaggedDoc {
    if !allow_flattened_alts {
        let non_flat: Vec<TaggedDoc> = alts.iter().map(|a| a.non_flat.clone()).collect();
        return p::with_position(lines(&non_flat));
    }
    // Built from the last alternative to the first: `flat_suffix` flattens all of them from the
    // current one on, `middle` does not flatten the current one, and `doc` is `middle` or
    // flattens the current one and continues with `doc` (sharing keeps `doc` linear in size).
    let mut flat_suffix = empty();
    let mut middle: Option<TaggedDoc> = None;
    let mut doc = empty();
    for alt in alts.iter().rev() {
        let after_middle_alt = match &middle {
            None => empty(),
            Some(middle) => one_of(&[middle.clone(), flat_suffix.clone()]),
        };
        let new_middle = lines(&[alt.non_flat.clone(), after_middle_alt]);
        doc = one_of(&[lines(&[alt.flat.clone(), doc]), new_middle.clone()]);
        flat_suffix = lines(&[alt.flat.clone(), flat_suffix]);
        middle = Some(new_middle);
    }
    p::with_position(doc)
}

/// `Types.KeywordPrefixedSeqFormat`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeywordPrefixedSeqFormat {
    Sticky,
    NonSticky,
}

/// `keywordPrefixedSeq`
pub fn keyword_prefixed_seq(
    keyword_tk: TaggedDoc,
    seq: TaggedDoc,
    format: KeywordPrefixedSeqFormat,
) -> TaggedDoc {
    let doc = p::sticky_combine(keyword_tk, nl(), nested, seq, true);
    if format == KeywordPrefixedSeqFormat::Sticky {
        p::sticky(
            maybe_flattened(doc.clone()),
            doc,
            StickynessKind::PreferSticky,
        )
    } else {
        maybe_flattened(doc)
    }
}

/// `Types.KeywordPrefixedTermFormat`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeywordPrefixedTermFormat {
    Sticky,
    NonSticky,
}

/// `keywordPrefixedTerm` (`format` defaults to `.sticky` in Lean).
pub fn keyword_prefixed_term(
    keyword: TaggedDoc,
    term: TaggedDoc,
    format: KeywordPrefixedTermFormat,
) -> TaggedDoc {
    if is_always_empty(&term) {
        if is_always_empty(&keyword) {
            return empty();
        }
        return match format {
            KeywordPrefixedTermFormat::Sticky => {
                p::sticky(keyword.clone(), flattened(keyword), StickynessKind::Coequal)
            }
            KeywordPrefixedTermFormat::NonSticky => keyword,
        };
    }
    let non_sticky_doc = if permit_dense_layout(&term, false) {
        p::sticky_combine(
            hard_nested(keyword.clone()),
            space(),
            nested,
            term.clone(),
            true,
        )
    } else {
        maybe_flattened(p::sticky_combine(
            hard_nested(keyword.clone()),
            nl(),
            nested,
            term.clone(),
            true,
        ))
    };
    match format {
        KeywordPrefixedTermFormat::Sticky => {
            let flat_keyword = flattened(keyword);
            let (sticky_doc, kind) = match p::get_sticky_q(&term) {
                Some(sticky_term) if sticky_term.kind() == StickynessKind::PreferSticky => (
                    p::combine(vec![
                        Component::with_sep_after(Some(flat_keyword), Sep::wrapped(nl(), nested)),
                        Component::some(term),
                    ]),
                    StickynessKind::PreferSticky,
                ),
                Some(sticky_term) => (
                    p::sticky_combine(flat_keyword, nl(), nested, term, true),
                    sticky_term.kind(),
                ),
                None => (
                    p::sticky_combine(flat_keyword, nl(), nested, term, true),
                    StickynessKind::Coequal,
                ),
            };
            p::sticky(non_sticky_doc, sticky_doc, kind)
        }
        KeywordPrefixedTermFormat::NonSticky => non_sticky_doc,
    }
}

/// `keywordPrefixedAlts` (`format` defaults to `.sticky` in Lean).
pub fn keyword_prefixed_alts(
    keyword: TaggedDoc,
    alts_: &[Alt],
    format: KeywordPrefixedTermFormat,
) -> TaggedDoc {
    let alts_ = alts(alts_, true);
    let non_sticky_doc = lines(&[keyword.clone(), alts_.clone()]);
    match format {
        KeywordPrefixedTermFormat::Sticky => {
            let sticky_doc = lines(&[flattened(keyword), alts_]);
            p::sticky(non_sticky_doc, sticky_doc, StickynessKind::Coequal)
        }
        KeywordPrefixedTermFormat::NonSticky => non_sticky_doc,
    }
}

/// `Types.KeywordPrefixedSepArrayFormat`
#[derive(Clone)]
pub enum KeywordPrefixedSepArrayFormat {
    Sticky(SepArrayFormat),
    NonSticky(SepArrayFormat),
}

impl KeywordPrefixedSepArrayFormat {
    pub fn is_sticky(&self) -> bool {
        matches!(self, KeywordPrefixedSepArrayFormat::Sticky(_))
    }

    pub fn sep_array_format(&self) -> &SepArrayFormat {
        match self {
            KeywordPrefixedSepArrayFormat::Sticky(f)
            | KeywordPrefixedSepArrayFormat::NonSticky(f) => f,
        }
    }
}

/// `keywordPrefixedSepArray`
pub fn keyword_prefixed_sep_array(
    keyword: TaggedDoc,
    sep: &str,
    sep_array_: SepArray,
    format: &KeywordPrefixedSepArrayFormat,
) -> TaggedDoc {
    let sep_array_ = sep_array_normalize(sep, sep_array_, format.sep_array_format().trailing_sep());
    if sep_array_.elems_and_seps.len() == 1 {
        let term_format = if format.is_sticky() {
            KeywordPrefixedTermFormat::Sticky
        } else {
            KeywordPrefixedTermFormat::NonSticky
        };
        return keyword_prefixed_term(keyword, sep_array_.elems_and_seps[0].clone(), term_format);
    }
    let mut first_elem_flattened = sep_array_.clone();
    if let Some(first) = first_elem_flattened.elems_and_seps.first_mut() {
        *first = flattened(first.clone());
    }
    let sep_array_format = format.sep_array_format();
    let non_sticky_doc = one_of(&[
        p::combine(vec![
            Component::with_sep_after(
                Some(hard_nested(keyword.clone())),
                Sep::wrapped(space(), nested),
            ),
            Component::some(sep_array(sep, first_elem_flattened, sep_array_format)),
        ]),
        p::combine(vec![
            Component::with_sep_after(
                Some(hard_nested(keyword.clone())),
                Sep::wrapped(hard_nl(), nested),
            ),
            Component::some(sep_array(sep, sep_array_.clone(), sep_array_format)),
        ]),
    ]);
    if format.is_sticky() {
        let sticky_doc = p::combine(vec![
            Component::with_sep_after(Some(flattened(keyword)), Sep::wrapped(nl(), nested)),
            Component::some(sep_array(sep, sep_array_, sep_array_format)),
        ]);
        return p::sticky(non_sticky_doc, sticky_doc, StickynessKind::Coequal);
    }
    non_sticky_doc
}

/// `Types.KeywordPrefixedSepFillFormat`
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeywordPrefixedSepFillFormat {
    Sticky,
    NonSticky,
}

/// `keywordPrefixedSepFill`
pub fn keyword_prefixed_sep_fill(
    keyword: TaggedDoc,
    sep: &str,
    sep_array_: SepArray,
    format: KeywordPrefixedSepFillFormat,
) -> TaggedDoc {
    let sep_array_format = SepArrayFormat::FillUsingSpacedSep {
        after_elem: None,
        trailing_sep: TrailingSep::ExcludeTrailingSep,
    };
    let format = match format {
        KeywordPrefixedSepFillFormat::Sticky => {
            KeywordPrefixedSepArrayFormat::Sticky(sep_array_format)
        }
        KeywordPrefixedSepFillFormat::NonSticky => {
            KeywordPrefixedSepArrayFormat::NonSticky(sep_array_format)
        }
    };
    keyword_prefixed_sep_array(keyword, sep, sep_array_, &format)
}

/// `Types.KeywordSeparatedFormat` (`Default` is Lean's `{}`).
#[derive(Clone, Copy)]
pub struct KeywordSeparatedFormat {
    pub allow_flattening: bool,
    pub nested_rhs: bool,
}

impl Default for KeywordSeparatedFormat {
    fn default() -> Self {
        KeywordSeparatedFormat {
            allow_flattening: true,
            nested_rhs: true,
        }
    }
}

/// `keywordSeparated`
pub fn keyword_separated(
    lhs: TaggedDoc,
    keyword_tk: TaggedDoc,
    rhs: TaggedDoc,
    format: KeywordSeparatedFormat,
) -> TaggedDoc {
    let attach_rhs = |lhs: TaggedDoc| {
        let sep = if format.allow_flattening {
            nl()
        } else {
            hard_nl()
        };
        let wrap: fn(TaggedDoc) -> TaggedDoc = if format.nested_rhs { nested } else { |d| d };
        if format.allow_flattening {
            p::sticky_combine(lhs, sep, wrap, rhs.clone(), true)
        } else {
            p::combine(vec![
                Component::with_sep_after(Some(lhs), Sep::wrapped(sep, wrap)),
                Component::some(rhs.clone()),
            ])
        }
    };
    if is_always_empty(&keyword_tk) {
        return maybe_flattened(attach_rhs(lhs));
    }
    let trailing_keyword_lhs = spaced_atomic(&[lhs, keyword_tk]);
    let trailing_keyword_lhs = if is_always_empty(&rhs) || !format.nested_rhs {
        trailing_keyword_lhs
    } else {
        hard_nested(trailing_keyword_lhs)
    };
    maybe_flattened(attach_rhs(trailing_keyword_lhs))
}

/// `Types.ApplicationFormat`
#[derive(Clone, Copy)]
pub struct ApplicationFormat {
    pub hard_nested_first_term: bool,
    pub sparse: bool,
    pub parenthesize: bool,
    pub respect_pseudo_alignment: bool,
}

impl Default for ApplicationFormat {
    /// `application`'s default format, `{ parenthesize := true, respectPseudoAlignment := true }`.
    fn default() -> Self {
        ApplicationFormat {
            hard_nested_first_term: true,
            sparse: false,
            parenthesize: true,
            respect_pseudo_alignment: true,
        }
    }
}

/// `applicationWithSomeFilled`: each term with whether it may be filled (`Fillable`).
pub fn application_with_some_filled(
    terms: &[(TaggedDoc, bool)],
    format: ApplicationFormat,
) -> TaggedDoc {
    let mut fillable_terms: Vec<(TaggedDoc, bool)> = terms
        .iter()
        .filter(|(d, _)| !is_always_empty(d))
        .cloned()
        .collect();
    if fillable_terms.is_empty() {
        return empty();
    }
    if fillable_terms.len() == 1 {
        return fillable_terms[0].0.clone();
    }
    if format.hard_nested_first_term {
        fillable_terms[0].0 = hard_nested(fillable_terms[0].0.clone());
    }
    // Lean's `enableAppArgBracketProtection` is `false`, so `parenthesize` brackets no argument.
    let mut app = p::fill_some_using_space(&fillable_terms);
    let terms: Vec<TaggedDoc> = fillable_terms.iter().map(|(d, _)| d.clone()).collect();
    let allow_fill_last = fillable_terms[fillable_terms.len() - 1].1;
    let dense = |terms: &[TaggedDoc]| {
        let n = terms.len();
        p::combine(vec![
            Component::some(flattened(p::join_using(&space(), &terms[..n - 1]))),
            Component::with_sep_before(Some(terms[n - 1].clone()), Sep::plain(space())),
        ])
    };
    let add_sticky_alt = |app: &TaggedDoc, eligible_kinds: &[StickynessKind]| {
        if !allow_fill_last {
            return None;
        }
        let last = &terms[terms.len() - 1];
        let kind = p::get_stickyness_kind_q(last)?;
        if !eligible_kinds.contains(&kind) {
            return None;
        }
        let last_term_sticky = p::get_sticky_q(last).expect("a sticky term");
        let mut sticky_terms = terms.clone();
        let n = sticky_terms.len();
        sticky_terms[n - 1] = last_term_sticky.sticky_variant().clone();
        Some(p::with_sticky_alt(
            app.clone(),
            dense(&sticky_terms),
            WithStickyAltConfig::of_sticky(&last_term_sticky, true),
        ))
    };
    let add_dense_alt = |app: &TaggedDoc| {
        if format.sparse || terms.len() != 2 {
            return None;
        }
        if !permit_dense_layout(&terms[1], format.respect_pseudo_alignment) {
            return None;
        }
        Some(one_of(&[dense(&terms), app.clone()]))
    };
    if let Some(a) = add_sticky_alt(
        &app,
        &[StickynessKind::Coequal, StickynessKind::PreferSticky],
    ) {
        app = a;
    } else if let Some(a) = add_dense_alt(&app) {
        app = a;
    } else if let Some(a) = add_sticky_alt(&app, &[StickynessKind::PreferUnsticky]) {
        app = a;
    }
    let doc = maybe_flattened(nested(app));
    let first = &fillable_terms[0].0;
    if is_aligned(first.doc()) {
        p::pseudo_aligned(doc, true)
    } else if let Some(must_be_respected) = p::get_pseudo_aligned_q(first) {
        p::pseudo_aligned(doc, must_be_respected)
    } else {
        doc
    }
}

/// `application`
pub fn application(terms: &[TaggedDoc], format: ApplicationFormat) -> TaggedDoc {
    let terms: Vec<(TaggedDoc, bool)> = terms.iter().map(|t| (t.clone(), true)).collect();
    application_with_some_filled(&terms, format)
}

/// `Types.PseudoApplicationFormat` (`Default` is Lean's `{}`).
#[derive(Clone, Copy)]
pub struct PseudoApplicationFormat {
    pub hard_nested_first_term: bool,
    pub sparse: bool,
    pub parenthesize: bool,
    pub respect_pseudo_alignment: bool,
}

impl Default for PseudoApplicationFormat {
    fn default() -> Self {
        PseudoApplicationFormat {
            hard_nested_first_term: true,
            sparse: false,
            parenthesize: false,
            respect_pseudo_alignment: false,
        }
    }
}

impl PseudoApplicationFormat {
    /// `Types.PseudoApplicationFormat.toApplicationFormat`
    pub fn to_application_format(self) -> ApplicationFormat {
        ApplicationFormat {
            hard_nested_first_term: self.hard_nested_first_term,
            sparse: self.sparse,
            parenthesize: self.parenthesize,
            respect_pseudo_alignment: self.respect_pseudo_alignment,
        }
    }
}

/// `pseudoApplication`
pub fn pseudo_application(terms: &[TaggedDoc], format: PseudoApplicationFormat) -> TaggedDoc {
    application(terms, format.to_application_format())
}

/// `metaApplication.Term`
#[derive(Clone)]
pub enum MetaApplicationTerm {
    Sep(TaggedDoc),
    Elems(Vec<TaggedDoc>),
}

impl MetaApplicationTerm {
    /// `metaApplication.Term.ofSepArray`
    pub fn of_sep_array(elems: &SepArray) -> Vec<MetaApplicationTerm> {
        elems
            .elems_and_seps
            .iter()
            .enumerate()
            .map(|(i, doc)| {
                if i % 2 == 0 {
                    MetaApplicationTerm::Elems(vec![doc.clone()])
                } else {
                    MetaApplicationTerm::Sep(doc.clone())
                }
            })
            .collect()
    }
}

/// `metaApplication`
pub fn meta_application(lb: TaggedDoc, terms: &[MetaApplicationTerm], rb: TaggedDoc) -> TaggedDoc {
    let mut terms: Vec<MetaApplicationTerm> = terms
        .iter()
        .map(|t| match t {
            MetaApplicationTerm::Sep(s) => MetaApplicationTerm::Sep(s.clone()),
            MetaApplicationTerm::Elems(docs) => MetaApplicationTerm::Elems(non_empty(docs)),
        })
        .collect();
    let first_elems_idx = terms
        .iter()
        .position(|t| matches!(t, MetaApplicationTerm::Elems(es) if !es.is_empty()));
    if terms.len() > 1
        && let Some(i) = first_elems_idx
        && let MetaApplicationTerm::Elems(es) = &mut terms[i]
    {
        es[0] = hard_nested(es[0].clone());
    }
    let terms = SepArray::new(
        terms
            .into_iter()
            .map(|t| match t {
                MetaApplicationTerm::Sep(s) => s,
                MetaApplicationTerm::Elems(elems) => fill(&elems),
            })
            .collect(),
    );
    let terms = sep_fill(",", terms);
    bracketed(lb, terms, rb, BracketFormat::dense())
}

/// `pipeOperator`
pub fn pipe_operator(chain: &[TaggedDoc]) -> TaggedDoc {
    let format = InfixOperatorFormat::Dense {
        hard_nested_first_operand: true,
        trailing_operator: true,
        spacing: true,
        respect_pseudo_alignment: true,
    };
    infix_operator(chain, format)
}

/// `Types.Block`; a plain `TaggedDoc` converts with Lean's defaults (`Coe TaggedDoc Types.Block`).
#[derive(Clone)]
pub struct Block {
    pub block: TaggedDoc,
    pub hard_nested_if_first: bool,
}

impl From<TaggedDoc> for Block {
    fn from(block: TaggedDoc) -> Self {
        Block {
            block,
            hard_nested_if_first: true,
        }
    }
}

/// `Types.BlocksFormat` (`Default` is Lean's `{}`).
#[derive(Clone, Copy)]
pub struct BlocksFormat {
    pub nested: bool,
}

impl Default for BlocksFormat {
    fn default() -> Self {
        BlocksFormat { nested: true }
    }
}

/// `blocks`
pub fn blocks(blocks: &[Block], format: BlocksFormat) -> TaggedDoc {
    let blocks: Vec<&Block> = blocks
        .iter()
        .filter(|b| !is_always_empty(&b.block))
        .collect();
    if blocks.is_empty() {
        return empty();
    }
    let initial = blocks[0];
    if blocks.len() == 1 {
        return initial.block.clone();
    }
    let mut acc = if initial.hard_nested_if_first {
        hard_nested(initial.block.clone())
    } else {
        initial.block.clone()
    };
    for (i, b) in blocks.iter().enumerate().skip(1) {
        let non_sticky_acc = maybe_flattened(p::combine(vec![
            Component::with_sep_after(Some(acc.clone()), Sep::plain(nl())),
            Component::some(b.block.clone()),
        ]));
        let Some(sticky) = p::get_sticky_q(&b.block) else {
            acc = non_sticky_acc;
            continue;
        };
        let mut sticky_acc = p::combine(vec![
            Component::with_sep_after(Some(flattened(acc)), Sep::plain(space())),
            Component::some(sticky.sticky_variant().clone()),
        ]);
        if b.hard_nested_if_first && i < blocks.len() - 1 {
            sticky_acc = hard_nested(sticky_acc);
        }
        acc = p::with_sticky_alt(
            non_sticky_acc,
            sticky_acc,
            WithStickyAltConfig::of_sticky(&sticky, true),
        );
    }
    if format.nested {
        acc = nested(acc);
    }
    acc
}

/// `tuple`
pub fn tuple(lb: TaggedDoc, sep: &str, fields: SepArray, rb: TaggedDoc) -> TaggedDoc {
    let fields = sep_array_normalize(sep, fields, TrailingSep::ExcludeTrailingSep);
    if fields.elems_and_seps.len() == 1 {
        let format = BracketFormat::Dense {
            spacing: false,
            always_propagate_stickiness: false,
        };
        return bracketed(lb, fields.elems_and_seps[0].clone(), rb, format);
    }
    let fields = sep_array(
        sep,
        fields,
        &SepArrayFormat::JoinUsingSep {
            after_elem: None,
            after_sep: Some(nl()),
            trailing_sep: TrailingSep::ExcludeTrailingSep,
        },
    );
    let format = BracketFormat::Sparse {
        sep: p::brk(),
        unindented_rb: true,
        stickyness_kind: StickynessKind::Coequal,
    };
    bracketed(lb, fields, rb, format)
}

/// `Types.ArrayLitFormat` (`Default` is Lean's `{}`).
#[derive(Clone, Copy)]
pub struct ArrayLitFormat {
    pub spacing: bool,
    pub unindented_rb: bool,
}

impl Default for ArrayLitFormat {
    fn default() -> Self {
        ArrayLitFormat {
            spacing: false,
            unindented_rb: true,
        }
    }
}

/// `collection`
pub fn collection(
    lb: TaggedDoc,
    sep: &str,
    elems: SepArray,
    rb: TaggedDoc,
    format: ArrayLitFormat,
) -> TaggedDoc {
    let mut elems = sep_array_normalize(sep, elems, TrailingSep::ExcludeTrailingSep);
    if elems.num_elems() > 1 {
        elems.elems_and_seps[0] = hard_nested(elems.elems_and_seps[0].clone());
    }
    let fields = nested(sep_fill(sep, elems));
    let format = BracketFormat::Dense {
        spacing: format.spacing,
        always_propagate_stickiness: true,
    };
    let doc = bracketed(lb, fields, rb, format);
    p::sticky(doc.clone(), doc, StickynessKind::PreferSticky)
}

/// `keywordPrefixedCollection`
pub fn keyword_prefixed_collection(
    keyword: TaggedDoc,
    lb: TaggedDoc,
    sep: &str,
    elems: SepArray,
    rb: TaggedDoc,
    format: ArrayLitFormat,
) -> TaggedDoc {
    let collection = collection(lb, sep, elems, rb, format);
    p::propagate_stickyness(
        collection,
        move |collection| nested(spaced_atomic(&[keyword.clone(), collection])),
        None,
    )
}

/// `Types.SignatureKind` (`Local`'s `respect_pseudo_alignment` defaults to `true` in Lean).
#[derive(Clone, Copy)]
pub enum SignatureKind {
    Local { respect_pseudo_alignment: bool },
    Global,
}

/// `signature` (`lvals_layout` defaults to `horizontalOrVertical` in Lean). `lval` should be
/// present so that the binders and the type are separated from the token before them by a
/// newline when they must be split.
fn signature(
    lvals: &[TaggedDoc],
    binder_groups: &[Vec<Vec<TaggedDoc>>],
    type_ascription_tk: TaggedDoc,
    type_: TaggedDoc,
    kind: SignatureKind,
    lvals_layout: fn(&[TaggedDoc]) -> TaggedDoc,
) -> TaggedDoc {
    let mut lvals = non_empty(lvals);
    let binder_groups: Vec<Vec<Vec<TaggedDoc>>> = binder_groups
        .iter()
        .filter_map(|group| {
            let group: Vec<Vec<TaggedDoc>> = group
                .iter()
                .map(|sub_group| non_empty(sub_group))
                .filter(|sub_group| !sub_group.is_empty())
                .collect();
            (!group.is_empty()).then_some(group)
        })
        .collect();
    let keep = lvals.len() <= 1
        && is_always_empty(&type_)
        && is_always_empty(&type_ascription_tk)
        && binder_groups.is_empty();
    if !keep && let Some(first) = lvals.first_mut() {
        *first = hard_nested(first.clone());
    }
    let format = match kind {
        SignatureKind::Local {
            respect_pseudo_alignment,
        } => InfixOperatorFormat::Dense {
            hard_nested_first_operand: false,
            trailing_operator: false,
            spacing: true,
            respect_pseudo_alignment,
        },
        SignatureKind::Global => InfixOperatorFormat::Sparse {
            hard_nested_first_operand: false,
            trailing_operator: false,
            spacing: true,
            aligned_operators: false,
            separate_final_operand: false,
        },
    };
    let binder_groups: Vec<TaggedDoc> = binder_groups
        .iter()
        .map(|g| p::fill_using_space_with_soft_boundaries(g))
        .collect();
    let binder_groups = horizontal_or_vertical(&binder_groups, true);
    nested(type_ascription(
        horizontal_or_vertical(&[lvals_layout(&lvals), binder_groups], true),
        type_ascription_tk,
        type_,
        format,
    ))
}

fn horizontal_or_vertical_spaced(terms: &[TaggedDoc]) -> TaggedDoc {
    horizontal_or_vertical(terms, true)
}

/// `localSignature`
pub fn local_signature(
    lvals: &[TaggedDoc],
    binder_groups: &[Vec<Vec<TaggedDoc>>],
    type_ascription_tk: TaggedDoc,
    type_: TaggedDoc,
) -> TaggedDoc {
    let kind = SignatureKind::Local {
        respect_pseudo_alignment: true,
    };
    signature(
        lvals,
        binder_groups,
        type_ascription_tk,
        type_,
        kind,
        horizontal_or_vertical_spaced,
    )
}

/// `globalSignature`
pub fn global_signature(
    lvals: &[TaggedDoc],
    binder_groups: &[Vec<Vec<TaggedDoc>>],
    type_ascription_tk: TaggedDoc,
    type_: TaggedDoc,
) -> TaggedDoc {
    signature(
        lvals,
        binder_groups,
        type_ascription_tk,
        type_,
        SignatureKind::Global,
        horizontal_or_vertical_spaced,
    )
}

/// `assignmentDeclaration` (`sticky` defaults to `false` in Lean).
pub fn assignment_declaration(
    signature: TaggedDoc,
    separation_tk: TaggedDoc,
    body: TaggedDoc,
    sticky: bool,
) -> TaggedDoc {
    let doc = maybe_flattened(
        if is_always_empty(&separation_tk) && is_always_empty(&body) {
            signature.clone()
        } else {
            let lhs = p::combine(vec![
                Component::with_sep_after(
                    Some(hard_nested(signature.clone())),
                    Sep::plain(space()),
                ),
                Component::some(separation_tk.clone()),
            ]);
            p::sticky_combine(lhs, nl(), nested, body.clone(), true)
        },
    );
    if !sticky {
        return doc;
    }
    let lhs = p::combine(vec![
        Component::with_sep_after(Some(flattened(signature)), Sep::plain(space())),
        Component::some(separation_tk),
    ]);
    let (sticky_variant, kind) = match p::get_sticky_q(&body) {
        Some(sticky_body) => {
            let allow_flattening = sticky_body.kind() != StickynessKind::PreferSticky;
            (
                p::sticky_combine(lhs, nl(), nested, body, allow_flattening),
                sticky_body.kind(),
            )
        }
        None => (
            p::sticky_combine(lhs, nl(), nested, body, true),
            StickynessKind::Coequal,
        ),
    };
    p::sticky(doc, sticky_variant, kind)
}

/// `matchDeclaration`
pub fn match_declaration(signature: TaggedDoc, match_alts: TaggedDoc) -> TaggedDoc {
    if is_always_empty(&match_alts) {
        return signature;
    }
    p::combine(vec![
        Component::with_sep_after(
            Some(hard_nested(signature)),
            Sep::wrapped(hard_nl(), nested),
        ),
        Component::some(match_alts),
    ])
}

/// `whereDeclaration`
pub fn where_declaration(signature: TaggedDoc, where_tk: TaggedDoc, body: TaggedDoc) -> TaggedDoc {
    let format = KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs: true,
    };
    keyword_separated(signature, where_tk, body, format)
}

/// `binder` (`kind` defaults to `.local (respectPseudoAlignment := false)` in Lean).
#[allow(clippy::too_many_arguments)]
pub fn binder(
    lbs: &[TaggedDoc],
    lhses: &[TaggedDoc],
    sub_binder_groups: &[Vec<Vec<TaggedDoc>>],
    type_ascription_tk_q: TaggedDoc,
    type_q: TaggedDoc,
    colon_eq_tk_q: TaggedDoc,
    default_q: TaggedDoc,
    rbs: &[TaggedDoc],
    kind: SignatureKind,
) -> TaggedDoc {
    let lbs = atomic(lbs);
    let binder_signature = signature(
        lhses,
        sub_binder_groups,
        type_ascription_tk_q,
        type_q,
        kind,
        fill,
    );
    let simple_binder = assignment_declaration(binder_signature, colon_eq_tk_q, default_q, false);
    let rbs = atomic(rbs);
    parens(lbs, simple_binder, rbs)
}

/// `Types.LetTermFormat` (`Default` is Lean's `{}`).
#[derive(Clone, Copy, Default)]
pub struct LetTermFormat {
    pub separate_signature_and_decl: bool,
}

/// `letDecl`
pub fn let_decl(
    keyword_tk: TaggedDoc,
    config: TaggedDoc,
    decl: TaggedDoc,
    format: LetTermFormat,
) -> TaggedDoc {
    let signature = pseudo_application(&[keyword_tk, config], PseudoApplicationFormat::default());
    let signature_sep = if format.separate_signature_and_decl {
        nl()
    } else {
        space()
    };
    nested(maybe_flattened(p::combine(vec![
        Component::with_sep_after(Some(signature), Sep::plain(signature_sep)),
        Component::some(decl),
    ])))
}

/// `Types.QuantifierHead`
#[derive(Clone)]
pub struct QuantifierHead {
    pub quantifier: TaggedDoc,
    pub binder_groups: Vec<Vec<Vec<TaggedDoc>>>,
    pub type_ascription_tk_q: TaggedDoc,
    pub type_q: TaggedDoc,
    pub separation_tk: TaggedDoc,
}

/// `quantified`
pub fn quantified(quantifier_heads: &[QuantifierHead], body: TaggedDoc) -> TaggedDoc {
    if quantifier_heads.is_empty() {
        return body;
    }
    let mut components: Vec<(TaggedDoc, bool)> = quantifier_heads
        .iter()
        .map(|qh| {
            let signature = local_signature(
                &[],
                &qh.binder_groups,
                qh.type_ascription_tk_q.clone(),
                qh.type_q.clone(),
            );
            let head = prefix_operator(
                qh.quantifier.clone(),
                atomic(&[signature, qh.separation_tk.clone()]),
                PrefixOperatorFormat::WithSpacing,
            );
            (hard_nested(head), true)
        })
        .collect();
    components.push((body, false));
    let quantifiers = p::fill_some_using_space_wrapping(&components, nested);
    p::pseudo_aligned(maybe_flattened(quantifiers), false)
}

/// `subtype`
pub fn subtype(
    lb_tk: TaggedDoc,
    lhs: TaggedDoc,
    sep_tk: TaggedDoc,
    rhs: TaggedDoc,
    rb_tk: TaggedDoc,
    format: BracketFormat,
) -> TaggedDoc {
    let infix_format = InfixOperatorFormat::Dense {
        hard_nested_first_operand: true,
        trailing_operator: false,
        spacing: true,
        respect_pseudo_alignment: false,
    };
    let body = p::pseudo_aligned(infix_operator(&[lhs, sep_tk, rhs], infix_format), false);
    bracketed(lb_tk, body, rb_tk, format)
}

/// `Types.ElseIf`
#[derive(Clone)]
pub struct ElseIf {
    pub else_tk: TaggedDoc,
    pub if_tk: TaggedDoc,
    pub cond: TaggedDoc,
    pub then_tk: TaggedDoc,
    pub then_block: TaggedDoc,
}

/// `conditional`
#[allow(clippy::too_many_arguments)]
pub fn conditional(
    if_tk: TaggedDoc,
    cond: TaggedDoc,
    then_tk: TaggedDoc,
    then_block: TaggedDoc,
    else_ifs: &[ElseIf],
    else_tk: TaggedDoc,
    else_block: TaggedDoc,
    allow_flattening: bool,
) -> TaggedDoc {
    let else_ifs: Vec<ElseIf> = else_ifs
        .iter()
        .filter(|e| {
            ![&e.else_tk, &e.if_tk, &e.cond, &e.then_tk, &e.then_block]
                .iter()
                .all(|d| is_always_empty(d))
        })
        .cloned()
        .collect();
    let allow_flattening = allow_flattening && else_ifs.is_empty();
    let mut all = vec![ElseIf {
        else_tk: empty(),
        if_tk,
        cond,
        then_tk,
        then_block,
    }];
    all.extend(else_ifs);
    let attach_block_to_token = |tk: TaggedDoc, block: TaggedDoc, allow_flattening: bool| {
        p::sticky_combine(tk, nl(), nested, block, allow_flattening)
    };
    let mk = |allow_flattening: bool| {
        let mut blocks: Vec<TaggedDoc> = all
            .iter()
            .map(|e| {
                let tk = spaced_atomic(&[e.else_tk.clone(), e.if_tk.clone()]);
                let head =
                    pseudo_application(&[tk, e.cond.clone()], PseudoApplicationFormat::default());
                let then_ = attach_block_to_token(
                    e.then_tk.clone(),
                    e.then_block.clone(),
                    allow_flattening,
                );
                p::combine(vec![
                    Component::with_sep_after(Some(hard_nested(head)), Sep::plain(space())),
                    Component::some(then_),
                ])
            })
            .collect();
        blocks.push(attach_block_to_token(
            else_tk.clone(),
            else_block.clone(),
            allow_flattening,
        ));
        let blocks = blocks
            .into_iter()
            .map(|b| Component::with_sep_after(Some(b), Sep::plain(nl())))
            .collect();
        p::aligned(p::combine(blocks))
    };
    if allow_flattening {
        one_of(&[flattened(mk(true)), mk(false)])
    } else {
        p::unflattenable(mk(false))
    }
}

/// `strLit`
pub fn str_lit(prefix: TaggedDoc, str: TaggedDoc) -> TaggedDoc {
    p::mk_self_delimited(atomic(&[prefix, str]), false)
}
/// `Lean.Fmt.Layouts.instCoeTaggedDocBlock._lam_0`: `⟨d, true⟩`, `hardNestedIfFirst` defaulting to
/// `true`.
#[lean_obj::lean_export("Lean.Fmt.Layouts.instCoeTaggedDocBlock._lam_0")]
pub fn inst_coe_tagged_doc_block_lam_0(
    block: TaggedDoc,
) -> lean_types::lean::fmt::fmt_m::layouts::Block {
    use lean_types::lean::fmt::fmt_m::layouts::BlockApi as _;
    lean_types::lean::fmt::fmt_m::layouts::Block::mk(block, true)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_fmt_layouts_instcoetaggeddocblock_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_Layouts_instCoeTaggedDocBlock___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.Layouts.instCoeTaggedDocBlock", module = "Lean.Fmt.FmtM.Layouts")] pub c_l_lean_fmt_layouts_instcoetaggeddocblock "Lean.Fmt.Layouts.instCoeTaggedDocBlock" = {
        let x_1 = c_l_lean_fmt_layouts_instcoetaggeddocblock_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_layouts_instcoetaggeddocblock_closed_0 "Lean.Fmt.Layouts.instCoeTaggedDocBlock._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_layouts_instcoetaggeddocblock_lam_0_0());
        x_1
    } }
}
