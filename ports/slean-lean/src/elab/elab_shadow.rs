//! Stage 4c's differential shadow (spec 027 FR37): in a build with the `elab-shadow` feature, every
//! term the native arena elaborator answers ([`arena_elab::try_elab_term`]) is elaborated again by
//! the ported elaborator (`elabUsingElabFns`) from the same saved state, and what each leaves is
//! compared: the term (its metavariables instantiated) or the exception, the metavariables FR28
//! registers that are still unassigned (synthetic ones with their types, their syntax and what their
//! kinds hold, an instance's extra message among it; the pending ones in order; their error contexts
//! and argument names), the universe metavariables' error contexts, the postponed universe
//! constraints, the auto-bound universe names, the `let rec`s to lift, the macro scope, the auxiliary
//! declaration name generator, the new messages and the new info trees. Generated metavariable, universe metavariable, unique and free variable
//! ids (`_uniq.N`, `?m.N`, `?u.N`, `_fvar.N`) are compared up to one consistent renaming per term
//! (spec 001 DEC-9), as is a cached hash that only a renamed name below it explains; the name
//! generator's counter, the metavariable context's internal declarations and the caches are not
//! compared. The ported elaborator's outcome and state are kept, so a difference is reported where
//! it happens and does not cascade. A native decline must leave the state untouched; that is
//! checked too.
//!
//! Every difference is one line on standard error, `elab-shadow: MISMATCH <part> at
//! <file>:<line>:<col> [<kind>] <syntax>: <native> vs <ported>`; `SLEAN_LOG=elab-shadow` also logs
//! each comparison. Only the shadow build (`cargo xtask slean --elab-shadow`) has this module: the
//! shipped toolchain runs the native elaborator alone.

use lean_obj::graph::{Node, node};
use lean_obj::{Obj, Value as _};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::lean::core_m::{SavedStateApi as _, StateApi as _};
use lean_types::lean::elab::term::term_elab_m::{
    LevelMVarErrorInfo, LevelMVarErrorInfoApi as _, MVarErrorInfo, MVarErrorInfoApi as _,
    MVarErrorKind, MVarErrorKindView, SyntheticMVarDecl, SyntheticMVarDeclApi as _,
    SyntheticMVarKind, SyntheticMVarKindView, TermSavedState, TermSavedStateApi as _,
    TermStateApi as _,
};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::{PostponedEntryApi as _, SavedStateApi as _, StateApi as _};
use lean_types::lean::metavar_context::{
    MetavarContext, MetavarContextApi as _, MetavarDeclApi as _,
};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt as _;
use std::collections::HashMap;

use crate::meta::term::TermResult;

/// The pairs of objects a comparison visits at most (a pair it could not finish counts as
/// different).
const BUDGET: usize = 20_000_000;

/// The numbers of a generated name `_uniq.N` (`_uniq.N.M` for a child generator's), outermost
/// first; `None` for any other object.
fn uniq_path(o: &Obj) -> Option<Vec<u64>> {
    let mut nums = Vec::new();
    let mut cur = o.clone();
    loop {
        match node(&cur) {
            // `Name.num p n` (and its cached hash).
            Node::Ctor {
                tag: 2,
                fields: [p, n],
                ..
            } => {
                nums.push(n.unbox()? as u64);
                cur = p.clone();
            }
            // `Name.str .anonymous "_uniq"`.
            Node::Ctor {
                tag: 1,
                fields: [p, s],
                ..
            } => {
                let Node::String(bytes) = node(s) else {
                    return None;
                };
                if p.unbox() != Some(0) || bytes != b"_uniq\0" || nums.is_empty() {
                    return None;
                }
                nums.reverse();
                return Some(nums);
            }
            _ => return None,
        }
    }
}

/// Whether `o` is a name generator (`NameGenerator`: a `_uniq` prefix and a counter), whose
/// counter DEC-9 does not compare.
fn is_name_generator(o: &Obj) -> bool {
    match node(o) {
        Node::Ctor {
            tag: 0,
            fields: [prefix, idx],
            scalars: [],
        } => {
            idx.is_scalar()
                && (uniq_path(prefix).is_some()
                    || matches!(node(prefix), Node::Ctor { tag: 1, fields: [p, s], .. }
                        if p.unbox() == Some(0)
                            && matches!(node(s), Node::String(b) if b == b"_uniq\0")))
        }
        _ => false,
    }
}

/// A comparison of two object graphs up to one consistent renaming of generated names.
#[derive(Default)]
struct Cmp {
    a2b: HashMap<Vec<u64>, Vec<u64>>,
    b2a: HashMap<Vec<u64>, Vec<u64>>,
    /// Pairs found equal, with whether a renamed name lies below them.
    seen: HashMap<(usize, usize), bool>,
    budget: usize,
}

impl Cmp {
    fn new() -> Cmp {
        Cmp {
            budget: BUDGET,
            ..Cmp::default()
        }
    }

    /// Whether `a` and `b` are the same value up to the renaming (extended as names are met), and
    /// whether a renamed name lies below them.
    fn eq(&mut self, a: &Obj, b: &Obj) -> Option<bool> {
        if a.ptr_eq(b) {
            return Some(false);
        }
        if a.is_scalar() || b.is_scalar() {
            return None;
        }
        if let Some(&r) = self.seen.get(&(a.addr(), b.addr())) {
            return Some(r);
        }
        if self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        if let (Some(pa), Some(pb)) = (uniq_path(a), uniq_path(b)) {
            let ok = match (self.a2b.get(&pa), self.b2a.get(&pb)) {
                (Some(x), _) if *x != pb => false,
                (_, Some(y)) if *y != pa => false,
                _ => {
                    self.a2b.insert(pa.clone(), pb.clone());
                    self.b2a.insert(pb.clone(), pa.clone());
                    true
                }
            };
            return ok.then_some(pa != pb);
        }
        if is_name_generator(a) && is_name_generator(b) {
            return Some(true);
        }
        let mut renamed = false;
        let ok = match (node(a), node(b)) {
            (
                Node::Ctor {
                    tag: ta,
                    fields: fa,
                    scalars: sa,
                },
                Node::Ctor {
                    tag: tb,
                    fields: fb,
                    scalars: sb,
                },
            ) => {
                ta == tb && sa.len() == sb.len() && fa.len() == fb.len() && {
                    let fields = self.all(fa, fb, &mut renamed);
                    // A cached hash in the first scalar word may differ where a renamed name
                    // below explains it.
                    fields && (sa == sb || (renamed && sa.len() >= 8 && sa[8..] == sb[8..]))
                }
            }
            (Node::Array(fa), Node::Array(fb)) => self.all(fa, fb, &mut renamed),
            (
                Node::ScalarArray { elem: ea, data: da },
                Node::ScalarArray { elem: eb, data: db },
            ) => ea == eb && da == db,
            (Node::String(sa), Node::String(sb)) => sa == sb,
            // A big natural number, by its value.
            (Node::Opaque(250), Node::Opaque(250)) => {
                lean_obj::Nat::cast_ref(a) == lean_obj::Nat::cast_ref(b)
            }
            (
                Node::Closure {
                    fun: ga,
                    arity: na,
                    fixed: fa,
                },
                Node::Closure {
                    fun: gb,
                    arity: nb,
                    fixed: fb,
                },
            ) => ga == gb && na == nb && self.all(fa, fb, &mut renamed),
            (Node::Thunk(Some(x)), Node::Thunk(Some(y))) | (Node::Ref(x), Node::Ref(y)) => {
                match self.eq(x, y) {
                    Some(r) => {
                        renamed |= r;
                        true
                    }
                    None => false,
                }
            }
            _ => false,
        };
        if !ok {
            return None;
        }
        self.seen.insert((a.addr(), b.addr()), renamed);
        Some(renamed)
    }

    fn all(&mut self, fa: &[Obj], fb: &[Obj], renamed: &mut bool) -> bool {
        fa.len() == fb.len()
            && fa.iter().zip(fb).all(|(x, y)| match self.eq(x, y) {
                Some(r) => {
                    *renamed |= r;
                    true
                }
                None => false,
            })
    }
}

/// A short description of `o` for a report.
fn describe(o: &Obj) -> String {
    if let Some(p) = uniq_path(o) {
        return format!("_uniq.{p:?}");
    }
    match node(o) {
        Node::Scalar(raw) => format!("scalar {}", raw >> 1),
        Node::Ctor {
            tag,
            fields,
            scalars,
        } => format!("tag {tag} objs {} scalars {:?}", fields.len(), scalars),
        Node::Array(f) => format!("array of {}", f.len()),
        Node::ScalarArray { elem, data } => format!("scalar array {elem} x {}", data.len()),
        Node::String(s) => format!("string {:?}", String::from_utf8_lossy(s)),
        Node::Closure { arity, fixed, .. } => {
            format!("closure of arity {arity} with {} fixed", fixed.len())
        }
        Node::Thunk(v) => format!(
            "thunk ({})",
            if v.is_some() {
                "computed"
            } else {
                "not computed"
            }
        ),
        Node::Ref(_) => "reference".into(),
        Node::Opaque(t) => format!("object of kind {t}"),
    }
}

/// Where `a` and `b` (which differ up to renaming) first differ: the path of field indices and what
/// is found there. `cmp` holds the renaming the comparison made before.
fn where_differs(cmp: &Cmp, a: &Obj, b: &Obj, depth: usize) -> String {
    let differ = |x: &Obj, y: &Obj| {
        let mut c = Cmp {
            a2b: cmp.a2b.clone(),
            b2a: cmp.b2a.clone(),
            ..Cmp::new()
        };
        c.eq(x, y).is_none()
    };
    let pair = match (node(a), node(b)) {
        (
            Node::Ctor {
                tag: ta,
                fields: fa,
                ..
            },
            Node::Ctor {
                tag: tb,
                fields: fb,
                ..
            },
        ) if ta == tb && fa.len() == fb.len() && depth > 0 => Some((fa, fb, format!("{ta}"))),
        (Node::Array(fa), Node::Array(fb)) if fa.len() == fb.len() && depth > 0 => {
            Some((fa, fb, "array".to_string()))
        }
        _ => None,
    };
    let Some((fa, fb, label)) = pair else {
        return format!("[{}] vs [{}]", describe(a), describe(b));
    };
    for (i, (x, y)) in fa.iter().zip(fb).enumerate() {
        if differ(x, y) {
            return format!("{label}.{i} {}", where_differs(cmp, x, y, depth - 1));
        }
    }
    format!(
        "[{}] vs [{}] (their fields agree)",
        describe(a),
        describe(b)
    )
}

/// `text` with generated ids numbered by first appearance, each kind on its own (DEC-9); a child
/// generator's id is its whole path (`_uniq.7.12`, a proof elaborated on its own thread).
fn normalize_ids(text: &str) -> String {
    const KINDS: [&str; 5] = ["?m.", "?u.", "_uniq.", "_fvar.", "_mvar."];
    let mut maps: [HashMap<String, usize>; 5] = Default::default();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    'outer: while !rest.is_empty() {
        for (k, kind) in KINDS.iter().enumerate() {
            if let Some(after) = rest.strip_prefix(kind) {
                let number = |s: &str| s.bytes().take_while(u8::is_ascii_digit).count();
                let mut len = number(after);
                if len > 0 {
                    while let Some(child) = after[len..].strip_prefix('.')
                        && number(child) > 0
                    {
                        len += 1 + number(child);
                    }
                    let n = maps[k].len();
                    let id = *maps[k].entry(after[..len].to_owned()).or_insert(n);
                    let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{kind}#{id}"));
                    rest = &after[len..];
                    continue 'outer;
                }
            }
        }
        let c = rest.chars().next().expect("nonempty");
        out.push(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

/// The elements of a `PersistentArray`, in order.
fn parray_elems(o: &Obj) -> Vec<Obj> {
    fn walk(n: &Obj, out: &mut Vec<Obj>) {
        if let Node::Ctor { tag, fields, .. } = node(n)
            && let [arr] = fields
            && let Node::Array(items) = node(arr)
        {
            for x in items {
                if tag == 0 {
                    walk(x, out);
                } else {
                    out.push(x.clone());
                }
            }
        }
    }
    let mut out = Vec::new();
    if let Node::Ctor { fields, .. } = node(o)
        && fields.len() >= 2
    {
        walk(&fields[0], &mut out);
        if let Node::Array(tail) = node(&fields[1]) {
            out.extend(tail.iter().cloned());
        }
    }
    out
}

/// The entries of a `Std.TreeMap` (`DTreeMap.Internal.Impl`), in order.
fn tree_entries(o: &Obj, out: &mut Vec<(Obj, Obj)>) {
    if let Node::Ctor { fields, .. } = node(o)
        && let [_size, k, v, l, r] = fields
    {
        tree_entries(l, out);
        out.push((k.clone(), v.clone()));
        tree_entries(r, out);
    }
}

/// The elements of a `List`.
fn list_elems(o: &Obj) -> Vec<Obj> {
    let mut out = Vec::new();
    let mut cur = o.clone();
    while let Node::Ctor {
        tag: 1,
        fields: [h, t],
        ..
    } = node(&cur)
    {
        out.push(h.clone());
        cur = t.clone();
    }
    out
}

/// `file:line:col` of `stx`'s start.
fn pos_text(m: &TermM<'_>, stx: &Syntax) -> String {
    match slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false).get() {
        Some(p) => line_column(m, p),
        None => "?".into(),
    }
}

/// `line:column` of the place `p` in the file.
fn line_column(m: &TermM<'_>, p: &PosRaw) -> String {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().inner().ctx().to_cold();
    position_text(&crate::data::data::position::to_position(
        cold.file_map().clone(),
        p,
    ))
}

fn position_text(pos: &lean_types::lean::data::position::Position) -> String {
    use lean_types::lean::data::position::PositionApi as _;
    format!(
        "{}:{}",
        pos.line().to_small().unwrap_or(0),
        pos.column().to_small().unwrap_or(0)
    )
}

/// A name's text.
fn name_text(n: &Obj) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(n).clone(),
        true,
    )
    .as_str()
    .to_owned()
}

/// `stx`'s range, `line:column` to `line:column`.
fn range_text(m: &TermM<'_>, stx: &Syntax) -> String {
    let end = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false);
    format!(
        "{}-{}",
        pos_text(m, stx),
        end.get().map_or("?".into(), |p| line_column(m, p))
    )
}

/// `e`'s text, its metavariables instantiated in `mctx`, the generated ids as they are.
fn expr_text(e: &Expr, mctx: &MetavarContext) -> String {
    use lean_types::ProdApi as _;
    let e = crate::meta::imports::instantiate_mvars_core(mctx.clone(), e.clone())
        .fst()
        .clone();
    crate::core::rt::imports::message_data_to_string(
        crate::data::vocab::message_format::of_expr_port(e),
    )
    .as_str()
    .to_owned()
}

/// A message's text in `m`'s contexts, `none` when there is none.
fn extra_text(m: &mut TermM<'_>, msg: &LOption<MessageData>) -> TermResult<String> {
    use crate::core::rt::trace::TraceM as _;
    let Some(msg) = msg.get() else {
        return Ok("none".into());
    };
    let msg = m.inner_mut().add_message_context(msg.clone())?;
    let text = crate::core::rt::imports::message_data_to_string(msg);
    Ok(format!("{:?}", text.as_str()))
}

/// What a synthetic metavariable's kind holds, the contexts it saved aside.
fn synthetic_kind_text(
    m: &mut TermM<'_>,
    kind: &SyntheticMVarKind,
    mctx: &MetavarContext,
) -> TermResult<String> {
    Ok(match kind.view() {
        SyntheticMVarKindView::TypeClass { extra_error_msg_q } => {
            format!(
                "instance (extra message {})",
                extra_text(m, extra_error_msg_q)?
            )
        }
        SyntheticMVarKindView::Coe {
            header_q,
            expected_type,
            e,
            f_q,
            mk_error_msg_q,
        } => format!(
            "coercion (header {:?}) of {} to {} in {:?}, own message {}",
            header_q.get().map(|h| h.as_str()),
            expr_text(e, mctx),
            expr_text(expected_type, mctx),
            f_q.get().map(|f| expr_text(f, mctx)),
            mk_error_msg_q.get().is_some()
        ),
        SyntheticMVarKindView::Tactic {
            tactic_code,
            delay_on_m_vars,
            ..
        } => format!(
            "tactic block {} (delayed on metavariables: {delay_on_m_vars})",
            range_text(m, tactic_code)
        ),
        SyntheticMVarKindView::Postponed { .. } => "postponed term".into(),
    })
}

/// What a metavariable's error context says.
fn error_kind_text(
    m: &mut TermM<'_>,
    kind: &MVarErrorKind,
    mctx: &MetavarContext,
) -> TermResult<String> {
    Ok(match kind.view() {
        MVarErrorKindView::ImplicitArg { ctx, .. } => {
            format!("implicit argument of {}", expr_text(ctx, mctx))
        }
        MVarErrorKindView::Hole => "hole".into(),
        MVarErrorKindView::Custom { msg_data } => extra_text(m, &LOption::some(msg_data.clone()))?,
        _ => unreachable!("MVarErrorKind has three constructors"),
    })
}

/// What a native or a ported elaboration left, as the comparison reads it.
struct Snapshot {
    /// The term, its metavariables instantiated, or the exception's text.
    outcome: Result<Expr, String>,
    /// FR28's registrations of metavariables still unassigned: the synthetic ones (their syntax,
    /// type and kind), sorted; the pending ones among them, in order; the error contexts, in order,
    /// each with its metavariable's argument name; the argument names, sorted.
    synthetic: Vec<String>,
    pending: Vec<String>,
    error_infos: Vec<String>,
    arg_names: Vec<String>,
    /// The universe metavariables' error contexts, in order.
    level_error_infos: Vec<String>,
    /// The postponed universe constraints, `lhs =?= rhs` each, in order.
    postponed: Vec<String>,
    level_names: Obj,
    let_recs: usize,
    macro_scope: Obj,
    aux_ngen: Obj,
    messages: Vec<String>,
    infos: Vec<String>,
    /// The new trees' `TermInfo.expectedType?`s, which `InfoTree.format` leaves out.
    expected_types: Vec<String>,
    /// The module's `extraModUses` so far.
    extra_mod_uses: Vec<String>,
}

/// The parts of saved state `s` a native decline must leave alone: the metavariable context's
/// assignments, the term state, the macro scope, the messages and the info trees (not the caches,
/// the environment's lazily computed extension states, or the generator's counter, DEC-9).
fn observable(s: &TermSavedState) -> Vec<(&'static str, Obj)> {
    let meta = s.meta();
    let core = meta.core().to_state();
    let mctx = meta.meta().mctx();
    vec![
        ("mvar assignments", mctx.e_assignment().as_obj().clone()),
        (
            "level mvar assignments",
            mctx.l_assignment().as_obj().clone(),
        ),
        ("delayed assignments", mctx.d_assignment().as_obj().clone()),
        ("term state", s.elab().as_obj().clone()),
        ("next macro scope", core.next_macro_scope().as_obj().clone()),
        ("messages", core.messages().as_obj().clone()),
        ("info trees", core.info_state().trees().as_obj().clone()),
    ]
}

/// The counts of messages and info trees before the elaboration.
struct Base {
    messages: usize,
    infos: usize,
}

fn base(s: &TermSavedState) -> Base {
    let core = s.meta().core().to_state();
    Base {
        messages: parray_elems(core.messages().unreported().as_obj()).len(),
        infos: parray_elems(core.info_state().trees().as_obj()).len(),
    }
}

impl Snapshot {
    /// The snapshot of `m`'s state after an elaboration that gave `outcome`. Instantiating the
    /// term changes the metavariable context, so the state is saved first and put back after.
    fn take(m: &mut TermM<'_>, outcome: Result<Expr, Obj>, base: &Base) -> TermResult<Snapshot> {
        let s = crate::elab::term::term_elab_m::save_state(m)?;
        let meta = s.meta();
        let core = meta.core().to_state();
        let ms = meta.meta();
        let el = s.elab();
        let mctx = ms.mctx().clone();
        let unassigned = |id: &Obj| {
            let id = MVarId::cast_ref(id);
            mctx.e_assignment().find(id).is_none() && mctx.d_assignment().find(id).is_none()
        };
        let same_mvar = |a: &Obj, b: &Obj| MVarId::cast_ref(a) == MVarId::cast_ref(b);
        let mut arg_names_map: Vec<(Obj, Obj)> = Vec::new();
        tree_entries(el.mvar_arg_names(), &mut arg_names_map);
        let arg_name = |id: &Obj| -> Option<String> {
            let name = arg_names_map.iter().find(|(k, _)| same_mvar(k, id))?;
            Some(name_text(&name.1))
        };
        let mut synth: Vec<(Obj, Obj)> = Vec::new();
        tree_entries(el.synthetic_m_vars(), &mut synth);
        let synth: Vec<(Obj, String)> = synth
            .into_iter()
            .filter(|(id, _)| unassigned(id))
            .map(|(id, d)| {
                let d = SyntheticMVarDecl::cast_ref(&d);
                let ty = mctx
                    .decls()
                    .find(MVarId::cast_ref(&id))
                    .map_or("?".into(), |d| expr_text(d.r#type(), &mctx));
                let kind = synthetic_kind_text(m, d.kind(), &mctx)?;
                let text = format!("{} {kind} : {ty}", range_text(m, d.stx()));
                Ok((id, normalize_ids(&text)))
            })
            .collect::<TermResult<_>>()?;
        let pending = list_elems(el.pending_m_vars().as_obj())
            .iter()
            .filter(|id| unassigned(id))
            .map(|id| {
                let d = synth.iter().find(|(k, _)| same_mvar(k, id));
                d.map_or("not registered".into(), |(_, text)| text.clone())
            })
            .collect();
        let mut synthetic: Vec<String> = synth.into_iter().map(|(_, text)| text).collect();
        synthetic.sort();
        let error_infos: Vec<String> = list_elems(el.mvar_error_infos().as_obj())
            .iter()
            .map(MVarErrorInfo::cast_ref)
            .filter(|info| unassigned(info.mvar_id().as_obj()))
            .map(|info| {
                let kind = error_kind_text(m, info.kind(), &mctx)?;
                let name = arg_name(info.mvar_id().as_obj());
                let at = range_text(m, info.r#ref());
                Ok(normalize_ids(&format!("{at} {kind} (argument {name:?})")))
            })
            .collect::<TermResult<_>>()?;
        let mut arg_names: Vec<String> = arg_names_map
            .iter()
            .filter(|(id, _)| unassigned(id))
            .map(|(_, name)| name_text(name))
            .collect();
        arg_names.sort();
        let level_error_infos = list_elems(el.level_m_var_error_infos().as_obj())
            .iter()
            .map(LevelMVarErrorInfo::cast_ref)
            .map(|info| {
                let extra = extra_text(m, info.msg_data_q())?;
                let at = range_text(m, info.r#ref());
                let e = expr_text(info.expr(), &mctx);
                Ok(normalize_ids(&format!("{at} {e} {extra}")))
            })
            .collect::<TermResult<_>>()?;
        let messages: Vec<String> = parray_elems(core.messages().unreported().as_obj())
            .iter()
            .skip(base.messages)
            .map(|msg| {
                use lean_types::lean::message::BaseMessageApi as _;
                let msg = lean_types::lean::message::BaseMessage::<
                    lean_types::lean::message::MessageData,
                >::cast_ref(msg);
                let text = crate::core::rt::imports::message_data_to_string(msg.data().clone());
                normalize_ids(&format!(
                    "{:?} {}-{:?} {}",
                    msg.severity(),
                    position_text(msg.pos()),
                    msg.end_pos().get().map(position_text),
                    text.as_str()
                ))
            })
            .collect();
        let ctx = {
            use lean_types::lean::elab::info_tree::types::{ContextInfo, ContextInfoApi as _};
            ContextInfo::mk(
                crate::elab::info_tree::main::command_context_info_save_meta(m.inner()),
                LOption::none(),
                lean_obj::LArray::new(),
            )
        };
        let mut expected_types = Vec::new();
        for t in parray_elems(core.info_state().trees().as_obj())
            .iter()
            .skip(base.infos)
        {
            term_expected_types(
                lean_types::lean::elab::info_tree::types::InfoTree::cast_ref(t),
                &mctx,
                &mut expected_types,
            );
        }
        let infos: Vec<String> = parray_elems(core.info_state().trees().as_obj())
            .iter()
            .skip(base.infos)
            .map(|t| {
                let tree = lean_types::lean::elab::info_tree::types::InfoTree::cast_ref(t);
                match crate::elab::info_tree::main::info_tree_format(
                    instantiate_completions(tree, &mctx),
                    LOption::some(ctx.clone()),
                ) {
                    // As wide as it needs: the numbers of two runs' ids may have other widths.
                    Ok(f) => normalize_ids(
                        slean_init::core_data::init::data::format::basic::pretty(
                            f,
                            &lean_obj::Nat::from_u64(1 << 30),
                            lean_obj::Nat::from_u64(0),
                            lean_obj::Nat::from_u64(0),
                        )
                        .as_str(),
                    ),
                    Err(_) => "<info tree not formatted>".into(),
                }
            })
            .collect();
        let snap = Snapshot {
            outcome: Ok(Expr::from_obj(Obj::boxed(0))),
            synthetic,
            pending,
            error_infos,
            arg_names,
            level_error_infos,
            postponed: parray_elems(ms.postponed().as_obj())
                .iter()
                .map(|p| {
                    let p = lean_types::lean::meta::basic::PostponedEntry::cast_ref(p);
                    let level = |l: &lean_types::lean::level::Level| {
                        crate::core::rt::imports::message_data_to_string(
                            crate::data::vocab::message_format::of_level(l.clone()),
                        )
                    };
                    format!(
                        "{} =?= {}",
                        level(p.lhs()).as_str(),
                        level(p.rhs()).as_str()
                    )
                })
                .collect(),
            level_names: el.level_names().as_obj().clone(),
            let_recs: list_elems(el.let_recs_to_lift().as_obj()).len(),
            macro_scope: core.next_macro_scope().as_obj().clone(),
            aux_ngen: core.aux_decl_n_gen().as_obj().clone(),
            messages,
            infos,
            expected_types,
            extra_mod_uses: crate::env::extra_mod_uses::local_uses(core.env()),
        };
        let outcome = match outcome {
            Ok(e) => Ok(crate::meta_match::util::instantiate_mvars(m.inner_mut(), e)),
            Err(ex) => Err(exception_text(&ex)),
        };
        crate::elab::term::term_elab_m::saved_state_restore(m, s, true)?;
        Ok(Snapshot { outcome, ..snap })
    }
}

/// An exception's message, as text, its generated ids normalized.
fn exception_text(ex: &Obj) -> String {
    let ex = lean_types::lean::exception::Exception::from_obj(ex.clone());
    let msg = crate::core::rt::imports::exception_to_message_data(ex);
    normalize_ids(crate::core::rt::imports::message_data_to_string(msg).as_str())
}

/// `file:line:col` of `stx`'s position, and its source text (the first 160 characters).
fn locate(m: &TermM<'_>, stx: &Syntax) -> (String, String) {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().inner().ctx().to_cold();
    let at = format!("{}:{}", cold.file_name().as_str(), pos_text(m, stx));
    let text = crate::data::vocab::syntax::reprint(stx.clone())
        .get()
        .map(|s| s.as_str().split_whitespace().collect::<Vec<_>>().join(" "))
        .unwrap_or_default();
    (at, text.chars().take(160).collect())
}

/// `t` with its completions' expected types instantiated in `mctx`. `InfoTree.format` prints them
/// raw: the native elaborator records an assigned metavariable as its value, Lean as itself, which
/// a reader instantiates by the same context.
fn instantiate_completions(
    t: &lean_types::lean::elab::info_tree::types::InfoTree,
    mctx: &MetavarContext,
) -> lean_types::lean::elab::info_tree::types::InfoTree {
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi as _, CompletionInfoView, Info, InfoApi as _, InfoTree,
        InfoTreeApi as _, InfoTreeView, InfoView,
    };
    match t.view() {
        InfoTreeView::Context { i, t } => {
            InfoTree::context(i.clone(), instantiate_completions(t, mctx))
        }
        InfoTreeView::Node { i, children } => {
            let info = match i.view() {
                InfoView::OfCompletionInfo { i: completion } => match completion.view() {
                    CompletionInfoView::Id {
                        stx,
                        id,
                        dangling_dot,
                        lctx,
                        expected_type_q,
                    } => Info::of_completion_info(CompletionInfo::id(
                        stx.clone(),
                        id.clone(),
                        dangling_dot,
                        lctx.clone(),
                        instantiated(expected_type_q, mctx),
                    )),
                    _ => i.clone(),
                },
                _ => i.clone(),
            };
            let mut pa = crate::data::data::persistent_array::empty();
            for c in crate::data::data::persistent_array::to_array(children).iter() {
                let c = instantiate_completions(c, mctx);
                pa = crate::data::data::persistent_array::push(pa, c.into_obj());
            }
            InfoTree::node(info, lean_obj::retype(pa))
        }
        InfoTreeView::Hole { .. } => t.clone(),
    }
}

/// `instantiateMVars` in `mctx` of an optional expected type.
fn instantiated(e: &LOption<Expr>, mctx: &MetavarContext) -> LOption<Expr> {
    use lean_types::ProdApi as _;
    LOption::from_option(e.get().map(|e| {
        crate::meta::imports::instantiate_mvars_core(mctx.clone(), e.clone())
            .fst()
            .clone()
    }))
}

/// The `expectedType?` of every `TermInfo` in `t`, in preorder (`none` when it has none),
/// instantiated in `mctx` (an assignment the other elaborator did not make shows), its remaining
/// metavariables named as in the state (the comparison renames them all together).
fn term_expected_types(
    t: &lean_types::lean::elab::info_tree::types::InfoTree,
    mctx: &MetavarContext,
    out: &mut Vec<String>,
) {
    use lean_types::lean::elab::info_tree::types::{InfoTreeView, InfoView, TermInfoApi as _};
    match t.view() {
        InfoTreeView::Context { t, .. } => term_expected_types(t, mctx, out),
        InfoTreeView::Node { i, children } => {
            if let InfoView::OfTermInfo { i } = i.view() {
                out.push(match i.expected_type_q().get() {
                    Some(e) => expr_text(e, mctx),
                    None => "none".into(),
                });
            }
            for c in crate::data::data::persistent_array::to_array(children).iter() {
                term_expected_types(c, mctx, out);
            }
        }
        InfoTreeView::Hole { .. } => {}
    }
}

fn report(m: &TermM<'_>, stx: &Syntax, kind: &Name, part: &str, detail: &str) {
    let (at, text) = locate(m, stx);
    let kind =
        slean_init::core_data::init::data::to_string::name::name_to_string(kind.clone(), true);
    slean_base::eprintln!(
        "elab-shadow: MISMATCH {part} at {at} [{}] {text}: {detail}",
        kind.as_str()
    );
}

/// `elabTerm`'s dispatch for a term with no custom elaborator, in the shadow build: the native
/// elaborator, then the ported one from the same state, compared; the ported one's outcome wins.
pub(crate) fn shadow_elab_term(
    m: &mut TermM<'_>,
    stx: &Syntax,
    kind: &Name,
    expected_type_q: &LOption<Expr>,
    catch_ex_postpone: bool,
) -> TermResult<Expr> {
    let reference = |m: &mut TermM<'_>| {
        crate::elab::term::term_elab_m::elab_using_elab_fns_with_kind(
            m,
            stx.clone(),
            kind,
            expected_type_q.clone(),
            catch_ex_postpone,
        )
    };
    // Both runs record every info leaf. A batch run elides the completions no linter reads, by a
    // flag of the command the main thread is at: a proof elaborated on its own thread saw it
    // change between its two runs.
    let _full_info = crate::elab::info_tree::batch::enter_full_info();
    let s0 = crate::elab::term::term_elab_m::save_state(m)?;
    let trace0 = m.inner().inner().with_state(|st| st.trace_state().clone());
    let b = base(&s0);
    let scope0 = s0.meta().core().to_state().next_macro_scope().clone();
    // The ported elaborator's heartbeats count from where the native run's started.
    let heartbeats0 = slean_leanobj::abi::heartbeats();
    let native = crate::elab::arena_elab::try_elab_term(m, stx, kind, expected_type_q);
    if let Ok(None) = native {
        // A decline leaves the state as it found it (the generator's counter aside, DEC-9).
        let s1 = crate::elab::term::term_elab_m::save_state(m)?;
        for ((part, x), (_, y)) in observable(&s0).iter().zip(observable(&s1).iter()) {
            let mut cmp = Cmp::new();
            if cmp.eq(x, y).is_none() {
                let detail = where_differs(&cmp, x, y, 16);
                report(
                    m,
                    stx,
                    kind,
                    &format!("{part} after a native decline"),
                    &format!("the decline changed it: {detail}"),
                );
            }
        }
        slean_leanobj::abi::set_heartbeats(heartbeats0);
        return reference(m);
    }
    let native_out = match native {
        Ok(Some(e)) => Ok(e),
        Err(ex) => Err(ex.into_obj()),
        Ok(None) => unreachable!("handled above"),
    };
    let native_snap = Snapshot::take(m, native_out, &b)?;
    // `SavedState.restore` keeps Meta's caches (backtracking keeps what it learned), and the native
    // run's answers there hold only with its own assignments: a type class answer the ported
    // elaborator finds cached skips the `check result` its own resolution runs, which assigns the
    // outer universe metavariables the answer implies (`synthInstance?`'s
    // `allowLevelAssignments`). Std/Internal/ForIn/Lemmas.lean's `[IteratorLoop α Id Id]` kept
    // `Id.{?u}`, generalized to `u_1`: "failed to synthesize ForIn Id (Iter γ) γ" and a kernel
    // type mismatch. The ported elaborator starts from the caches the native one started from.
    let cache0 = {
        use lean_types::lean::meta::basic::StateApi as _;
        s0.meta().meta().cache().clone()
    };
    crate::elab::term::term_elab_m::saved_state_restore(m, s0, true)?;
    {
        use lean_types::lean::meta::basic::StateApi as _;
        m.inner_mut().state().update(|st| st.with_cache(cache0));
    }
    // `SavedState.restore` never takes the macro scope back (backtracking must not reuse one):
    // the ported elaborator starts from the scope the native one started from.
    m.inner_mut().inner_mut().state().update(|st| {
        st.with_trace_state(trace0)
            .with_next_macro_scope(scope0.clone())
    });
    slean_leanobj::abi::set_heartbeats(heartbeats0);
    let r = reference(m);
    let ref_out = match &r {
        Ok(e) => Ok(e.clone()),
        Err(ex) => Err(ex.as_obj().clone()),
    };
    let ref_snap = Snapshot::take(m, ref_out, &b)?;
    slean_base::logln!(
        "elab-shadow",
        "compared {} (macro scope {:?}: native {:?}, ported {:?})",
        slean_init::core_data::init::data::to_string::name::name_to_string(kind.clone(), true)
            .as_str(),
        scope0.to_small(),
        lean_obj::Nat::cast_ref(&native_snap.macro_scope).to_small(),
        lean_obj::Nat::cast_ref(&ref_snap.macro_scope).to_small()
    );
    compare(m, stx, kind, &native_snap, &ref_snap);
    r
}

fn compare(m: &TermM<'_>, stx: &Syntax, kind: &Name, a: &Snapshot, b: &Snapshot) {
    let mut cmp = Cmp::new();
    match (&a.outcome, &b.outcome) {
        (Ok(x), Ok(y)) => {
            if cmp.eq(x.as_obj(), y.as_obj()).is_none() {
                let detail = where_differs(&cmp, x.as_obj(), y.as_obj(), 40);
                let shown = |e: &Expr| {
                    normalize_ids(
                        crate::core::rt::imports::message_data_to_string(
                            crate::data::vocab::message_format::of_expr_port(e.clone()),
                        )
                        .as_str(),
                    )
                };
                report(
                    m,
                    stx,
                    kind,
                    "term",
                    &format!("{} vs {} ({detail})", shown(x), shown(y)),
                );
            }
        }
        (Err(x), Err(y)) => {
            if x != y {
                report(m, stx, kind, "exception", &format!("{x:?} vs {y:?}"));
            }
        }
        (Ok(_), Err(y)) => report(
            m,
            stx,
            kind,
            "outcome",
            &format!("the native elaborator answered, the ported one threw {y:?}"),
        ),
        (Err(x), Ok(_)) => report(
            m,
            stx,
            kind,
            "outcome",
            &format!("the native elaborator threw {x:?}, the ported one answered"),
        ),
    }
    let check = |part: &str, x: String, y: String| {
        if x != y {
            report(m, stx, kind, part, &format!("{x} vs {y}"));
        }
    };
    check(
        "unassigned synthetic mvars",
        format!("{:?}", a.synthetic),
        format!("{:?}", b.synthetic),
    );
    check(
        "unassigned pending mvars",
        format!("{:?}", a.pending),
        format!("{:?}", b.pending),
    );
    check(
        "unassigned mvar error infos",
        format!("{:?}", a.error_infos),
        format!("{:?}", b.error_infos),
    );
    check(
        "unassigned mvar argument names",
        format!("{:?}", a.arg_names),
        format!("{:?}", b.arg_names),
    );
    check(
        "level mvar error infos",
        format!("{:?}", a.level_error_infos),
        format!("{:?}", b.level_error_infos),
    );
    check(
        "postponed universe constraints",
        normalize_ids(&a.postponed.join("\n")),
        normalize_ids(&b.postponed.join("\n")),
    );
    check(
        "let recs to lift",
        a.let_recs.to_string(),
        b.let_recs.to_string(),
    );
    check(
        "messages",
        format!("{:?}", a.messages),
        format!("{:?}", b.messages),
    );
    check("info trees", a.infos.join("\n"), b.infos.join("\n"));
    check(
        "info expected types",
        normalize_ids(&a.expected_types.join("\n")),
        normalize_ids(&b.expected_types.join("\n")),
    );
    check(
        "extraModUses",
        format!("{:?}", a.extra_mod_uses),
        format!("{:?}", b.extra_mod_uses),
    );
    for (part, x, y) in [
        ("level names", &a.level_names, &b.level_names),
        ("next macro scope", &a.macro_scope, &b.macro_scope),
        ("aux decl name generator", &a.aux_ngen, &b.aux_ngen),
    ] {
        let mut c = Cmp::new();
        if c.eq(x, y).is_none() {
            let detail = where_differs(&c, x, y, 8);
            report(m, stx, kind, part, &detail);
        }
    }
}
