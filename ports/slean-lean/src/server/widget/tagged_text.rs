//! Port of `Lean.Widget.TaggedText` (`src/Lean/Widget/TaggedText.lean`): strings with tagged
//! substrings, the output of pretty-printing with tags. The derived instances
//! (`Inhabited`, `BEq`, `Repr`, `FromJson`, `ToJson`) are lean-derive's; `prettyTagged` and the
//! monad-generic traversals are here.
//!
//! Tags are erased (`α` values are `Obj`); the functions `map` and `rewrite` take are Lean
//! closures.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::server::rpc::basic::RpcEncodable;
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextView};
use lean_types::prelude::*;
use slean_init::core_data::init::data::format::basic::{Column, Laid, Output};

type TT = TaggedText<Obj>;

/// `Lean.Widget.TaggedText.appendText s₀ t`: `s₀` appended to the last text of `t`, in place when `t`
/// is held alone.
#[lean_obj::lean_export("Lean.Widget.TaggedText.appendText", erased = [0], red_arg(x1, x2))]
pub fn append_text(s0: LString, t: TT) -> TT {
    let text = |s: Obj| LString::from_obj(s).append(s0.as_str()).into_obj();
    let is_text = |t: &TT| matches!(t.view(), TaggedTextView::Text { .. });
    if is_text(&t) {
        return update_field(t, text);
    }
    let TaggedTextView::Append { a0: as_ } = t.view() else {
        return TT::append(LArray::from_vec(vec![t.clone(), TT::text(s0)]));
    };
    // `as.back!`: the array is non-empty by `append`'s invariant (`set!` leaves an empty one).
    let Some(last_is_text) = as_.as_slice().last().map(is_text) else {
        return t.clone();
    };
    update_field(t, |as_| {
        let mut as_ = LArray::<TT>::from_obj(as_);
        let mut parts = as_.make_mut();
        match last_is_text.then(|| parts.pop()).flatten() {
            Some(last) => parts.push(update_field(last, text)),
            None => parts.push(TT::text(s0.clone())),
        }
        as_.into_obj()
    })
}

/// `t` with its one field replaced by `f` of it, in place when `t` is held alone.
fn update_field(t: TT, f: impl FnOnce(Obj) -> Obj) -> TT {
    let mut t = t.into_obj();
    let mut c = t.make_mut().expect("a constructor");
    let field = c.take(0);
    c.set(0, f(field));
    TT::from_obj(t)
}

/// `Lean.Widget.TaggedText.appendTag acc t₀ a₀`: `tag t₀ a₀` appended to `acc`, in place when `acc` is
/// held alone.
#[lean_obj::lean_export("Lean.Widget.TaggedText.appendTag", erased = [0], red_arg(x1, x2, x3))]
pub fn append_tag(acc: TT, t0: Obj, a0: TT) -> TT {
    let tag = TT::tag(t0, a0);
    match acc.view() {
        TaggedTextView::Append { .. } => {
            update_field(acc, |as_| LArray::<TT>::from_obj(as_).push(tag).into_obj())
        }
        TaggedTextView::Text { a0: s } if s.as_str().is_empty() => tag,
        _ => TT::append(LArray::from_vec(vec![acc.clone(), tag])),
    }
}

/// `Lean.Widget.TaggedText.map f t`: `f` applied to every tag.
#[lean_obj::lean_export("Lean.Widget.TaggedText.map", erased = [0, 1], red_arg(x2, x3))]
pub fn map(f: Obj, t: TT) -> TT {
    map_aux(&Closure::from_obj(f), &t)
}

fn map_aux(f: &Closure, t: &TT) -> TT {
    match t.view() {
        TaggedTextView::Text { a0: s } => TT::text(s.clone()),
        TaggedTextView::Append { a0: as_ } => {
            TT::append(as_.iter().map(|a| map_aux(f, a)).collect())
        }
        TaggedTextView::Tag { a0: tag, a1: a } => TT::tag(f.apply1(tag.clone()), map_aux(f, a)),
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.rewrite f t`: every `tag t a` replaced by `f t a`.
#[lean_obj::lean_export("Lean.Widget.TaggedText.rewrite", erased = [0, 1], red_arg(x2, x3))]
pub fn rewrite(f: Obj, t: TT) -> TT {
    rewrite_aux(&Closure::from_obj(f), &t)
}

fn rewrite_aux(f: &Closure, t: &TT) -> TT {
    match t.view() {
        TaggedTextView::Text { a0: s } => TT::text(s.clone()),
        TaggedTextView::Append { a0: as_ } => {
            TT::append(as_.iter().map(|a| rewrite_aux(f, a)).collect())
        }
        TaggedTextView::Tag { a0: tag, a1: a } => {
            TT::from_obj(f.apply2(tag.clone(), a.clone().into_obj()))
        }
        _ => unreachable!(),
    }
}

/// `TaggedText.mapM f t` in `StateM σ`: tags in order (a tag before its subtree), threading the
/// state; `f tag s` returns `(tag', s')`.
fn map_state_m(f: &Closure, t: &TT, s: Obj) -> (TT, Obj) {
    match t.view() {
        TaggedTextView::Text { a0: str_ } => (TT::text(str_.clone()), s),
        TaggedTextView::Append { a0: as_ } => {
            let mut s = s;
            let mut out = Vec::with_capacity(as_.len());
            for a in as_.iter() {
                let (a, s2) = map_state_m(f, a, s);
                out.push(a);
                s = s2;
            }
            (TT::append(LArray::from_vec(out)), s)
        }
        TaggedTextView::Tag { a0: tag, a1: a } => {
            let r = Prod::<Obj, Obj>::from_obj(f.apply2(tag.clone(), s));
            let (tag, s) = r.view();
            let (a, s) = map_state_m(f, a, s.clone());
            (TT::tag(tag.clone(), a), s)
        }
        _ => unreachable!(),
    }
}

/// `TaggedText.mapM f t` in `ExceptT String (ReaderT ρ Id)`: tags in order, stopping at the
/// first error; `f tag r` returns an `Except String β`.
fn map_except_reader(f: &Closure, t: &TT, r: &Obj) -> Result<TT, LString> {
    match t.view() {
        TaggedTextView::Text { a0: s } => Ok(TT::text(s.clone())),
        TaggedTextView::Append { a0: as_ } => {
            let mut out = Vec::with_capacity(as_.len());
            for a in as_.iter() {
                out.push(map_except_reader(f, a, r)?);
            }
            Ok(TT::append(LArray::from_vec(out)))
        }
        TaggedTextView::Tag { a0: tag, a1: a } => {
            let e = Except::<LString, Obj>::from_obj(f.apply2(tag.clone(), r.clone()));
            let tag = match e.view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0 } => return Err(a0.clone()),
                _ => unreachable!(),
            };
            Ok(TT::tag(tag, map_except_reader(f, a, r)?))
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.instRpcEncodable`: `rpcEncode a := toJson <$> a.mapM rpcEncode`,
/// `rpcDecode a := do TaggedText.mapM rpcDecode (← fromJson? a)`.
#[lean_obj::lean_export("Lean.Widget.TaggedText.instRpcEncodable", erased = [0], red_arg(x1))]
pub fn inst_rpc_encodable(inst: RpcEncodable<Obj>) -> RpcEncodable<Obj> {
    let inst = lean_obj::Shared::new(inst.into_obj());
    let inst2 = inst.clone();
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (t, st) = (a.next().unwrap(), a.next().unwrap());
        let enc = RpcEncodable::<Obj>::cast_ref(inst.get())
            .rpc_encode()
            .clone();
        let (t, st) = map_state_m(&Closure::from_obj(enc), TT::cast_ref(&t), st);
        let j = ::lean_obj::Value::into_obj(
            ::lean_types::lean::widget::tagged_text::lean_widget_inst_to_json_tagged_text_to_json::<
                crate::data::derive_rt::Rt,
                _,
                _,
            >(
                lean_types::lean::data::json::from_to_json::basic::ToJson::<Obj>::from_obj(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON
                        .get()
                        .clone()
                        .into_obj(),
                ),
                t,
            ),
        );
        Prod::<Obj, Obj>::new(j.into_obj(), st).into_obj()
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        let parsed = lean_types::init::prelude::Except::<LString, Obj>::from_obj(
            ::lean_obj::Value::into_obj(::lean_types::lean::widget::tagged_text::lean_widget_inst_from_json_tagged_text_from_json::<crate::data::derive_rt::Rt, _, _>(
                lean_types::lean::data::json::from_to_json::basic::FromJson::<Obj>::from_obj(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                        .get()
                        .clone()
                        .into_obj(),
                ),
                Json::from_obj(j),
            )),
        );
        let t = match parsed.view() {
            ExceptView::Ok { a0 } => TT::from_obj(a0.clone().into_obj()),
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        let dec = RpcEncodable::<Obj>::cast_ref(inst2.get())
            .rpc_decode()
            .clone();
        match map_except_reader(&Closure::from_obj(dec), &t, &st) {
            Ok(t) => Except::<LString, Obj>::ok(t.into_obj()).into_obj(),
            Err(e) => Except::<LString, Obj>::error(e).into_obj(),
        }
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// A text under construction with [`append_text`] and [`append_tag`]: its parts but a last text,
/// which grows in place.
struct Open {
    parts: Vec<TT>,
    text: Option<Laid>,
}

impl Open {
    /// `.text ""`.
    fn new() -> Open {
        let (parts, text) = (Vec::new(), Some(Laid::default()));
        Open { parts, text }
    }

    /// The parts, the last text among them.
    fn into_parts(mut self) -> Vec<TT> {
        let last = self.text.map(|s| TT::text(s.finish()));
        self.parts.extend(last);
        self.parts
    }

    /// `appendTag self (n, col) a`.
    fn append_tag(self, n: Nat, col: Nat, a: Open) -> Open {
        let mut parts = match self.text {
            Some(ref s) if s.is_empty() && self.parts.is_empty() => Vec::new(),
            _ => self.into_parts(),
        };
        let tag = Prod::new(n, col).into_obj();
        parts.push(TT::tag(tag, a.finish()));
        Open { parts, text: None }
    }

    /// The tagged text: its one part, or the `append` of them.
    fn finish(self) -> TT {
        let mut parts = self.into_parts();
        match parts.len() {
            1 => parts.remove(0),
            _ => TT::append(LArray::from_vec(parts)),
        }
    }
}

/// `TaggedState`, and its `MonadPrettyFormat` instance: `out`, the open tags (each its number, the
/// column it starts at and the text before it) and the column.
struct Tagged {
    out: Open,
    tag_stack: Vec<(Nat, Nat, Open)>,
    column: Column,
}

impl Output for Tagged {
    fn push_output(&mut self, s: &str) {
        self.out.text.get_or_insert_default().push_str(s);
        self.column.advance(s.chars().count());
    }

    fn push_no_text(&mut self, s: &LString) {
        self.out.text.get_or_insert_default().push_no_text(s);
        self.column.advance(s.utf8_len());
    }

    fn push_newline(&mut self, indent: &Nat) {
        self.out.text.get_or_insert_default().push_newline(indent);
        self.column = Column::at(indent.clone());
    }

    fn column(&self) -> Nat {
        self.column.get()
    }

    fn start_tag(&mut self, tag: &Nat) {
        let before = std::mem::replace(&mut self.out, Open::new());
        self.tag_stack
            .push((tag.clone(), self.column.get(), before));
    }

    fn end_tags(&mut self, count: usize) {
        for _ in 0..count {
            let Some((n, col, top)) = self.tag_stack.pop() else {
                return;
            };
            let inner = std::mem::replace(&mut self.out, Open::new());
            self.out = top.append_tag(n, col, inner);
        }
    }
}

/// `Lean.Widget.TaggedText.prettyTagged`: `f` pretty-printed at width `w` from `indent`, each tag of
/// the output `(tag, indent)` with the indentation where it starts:
/// `(f.prettyM w indent : StateM TaggedState Unit).run {} |>.snd.out`. (Run on Lean's closures, each
/// piece of a message copied all the text before it, and kept the copy: a file whose trace prints
/// the simp set took the language server 69 GB.)
#[lean_obj::lean_export("Lean.Widget.TaggedText.prettyTagged", boxed, reads = place)]
pub fn pretty_tagged(f: Format, indent: Nat, w: &Nat) -> TaggedText<Prod<Nat, Nat>> {
    let mut st = Tagged {
        out: Open::new(),
        tag_stack: Vec::new(),
        column: Column::at(Nat::small(0)),
    };
    slean_init::core_data::init::data::format::basic::render(f, w, &indent, &mut st);
    lean_obj::retype(st.out.finish())
}

/// `Lean.Widget.TaggedText.stripTags tt`: the text without its tags.
#[lean_obj::lean_export("Lean.Widget.TaggedText.stripTags", erased = [0], red_arg(x1))]
pub fn strip_tags(tt: TT) -> LString {
    strip_tags_go(LString::new(""), LArray::from_vec(vec![tt]))
}

/// `Lean.Widget.TaggedText.stripTags.go acc ts`: the texts of the stack `ts` (top last) appended
/// to `acc`.
pub fn strip_tags_go(acc: LString, ts: LArray<TT>) -> LString {
    let mut acc = acc;
    let mut ts: Vec<TT> = ts.iter().cloned().collect();
    while let Some(top) = ts.pop() {
        match top.view() {
            TaggedTextView::Text { a0: s } => acc = acc.append_string(s),
            TaggedTextView::Append { a0: as_ } => {
                let kids: Vec<TT> = as_.iter().cloned().collect();
                ts.extend(kids.into_iter().rev());
            }
            TaggedTextView::Tag { a1: a, .. } => ts.push(a.clone()),
            _ => unreachable!(),
        }
    }
    acc
}

// The module's instances (spec 002 FR16: closed terms built once per process).

// The monad-generic traversals (plain Rust over the caller's `Monad` dictionary). A
// continuation's Lean values (the instance, `f`, the items) are its captures (spec 003 FR13).

use crate::data::monad::Dict;

/// Which traversal [`array_map_m`] runs on each item.
#[derive(Clone, Copy)]
enum Traversal {
    Map,
    Rewrite,
}

fn traverse(d: &Dict, mode: Traversal, f: &Obj, t: TT) -> Obj {
    match mode {
        Traversal::Map => map_m_go(d, f, t),
        Traversal::Rewrite => rewrite_m_go(d, f, t),
    }
}

/// `Array.mapM g items` from `i` on, the results pushed onto `acc`: effects left to right.
fn array_map_m(
    d: &Dict,
    mode: Traversal,
    f: &Obj,
    items: &LArray<TT>,
    i: usize,
    acc: LArray<TT>,
) -> Obj {
    let Some(item) = items.get(i) else {
        return d.pure(acc.into_obj());
    };
    let x = traverse(d, mode, f, item.clone());
    let caps = vec![
        d.inst(),
        f.clone(),
        items.clone().into_obj(),
        acc.into_obj(),
    ];
    d.bind_with(x, caps, move |c, y| {
        let d = Dict::of(&c[0]);
        let acc = LArray::<TT>::from_obj(c[3].take()).push(TT::from_obj(y));
        array_map_m(&d, mode, &c[1], LArray::<TT>::cast_ref(&c[2]), i + 1, acc)
    })
}

/// `TaggedText.append` of the mapped children.
fn append_of(d: &Dict, x: Obj) -> Obj {
    d.bind_with(x, vec![d.inst()], |c, arr| {
        Dict::of(&c[0]).pure(TT::append(LArray::from_obj(arr)).into_obj())
    })
}

fn map_m_go(d: &Dict, f: &Obj, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { a0 } => d.pure(TT::text(a0.clone()).into_obj()),
        TaggedTextView::Append { a0 } => {
            append_of(d, array_map_m(d, Traversal::Map, f, a0, 0, LArray::new()))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let x = Closure::cast_ref(f).apply1(a0.clone());
            d.bind_with(
                x,
                vec![d.inst(), f.clone(), a1.clone().into_obj()],
                |c, t2| {
                    let rest = TT::from_obj(c[2].take());
                    let d = Dict::of(&c[0]);
                    let inner = map_m_go(&d, &c[1], rest);
                    d.bind_with(inner, vec![d.inst(), t2], |c, a2| {
                        Dict::of(&c[0]).pure(TT::tag(c[1].take(), TT::from_obj(a2)).into_obj())
                    })
                },
            )
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.mapM f t`: `f` on every tag, in order.
#[lean_obj::lean_export("Lean.Widget.TaggedText.mapM", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn map_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    map_m_go(&Dict::new(&inst), &f, t)
}

/// `as.forM forM` from `i` on.
fn for_m_items(d: &Dict, f: &Obj, items: &LArray<TT>, i: usize) -> Obj {
    let Some(item) = items.get(i) else {
        return d.pure(Obj::boxed(0));
    };
    let x = for_m_go(d, f, item.clone());
    d.bind_with(
        x,
        vec![d.inst(), f.clone(), items.clone().into_obj()],
        move |c, _| {
            for_m_items(
                &Dict::of(&c[0]),
                &c[1],
                LArray::<TT>::cast_ref(&c[2]),
                i + 1,
            )
        },
    )
}

fn for_m_go(d: &Dict, f: &Obj, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { .. } => d.pure(Obj::boxed(0)),
        TaggedTextView::Append { a0 } => for_m_items(d, f, a0, 0),
        TaggedTextView::Tag { a0, a1 } => {
            let x = Closure::cast_ref(f).apply2(a0.clone(), a1.clone().into_obj());
            d.bind_with(
                x,
                vec![d.inst(), f.clone(), a1.clone().into_obj()],
                |c, _| {
                    let rest = TT::from_obj(c[2].take());
                    for_m_go(&Dict::of(&c[0]), &c[1], rest)
                },
            )
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.forM f t`: `f t a` at every tag, then its subtree, in order.
#[lean_obj::lean_export("Lean.Widget.TaggedText.forM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn for_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    for_m_go(&Dict::new(&inst), &f, t)
}

fn rewrite_m_go(d: &Dict, f: &Obj, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { a0 } => d.pure(TT::text(a0.clone()).into_obj()),
        TaggedTextView::Append { a0 } => append_of(
            d,
            array_map_m(d, Traversal::Rewrite, f, a0, 0, LArray::new()),
        ),
        TaggedTextView::Tag { a0, a1 } => {
            Closure::cast_ref(f).apply2(a0.clone(), a1.clone().into_obj())
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.rewriteM f t`: like `mapM`, `f t a` replacing each tagged subtree.
#[lean_obj::lean_export("Lean.Widget.TaggedText.rewriteM", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn rewrite_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    rewrite_m_go(&Dict::new(&inst), &f, t)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Widget.TaggedText.0.Lean.Widget.TaggedText.instMonadPrettyFormatStateMTaggedState._lam_2._closed_1._boxed_const_1", module = "Lean.Widget.TaggedText")] pub c_l_private_lean_widget_taggedtext_0_lean_widget_taggedtext_instmonadprettyformatstatemtaggedstate_lam_2_closed_1_boxed_const_1 "_private.Lean.Widget.TaggedText.0.Lean.Widget.TaggedText.instMonadPrettyFormatStateMTaggedState._lam_2._closed_1._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "tagged_text/derived.rs"]
pub mod derived;
