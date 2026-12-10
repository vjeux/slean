//! Port of `Lean.Widget.TaggedText` (`src/Lean/Widget/TaggedText.lean`): strings with tagged
//! substrings, the output of pretty-printing with tags. The derived `BEq`, `Repr`,
//! `FromJson` and `ToJson` functions and the private `MonadPrettyFormat (StateM TaggedState)`
//! instance stay compiled; the instances and the monad-generic traversals are here.
//!
//! Tags are erased (`α` values are `Obj`); the functions `map` and `rewrite` take are Lean
//! closures.

use lean_calls::init::control::{id as id_calls, state as state_calls};
use lean_calls::init::data::format::basic as format_calls;
use lean_calls::lean::data::json::from_to_json::basic as fj;
use lean_calls::lean::widget::tagged_text as tt_calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::server::rpc::basic::RpcEncodable;
use lean_types::lean::widget::tagged_text::{TaggedState, TaggedText, TaggedTextView};
use lean_types::prelude::*;
use lean_types::{List, Prod};

type TT = TaggedText<Obj>;

fn text_empty() -> TT {
    TT::text(LString::new(""))
}

/// `Lean.Widget.TaggedText.appendText s₀ t`: `s₀` appended to the last text of `t`.
pub fn append_text(s0: LString, t: TT) -> TT {
    match t.view() {
        TaggedTextView::Text { a0: s } => TT::text(s.clone().append(s0.as_str())),
        TaggedTextView::Append { a0: as_ } => {
            // `as.back!`: the array is non-empty by `append`'s invariant.
            match as_.get(as_.len().wrapping_sub(1)).map(|b| b.view()) {
                Some(TaggedTextView::Text { a0: s }) => {
                    let last = TT::text(s.clone().append(s0.as_str()));
                    let i = as_.len() - 1;
                    TT::append(as_.clone().set(i, last))
                }
                Some(_) => TT::append(as_.clone().push(TT::text(s0))),
                None => TT::append(as_.clone()),
            }
        }
        _ => TT::append(LArray::from_vec(vec![t.clone(), TT::text(s0)])),
    }
}

/// `Lean.Widget.TaggedText.appendTag acc t₀ a₀`: `tag t₀ a₀` appended to `acc`.
pub fn append_tag(acc: TT, t0: Obj, a0: TT) -> TT {
    match acc.view() {
        TaggedTextView::Append { a0: as_ } => TT::append(as_.clone().push(TT::tag(t0, a0))),
        TaggedTextView::Text { a0: s } if s.as_str().is_empty() => TT::tag(t0, a0),
        _ => TT::append(LArray::from_vec(vec![acc.clone(), TT::tag(t0, a0)])),
    }
}

/// `Lean.Widget.TaggedText.map f t`: `f` applied to every tag.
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
pub fn inst_rpc_encodable(inst: RpcEncodable<Obj>) -> RpcEncodable<Obj> {
    let inst = lean_obj::Shared::new(inst.into_obj());
    let inst2 = inst.clone();
    let encode = Closure::from_fn(2, move |a| {
        let mut a = a.into_iter();
        let (t, st) = (a.next().unwrap(), a.next().unwrap());
        let enc = RpcEncodable::<Obj>::cast_ref(inst.get())
            .rpc_encode()
            .clone();
        let (t, st) = map_state_m(&Closure::from_obj(enc), TT::cast_ref(&t), st);
        let j = tt_calls::to_json(
            lean_types::lean::data::json::from_to_json::basic::ToJson::<Obj>::from_obj(
                fj::INST_TO_JSON_JSON.get().clone().into_obj(),
            ),
            t,
        );
        Prod::<Obj, Obj>::new(j.into_obj(), st).into_obj()
    });
    let decode = Closure::from_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        let parsed = tt_calls::from_json::<Obj>(
            lean_types::lean::data::json::from_to_json::basic::FromJson::<Obj>::from_obj(
                fj::INST_FROM_JSON_JSON.get().clone().into_obj(),
            ),
            Json::from_obj(j),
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

/// `Monad (StateM TaggedState)`: `StateT.instMonad` over `Id.instMonad`, built once.
fn state_m_monad() -> lean_types::init::prelude::Monad<Obj> {
    static M: LeanLazy<Obj> = LeanLazy::new(|| {
        state_calls::inst_monad::<Obj>(id_calls::INST_MONAD.get().clone()).into_obj()
    });
    lean_types::init::prelude::Monad::from_obj(M.get().clone())
}

/// `Lean.Widget.TaggedText.prettyTagged f indent w`: `f` pretty-printed at width `w` from
/// `indent`, each tag of the output `(tag, indent)` with the indentation where it starts:
/// `(f.prettyM w indent : StateM TaggedState Unit).run {} |>.snd.out`.
pub fn pretty_tagged(f: Format, indent: Nat, w: &Nat) -> TaggedText<Prod<Nat, Nat>> {
    let act = format_calls::pretty_m::<Obj>(
        f,
        w.clone(),
        indent,
        state_m_monad(),
        tt_calls::INST_MONAD_PRETTY_FORMAT_STATE_M_TAGGED_STATE
            .get()
            .clone(),
    );
    let init = TaggedState::mk(
        TaggedText::text(LString::new("")),
        List::nil(),
        Nat::small(0),
    );
    let r = Prod::<Obj, TaggedState>::from_obj(Closure::from_obj(act).apply1(init.into_obj()));
    r.snd().out().clone()
}

/// `Lean.Widget.TaggedText.stripTags tt`: the text without its tags.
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
            TaggedTextView::Text { a0: s } => acc = acc.append(s.as_str()),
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

#[allow(dead_code)]
fn _unused() -> TT {
    text_empty()
}

/// `Lean.Widget.TaggedText.instInhabitedTaggedState.default` (`deriving Inhabited`: the text
/// `""`, no tags, column 0).
pub fn inst_inhabited_tagged_state_default() -> lean_types::lean::widget::tagged_text::TaggedState {
    use lean_types::lean::widget::tagged_text::{
        TaggedState, TaggedStateApi as _, TaggedText, TaggedTextApi as _,
    };
    use lean_types::prelude::*;
    TaggedState::mk(
        TaggedText::text(lean_obj::LString::new("")),
        lean_types::List::nil(),
        lean_obj::Nat::small(0),
    )
}

// The module's instances (spec 002 FR16: closed terms built once per process).

lean_obj::import! {
    pap fn inst_beq_tagged_text_beq_pap(ty: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instBEqTaggedText_beq___boxed" / 4;
    pap fn inst_from_json_tagged_text_from_json_pap(ty: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonTaggedText_fromJson" / 3;
}

/// `Lean.Widget.instInhabitedTaggedText.default` (`deriving Inhabited`: `.text ""`).
pub fn inst_inhabited_tagged_text_default()
-> lean_types::lean::widget::tagged_text::TaggedText<lean_obj::Obj> {
    use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi as _};
    static DEFAULT: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::Value::into_obj(TaggedText::<lean_obj::Obj>::text(lean_obj::LString::new(
            "",
        )))
    });
    lean_obj::Value::from_obj(DEFAULT.get().clone())
}

/// `Lean.Widget.instInhabitedTaggedText`.
pub fn inst_inhabited_tagged_text() -> lean_types::init::prelude::Inhabited<
    lean_types::lean::widget::tagged_text::TaggedText<lean_obj::Obj>,
> {
    lean_types::init::prelude::Inhabited::from_obj(lean_obj::Value::into_obj(
        inst_inhabited_tagged_text_default(),
    ))
}

/// `Lean.Widget.instBEqTaggedText` (`deriving BEq`, over the tags' `BEq`).
pub fn inst_beq_tagged_text(
    inst: lean_types::init::prelude::BEq<lean_obj::Obj>,
) -> lean_types::init::prelude::BEq<lean_types::lean::widget::tagged_text::TaggedText<lean_obj::Obj>>
{
    lean_types::init::prelude::BEq::from_obj(lean_obj::Value::into_obj(
        inst_beq_tagged_text_beq_pap(lean_obj::Obj::boxed(0), lean_obj::Value::into_obj(inst)),
    ))
}

/// `Lean.Widget.instFromJsonTaggedText` (`deriving FromJson`, over the tags' `FromJson`).
pub fn inst_from_json_tagged_text(
    inst: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>,
) -> lean_types::lean::data::json::from_to_json::basic::FromJson<
    lean_types::lean::widget::tagged_text::TaggedText<lean_obj::Obj>,
> {
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        lean_obj::Value::into_obj(inst_from_json_tagged_text_from_json_pap(
            lean_obj::Obj::boxed(0),
            lean_obj::Value::into_obj(inst),
        )),
    )
}

/// `Lean.Widget.instInhabitedTaggedText._redArg`.
pub fn inst_inhabited_tagged_text_red_arg() -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_inhabited_tagged_text())
}

/// `Lean.Widget.instInhabitedTaggedText.default._redArg`.
pub fn inst_inhabited_tagged_text_default_red_arg() -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_inhabited_tagged_text_default())
}

/// `Lean.Widget.instBEqTaggedText._redArg`.
pub fn inst_beq_tagged_text_red_arg(inst: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_beq_tagged_text(lean_obj::Value::from_obj(inst)))
}

/// `Lean.Widget.instFromJsonTaggedText._redArg`.
pub fn inst_from_json_tagged_text_red_arg(inst: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_from_json_tagged_text(lean_obj::Value::from_obj(inst)))
}

// The monad-generic traversals (PORTING.md: plain Rust over the caller's `Monad` dictionary).

type Dict = std::rc::Rc<slean_data::monad::Dict>;

/// `Array.mapM g items` from `i` on, the results pushed onto `acc`: effects left to right.
fn array_map_m(
    d: &Dict,
    items: std::rc::Rc<Vec<TT>>,
    i: usize,
    acc: LArray<TT>,
    g: std::rc::Rc<dyn Fn(&Dict, TT) -> Obj>,
) -> Obj {
    if i >= items.len() {
        return d.pure(acc.into_obj());
    }
    let x = g(d, items[i].clone());
    let d2 = d.clone();
    d.bind(x, move |y| {
        array_map_m(
            &d2,
            items.clone(),
            i + 1,
            acc.clone().push(TT::from_obj(y)),
            g.clone(),
        )
    })
}

fn map_m_go(d: &Dict, f: &Closure, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { a0 } => d.pure(TT::text(a0.clone()).into_obj()),
        TaggedTextView::Append { a0 } => {
            let items = std::rc::Rc::new(a0.iter().cloned().collect::<Vec<TT>>());
            let f = f.clone();
            let g: std::rc::Rc<dyn Fn(&Dict, TT) -> Obj> =
                std::rc::Rc::new(move |d, x| map_m_go(d, &f, x));
            let d2 = d.clone();
            d.bind(array_map_m(d, items, 0, LArray::new(), g), move |arr| {
                d2.pure(TT::append(LArray::from_obj(arr)).into_obj())
            })
        }
        TaggedTextView::Tag { a0, a1 } => {
            let (d2, f2, a) = (d.clone(), f.clone(), a1.clone());
            d.bind(f.apply1(a0.clone()), move |t2| {
                let d3 = d2.clone();
                d2.bind(map_m_go(&d2, &f2, a.clone()), move |a2| {
                    d3.pure(TT::tag(t2.clone(), TT::from_obj(a2)).into_obj())
                })
            })
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.mapM f t`: `f` on every tag, in order.
pub fn map_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    let d: Dict = std::rc::Rc::new(slean_data::monad::Dict::new(&inst));
    map_m_go(&d, &Closure::from_obj(f), t)
}

fn for_m_go(d: &Dict, f: &Closure, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { .. } => d.pure(Obj::boxed(0)),
        TaggedTextView::Append { a0 } => {
            // `as.forM forM`.
            let items = std::rc::Rc::new(a0.iter().cloned().collect::<Vec<TT>>());
            fn go(d: &Dict, f: &Closure, items: std::rc::Rc<Vec<TT>>, i: usize) -> Obj {
                if i >= items.len() {
                    return d.pure(Obj::boxed(0));
                }
                let x = for_m_go(d, f, items[i].clone());
                let (d2, f2) = (d.clone(), f.clone());
                d.bind(x, move |_| go(&d2, &f2, items.clone(), i + 1))
            }
            go(d, f, items, 0)
        }
        TaggedTextView::Tag { a0, a1 } => {
            let (d2, f2, a) = (d.clone(), f.clone(), a1.clone());
            d.bind(f.apply2(a0.clone(), a1.clone().into_obj()), move |_| {
                for_m_go(&d2, &f2, a.clone())
            })
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.forM f t`: `f t a` at every tag, then its subtree, in order.
pub fn for_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    let d: Dict = std::rc::Rc::new(slean_data::monad::Dict::new(&inst));
    for_m_go(&d, &Closure::from_obj(f), t)
}

fn rewrite_m_go(d: &Dict, f: &Closure, t: TT) -> Obj {
    match t.view() {
        TaggedTextView::Text { a0 } => d.pure(TT::text(a0.clone()).into_obj()),
        TaggedTextView::Append { a0 } => {
            let items = std::rc::Rc::new(a0.iter().cloned().collect::<Vec<TT>>());
            let f = f.clone();
            let g: std::rc::Rc<dyn Fn(&Dict, TT) -> Obj> =
                std::rc::Rc::new(move |d, x| rewrite_m_go(d, &f, x));
            let d2 = d.clone();
            d.bind(array_map_m(d, items, 0, LArray::new(), g), move |arr| {
                d2.pure(TT::append(LArray::from_obj(arr)).into_obj())
            })
        }
        TaggedTextView::Tag { a0, a1 } => f.apply2(a0.clone(), a1.clone().into_obj()),
        _ => unreachable!(),
    }
}

/// `Lean.Widget.TaggedText.rewriteM f t`: like `mapM`, `f t a` replacing each tagged subtree.
pub fn rewrite_m(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, t: TT) -> Obj {
    let d: Dict = std::rc::Rc::new(slean_data::monad::Dict::new(&inst));
    rewrite_m_go(&d, &Closure::from_obj(f), t)
}
