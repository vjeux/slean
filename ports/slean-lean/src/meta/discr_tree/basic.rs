//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Basic.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) on SAFETY.md's safe API: the `noindex` annotation, the formatting functions and
//! `keysAsPattern`. The order of keys (`Key.lt`) and insertion are slean-tables' ([`slean_tables::tree`]): an import's
//! tables are made with them, too.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, KeyView, Trie};
pub use slean_tables::tree::{insert_key_value, insert_key_value_with, key_lt, no_entries};

names! {
    N_NOINDEX = "noindex";
}

/// `mkNoindexAnnotation e`.
pub fn mk_noindex_annotation(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_annotation(N_NOINDEX.get().clone(), e)
}

/// `hasNoindexAnnotation e`.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.hasNoindexAnnotation", boxed)]
pub fn has_noindex_annotation(e: &Expr) -> bool {
    crate::data::vocab::expr3::annotation_q(N_NOINDEX.get(), e)
        .get()
        .is_some()
}

/// `keysAsPattern.go parenIfNonAtomic` over the remaining keys (`next?` pops the front).
fn keys_as_pattern_go(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &mut std::slice::Iter<'_, Key>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::message::{MessageData, of_expr, of_format};
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let Some(key) = keys.next() else {
        return Ok(of_format(Format::nil()));
    };
    let text = |s: &str| of_format(Format::text(lean_obj::LString::new(s)));
    let go_n = |m: &mut crate::core::rt::core_m::CoreM<'_>,
                keys: &mut std::slice::Iter<'_, Key>,
                n: &lean_obj::Nat|
     -> crate::core::rt::core_m::CoreResult<Vec<MessageData>> {
        let mut r = Vec::new();
        let n = n.to_small().unwrap_or(usize::MAX);
        for _ in 0..n {
            r.push(keys_as_pattern_go(m, keys, true)?);
        }
        Ok(r)
    };
    match key.view() {
        KeyView::Const { a0, a1 } => {
            // `mkConstWithLevelParams declName`.
            use lean_types::lean::declaration::ConstantValApi as _;
            let Some(cval) =
                m.with_env_ref(|env| crate::env::environment::find_const_val_info(env, a0, false))
            else {
                // `getConstInfo`'s unknown-constant error.
                return crate::core::rt::monad_env::throw_unknown_constant(m, a0.clone());
            };
            let ps = cval.level_params();
            let us =
                lean_types::List::from_vec(ps.iter().map(|p| Level::param(p.clone())).collect());
            let f = of_expr(&Expr::r#const(a0.clone(), us));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Fvar { a0, a1 } => {
            let f = of_expr(&Expr::fvar(a0.clone()));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Proj { a1, a2, .. } => {
            let s = keys_as_pattern_go(m, keys, true)?;
            let i = slean_init::core_data::init::data::repr::nat_repr_fast(
                a1.add(&lean_obj::Nat::small(1)),
            );
            let f = crate::m!(s, ".", of_format(Format::text(i)));
            let args = go_n(m, keys, a2)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Arrow => {
            let args = go_n(m, keys, &lean_obj::Nat::small(1))?;
            Ok(keys_as_pattern_mk_app(
                text("∀ "),
                args,
                paren_if_non_atomic,
            ))
        }
        KeyView::Star => Ok(text("_")),
        KeyView::Other => Ok(text("<other>")),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => Ok(of_format(Format::text(
                slean_init::core_data::init::data::repr::nat_repr_fast(val.clone()),
            ))),
            lean_types::lean::expr::LiteralView::StrVal { val } => {
                Ok(crate::data::vocab::message_format::string_to_message_data_port(val.clone()))
            }
        },
        _ => unreachable!("Key: not a key"),
    }
}

/// `keysAsPattern.mkApp f args parenIfNonAtomic`: `f` alone, or `f` with the arguments each
/// after a line break, nested by 2, in parentheses or a group.
fn keys_as_pattern_mk_app(
    f: crate::core::rt::message::MessageData,
    args: Vec<crate::core::rt::message::MessageData>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::of_format;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    if args.is_empty() {
        return f;
    }
    let mut r = of_format(Format::text(lean_obj::LString::new("")));
    for arg in args {
        r = MessageData::compose(MessageData::compose(r, of_format(Format::line())), arg);
    }
    let r = MessageData::compose(f, MessageData::nest(lean_obj::Nat::small(2), r));
    if paren_if_non_atomic {
        crate::data::vocab::message::message_paren(r)
    } else {
        MessageData::group(r)
    }
}

/// `keysAsPattern keys`: the keys read back as a pattern (`go` on the whole list, unparenthesized).
pub fn keys_as_pattern(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &[Key],
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    keys_as_pattern_go(m, &mut keys.iter(), false)
}

/// `Key.format k`: `*`, `◾`, the literal (a string quoted), the constant or free variable name,
/// `S.i` for a projection, `∀` for an arrow.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.format", lends = [0])]
pub fn key_format(k: &Key) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::meta::discr_tree::types::KeyView;
    let text = |s: &str| Format::text(lean_obj::LString::new(s));
    let name = |n: &Name| {
        Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
        )
    };
    match k.view() {
        KeyView::Star => text("*"),
        KeyView::Other => text("◾"),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => text(&val.to_string()),
            lean_types::lean::expr::LiteralView::StrVal { val } => Format::text(
                slean_init::core_data::init::data::repr::string_quote(val.clone()),
            ),
        },
        KeyView::Const { a0, .. } => name(a0),
        KeyView::Proj { a0, a1, .. } => {
            Format::append(Format::append(name(a0), text(".")), text(&a1.to_string()))
        }
        KeyView::Fvar { a0, .. } => name(a0.name()),
        KeyView::Arrow => text("∀"),
        _ => unreachable!("Key: not a key"),
    }
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `Trie.format t` with the values' `ToFormat` dictionary (a one-field class: the
    /// function itself).
    fn trie_format(tofmt: &Obj, t: &Trie<Obj>) -> lean_types::init::data::format::basic::Format {
        use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let group = |f: Format| Format::group(f, FlattenBehavior::AllOrNone);
        let paren = slean_init::core_data::init::data::format::basic::paren;
        match discr_trie_view(&discr_trie_force(t)) {
            TrieView::Chain { key, child } => group(paren(Format::append(
                Format::append(
                    Format::append(text("chain "), super::key_format(key)),
                    text(" => "),
                ),
                trie_format(tofmt, child),
            ))),
            TrieView::Node { vs, children } => {
                let vs_fmt = if vs.is_empty() {
                    Format::nil()
                } else {
                    let arr =
                        slean_init::core_data::init::data::format::instances::inst_to_format_array(
                            Value::from_obj(tofmt.clone()),
                        );
                    let f = lean_obj::closure::Closure::from_obj(arr.into_obj())
                        .into_apply1(vs.clone().into_obj());
                    Format::append(text(" "), Format::from_obj(f))
                };
                let parts: Vec<Format> = children
                    .iter()
                    .map(|p| {
                        Format::append(
                            Format::line(),
                            paren(Format::append(
                                Format::append(super::key_format(p.fst()), text(" => ")),
                                trie_format(tofmt, p.snd()),
                            )),
                        )
                    })
                    .collect();
                group(paren(Format::append(
                    Format::append(text("node"), vs_fmt),
                    slean_init::core_data::init::data::format::basic::join(
                        lean_types::List::from_vec(parts),
                    ),
                )))
            }
        }
    }
    /// `DiscrTree.format d`: each root entry `(k => t)`, in the root map's order, on its own
    /// line, the whole grouped.
    pub fn format_e(
        tofmt: lean_types::init::data::format::basic::ToFormat<Obj>,
        d: DiscrTree<Obj>,
    ) -> lean_types::init::data::format::basic::Format {
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let tofmt = tofmt.into_obj();
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let (_, r) = d.root().foldl((true, Format::nil()), |(first, acc), k, c| {
            let sep = if first { Format::nil() } else { Format::line() };
            let entry = slean_init::core_data::init::data::format::basic::paren(Format::append(
                Format::append(super::key_format(k), text(" => ")),
                trie_format(&tofmt, c),
            ));
            (false, Format::append(Format::append(acc, sep), entry))
        });
        Format::group(r, FlattenBehavior::AllOrNone)
    }

    /// `keysAsPattern keys`.
    pub fn keys_as_pattern(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        keys: LArray<Key>,
    ) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
        let keys: Vec<Key> = keys.iter().cloned().collect();
        super::keys_as_pattern(m, &keys)
    }

    /// `DiscrTree.instInhabited`: `⟨{}⟩` (the empty tree).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instInhabited", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited() -> lean_types::init::prelude::Inhabited<DiscrTree<Obj>> {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_types::init::prelude::Inhabited::mk(super::no_entries())
    }

    /// `DiscrTree.empty` (its type argument erased).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.empty", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn empty() -> DiscrTree<Obj> {
        super::no_entries()
    }
    /// `DiscrTree.insertKeyValue d keys v` with `[BEq α]`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.insertKeyValue", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn insert_key_value(
        beq: lean_types::init::prelude::BEq<Obj>,
        d: DiscrTree<Obj>,
        keys: LArray<Key>,
        v: Obj,
    ) -> DiscrTree<Obj> {
        super::insert_key_value(beq.into_obj(), d, &keys, v)
    }
    /// `createNodes keys v i`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.createNodes", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed), red_arg_boxed)]
    pub fn create_nodes(keys: &LArray<Key>, v: Obj, i: &lean_obj::Nat) -> Trie<Obj> {
        slean_tables::tree::path(keys, &v, i.to_u64().map_or(usize::MAX, |n| n as usize))
    }
    /// `insertAux keys v i t` with `[BEq α]`.
    pub fn insert_aux(
        beq: lean_types::init::prelude::BEq<Obj>,
        keys: LArray<Key>,
        v: Obj,
        i: lean_obj::Nat,
        t: Trie<Obj>,
    ) -> Trie<Obj> {
        let beq = lean_obj::closure::Closure::from_obj(beq.into_obj());
        let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
        slean_tables::tree::insert_into(
            &eq,
            &keys,
            &v,
            i.to_u64().map_or(usize::MAX, |n| n as usize),
            t,
        )
    }
    use super::*;

    /// `Key.lt a b`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.lt", boxed, answers)]
    pub fn lt(a: &Key, b: &Key) -> bool {
        key_lt(a, b)
    }
}
