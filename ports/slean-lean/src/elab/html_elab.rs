//! Port of Lean v4.37.0's `src/Lean/Data/Html/Elab.lean` (Copyright Lean FRO LLC, Apache 2.0):
//! the `html%{…}` term elaborator and the element checks. The views of
//! Lean/Data/Html/Syntax.lean are monad-generic; they are plain Rust here.

pub(crate) use crate::data::names::{name, name_fresh};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::core::Sum;
use lean_types::init::prelude::{
    Name, Preresolved, PreresolvedApi as _, Syntax, SyntaxApi as _, TSyntax,
};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::data::html::syntax::{TextCommentsView, TextCommentsViewApi as _};
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::{CoreM, TermM};
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

pub(crate) fn html_kind(k: &str) -> Name {
    name_fresh(&["Lean", "Html", "Syntax", k])
}
fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}
pub(crate) fn kind_is(stx: &Syntax, k: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(
        &slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()),
        k,
    )
}
pub(crate) fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}
pub(crate) fn num_args(stx: &Syntax) -> usize {
    slean_init::core_data::init::prelude::syntax_get_num_args(stx)
        .to_u64()
        .unwrap_or(0) as usize
}
pub(crate) fn args(stx: &Syntax) -> Vec<Syntax> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .cloned()
        .collect()
}
fn ts(stx: &Syntax) -> TSyntax {
    TSyntax::from_obj(stx.clone().into_obj())
}
/// `Elab.throwUnsupportedSyntax`.
fn unsupported() -> Exception {
    Exception::internal(
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
    )
}
fn str_const() -> Expr {
    crate::data::vocab::expr::mk_const(name(&["String"]), lean_types::List::nil())
}
fn level_zero() -> lean_types::lean::level::Level {
    crate::data::vocab::level::of_nat(&Nat::small(0))
}
/// `Prod String String`.
fn pair_type() -> Expr {
    crate::data::vocab::expr::mk_app2(
        crate::data::vocab::expr::mk_const(
            name(&["Prod"]),
            lean_types::List::from_vec(vec![level_zero(), level_zero()]),
        ),
        str_const(),
        str_const(),
    )
}

// ## The views of Lean/Data/Html/Syntax.lean, in Rust

/// `viewNodeAtom`: the single atom of a token node.
fn view_node_atom(stx: &Syntax) -> CoreResult<LString> {
    use lean_types::init::prelude::SyntaxView;
    if let SyntaxView::Node { args, .. } = stx.view()
        && args.len() == 1
        && let SyntaxView::Atom { val, .. } = args.get(0).unwrap().view()
    {
        return Ok(val.clone());
    }
    Err(unsupported())
}

/// `TagView`.
struct TagView {
    lt: Syntax,
    name: Syntax,
    attrs: Vec<Syntax>,
    gt: Syntax,
}

/// `ElementView`.
struct ElementView {
    start_tag: TagView,
    children: Option<Syntax>,
    end_tag: Option<TagView>,
}

/// `Element.view`.
fn element_view(stx: &Syntax) -> CoreResult<ElementView> {
    if !kind_is(stx, &html_kind("element")) {
        return Err(unsupported());
    }
    let start_tag = TagView {
        lt: arg(stx, 0),
        name: arg(stx, 1),
        attrs: args(&arg(stx, 2)),
        gt: arg(stx, 3),
    };
    if num_args(stx) == 4 {
        return Ok(ElementView {
            start_tag,
            children: None,
            end_tag: None,
        });
    }
    let end_tag = TagView {
        lt: arg(stx, 5),
        name: arg(stx, 6),
        attrs: Vec::new(),
        gt: arg(stx, 7),
    };
    Ok(ElementView {
        start_tag,
        children: Some(arg(stx, 4)),
        end_tag: Some(end_tag),
    })
}

fn interp_kind(is_many: bool) -> Name {
    html_kind(if is_many { "interpMany" } else { "interp" })
}

/// `Interp.view`: the interpolated term.
fn interp_term(stx: &Syntax, is_many: bool) -> CoreResult<Syntax> {
    if kind_is(stx, &interp_kind(is_many)) {
        Ok(arg(stx, 1))
    } else {
        Err(unsupported())
    }
}

enum AttrValView {
    Str(Syntax),
    Interp(Syntax),
}

/// `AttrVal.view`.
fn attr_val_view(stx: &Syntax) -> CoreResult<AttrValView> {
    let c = arg(stx, 0);
    if kind_is(&c, &name(&["str"])) {
        Ok(AttrValView::Str(c))
    } else if kind_is(&c, &interp_kind(false)) {
        Ok(AttrValView::Interp(c))
    } else {
        Err(unsupported())
    }
}

enum AttrView {
    Val { name: Syntax, val: Syntax },
    Bool(Syntax),
    Interp(bool, Syntax),
}

/// `Attr.view`.
fn attr_view(stx: &Syntax) -> CoreResult<AttrView> {
    let c = arg(stx, 0);
    if kind_is(&c, &html_kind("attrName")) {
        let val_q = arg(stx, 1);
        if num_args(&val_q) == 0 {
            Ok(AttrView::Bool(c))
        } else {
            Ok(AttrView::Val {
                name: c,
                val: arg(&val_q, 1),
            })
        }
    } else if kind_is(&c, &interp_kind(true)) {
        Ok(AttrView::Interp(true, c))
    } else if kind_is(&c, &interp_kind(false)) {
        Ok(AttrView::Interp(false, c))
    } else {
        Err(unsupported())
    }
}

enum ContentItemView {
    Element(Syntax),
    TextComments(TextCommentsView),
    Interp(bool, Syntax),
}

/// `Content.view`: runs of text and comments merged into one item.
fn content_view(c: &Syntax) -> CoreResult<Vec<ContentItemView>> {
    use lean_types::init::core::SumApi as _;
    let mut items = Vec::new();
    let mut tcs: Vec<Sum<TSyntax, TSyntax>> = Vec::new();
    let text_comments = |tcs: Vec<Sum<TSyntax, TSyntax>>| {
        ContentItemView::TextComments(TextCommentsView::mk(LArray::from_vec(tcs)))
    };
    for stx in args(c) {
        if kind_is(&stx, &html_kind("text")) {
            tcs.push(Sum::inl(ts(&stx)));
        } else if kind_is(&stx, &html_kind("comment")) {
            tcs.push(Sum::inr(ts(&stx)));
        } else {
            items.push(text_comments(std::mem::take(&mut tcs)));
            // `viewItem stx`.
            let item = if kind_is(&stx, &interp_kind(false)) {
                ContentItemView::Interp(false, stx)
            } else if kind_is(&stx, &interp_kind(true)) {
                ContentItemView::Interp(true, stx)
            } else if kind_is(&stx, &html_kind("element")) {
                ContentItemView::Element(stx)
            } else {
                return Err(unsupported());
            };
            items.push(item);
        }
    }
    if !tcs.is_empty() {
        items.push(text_comments(tcs));
    }
    Ok(items)
}

// ## Element checks

/// `throwErrorAt ref msg` in `CoreM`.
fn throw_error_at<T>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> CoreResult<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(r, m.ctx().r#ref());
    let act = Closure::cast_ref(
        crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
            .get()
            .as_obj(),
    )
    .apply1(msg.into_obj());
    let msg = Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    Err(Exception::error(r, MessageData::from_obj(msg)))
}

/// `MessageData.hint hint #[suggestion] (ref? := ref)`.
fn hint(
    m: &mut CoreM<'_>,
    hint: MessageData,
    suggestion: LString,
    r: Syntax,
) -> CoreResult<MessageData> {
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{
        Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let s = Suggestion::mk(
        TryThisSuggestion::mk(
            SuggestionText::string(suggestion),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        ),
        lean_types::Option::none(),
        lean_types::Option::none(),
        DiffGranularity::from_repr(0),
    );
    crate::meta::hint::exports::message_data_hint(
        m,
        hint,
        &LArray::from_vec(vec![s]),
        lean_types::Option::some(r),
        lean_types::Option::none(),
        false,
    )
}

/// `Lean.Html.Syntax.Element.checkNamesMatch stx`: an error when the end tag's name differs from
/// the start tag's (up to ASCII case).
#[lean_obj::lean_export("Lean.Html.Syntax.Element.checkNamesMatch", boxed, types(ret = "()"))]
pub fn check_names_match(m: &mut CoreM<'_>, stx: TSyntax) -> CoreResult<Obj> {
    let v = element_view(Syntax::cast_ref(stx.as_obj()))?;
    if let Some(end_tag) = v.end_tag {
        let start_name = view_node_atom(&v.start_tag.name)?;
        let end_name = view_node_atom(&end_tag.name)?;
        if end_name.as_str().to_ascii_lowercase() != start_name.as_str().to_ascii_lowercase() {
            let h = hint(
                m,
                text("Replace with start tag"),
                start_name.clone(),
                end_tag.name.clone(),
            )?;
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                text("Mismatched end tag, expected `"),
                                crate::data::vocab::message_format::string_to_message_data_port(
                                    start_name,
                                ),
                            ),
                            text("` but got `"),
                        ),
                        crate::data::vocab::message_format::string_to_message_data_port(end_name),
                    ),
                    text("`"),
                ),
                h,
            );
            return throw_error_at(m, &end_tag.name, msg);
        }
    }
    Ok(Obj::boxed(0))
}

/// `Lean.Html.Syntax.Element.checkNoVoidChildren stx`: an error when a void element has children.
#[lean_obj::lean_export(
    "Lean.Html.Syntax.Element.checkNoVoidChildren",
    boxed,
    types(ret = "()")
)]
pub fn check_no_void_children(m: &mut CoreM<'_>, stx: TSyntax) -> CoreResult<Obj> {
    let raw = Syntax::cast_ref(stx.as_obj()).clone();
    let v = element_view(&raw)?;
    if v.children.is_none() {
        return Ok(Obj::boxed(0));
    }
    let tag_name = view_node_atom(&v.start_tag.name)?;
    if !crate::data::data::html::is_void_element(tag_name.clone()) {
        return Ok(Obj::boxed(0));
    }
    let lt = slean_init::core_data::init::prelude::syntax_get_pos_q(&v.start_tag.lt, false);
    let gt = slean_init::core_data::init::prelude::syntax_get_pos_q(&v.start_tag.gt, false);
    let h = match (lt.get(), gt.get()) {
        (Some(lt), Some(gt)) => {
            use lean_types::lean::data::position::FileMapApi as _;
            let source = m.ctx().to_cold().file_map().source().clone();
            let self_closing = slean_rt::string::utf8_extract(
                &source,
                ::lean_obj::retype_ref(lt),
                ::lean_obj::retype_ref(gt),
            );
            let self_closing = LString::new(&format!("{}/>", self_closing.as_str()));
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(
                    "Make it self-closing",
                )),
            );
            hint(m, msg, self_closing, raw.clone())?
        }
        _ => text(""),
    };
    let msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                text("Void element `"),
                crate::data::vocab::message_format::string_to_message_data_port(tag_name),
            ),
            text("` cannot have children or an end tag"),
        ),
        h,
    );
    throw_error_at(m, &raw, msg)
}

// ## The elaborator

/// `withRef ref x` in `TermElabM`.
fn with_ref<R>(m: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(
        |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
        |m| f(m),
    )
}

fn core<'a, 'b>(m: &'a mut TermM<'b>) -> &'a mut CoreM<'b> {
    m.inner_mut().inner_mut()
}

/// `elabTermEnsuringType stx expectedType` with the default flags.
fn elab_ensuring(m: &mut TermM<'_>, stx: Syntax, ty: Expr) -> CoreResult<Expr> {
    crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        stx,
        lean_types::Option::some(ty),
        true,
        true,
        lean_types::Option::none(),
    )
}

/// `elabAttrVal stx` (private): a string literal's value (references decoded), or the
/// interpolated term as a `String`.
#[lean_obj::lean_export("_private.Lean.Data.Html.Elab.0.Lean.Elab.Html.elabAttrVal", boxed)]
pub fn elab_attr_val(m: &mut TermM<'_>, stx: &TSyntax) -> CoreResult<Expr> {
    let raw = Syntax::cast_ref(stx.as_obj()).clone();
    with_ref(m, &raw.clone(), |m| match attr_val_view(&raw)? {
        AttrValView::Str(s) => {
            let v = crate::elab::html_syntax::decode_character_references(core(m), ts(&s))?;
            Ok(crate::data::vocab::expr::mk_str_lit(v))
        }
        AttrValView::Interp(stx) => {
            let t = interp_term(&stx, false)?;
            elab_ensuring(m, t, str_const())
        }
    })
}

/// The quotation context of the current reference: `SourceInfo.fromRef ref` and macro-scoped
/// names.
struct Quot {
    info: lean_types::init::prelude::SourceInfo,
    ctx: Name,
    scope: Nat,
}

impl Quot {
    fn new(m: &mut TermM<'_>) -> Quot {
        let ctx = m.inner().inner().ctx();
        let cold = ctx.to_cold();
        Quot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
            ctx: cold.quot_context().clone(),
            scope: cold.curr_macro_scope().clone(),
        }
    }
    fn atom(&self, s: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(s))
    }
    fn ident(&self, raw: &str, val: Name, pre: Vec<Preresolved>) -> Syntax {
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(raw)),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.ctx.clone(),
                val,
                self.scope.clone(),
            ),
            lean_types::List::from_vec(pre),
        )
    }
    fn node(&self, kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind, LArray::from_vec(args))
    }
}

/// `elabAttr stx` (private): `.inl` one `(String × String)` pair, or `.inr` an array of them.
#[lean_obj::lean_export("_private.Lean.Data.Html.Elab.0.Lean.Elab.Html.elabAttr", boxed)]
pub fn elab_attr(m: &mut TermM<'_>, stx: &TSyntax) -> CoreResult<Sum<Expr, Expr>> {
    use lean_types::init::core::SumApi as _;
    let raw = Syntax::cast_ref(stx.as_obj()).clone();
    with_ref(m, &raw.clone(), |m| {
        let prod_mk = || {
            crate::data::vocab::expr::mk_const(
                name(&["Prod", "mk"]),
                lean_types::List::from_vec(vec![level_zero(), level_zero()]),
            )
        };
        match attr_view(&raw)? {
            AttrView::Val { name: n, val } => {
                let n = view_node_atom(&n)?;
                let val = elab_attr_val(m, &ts(&val))?;
                Ok(Sum::inl(crate::data::vocab::expr::mk_app4(
                    prod_mk(),
                    str_const(),
                    str_const(),
                    crate::data::vocab::expr::mk_str_lit(n),
                    val,
                )))
            }
            AttrView::Bool(n) => {
                let n = view_node_atom(&n)?;
                Ok(Sum::inl(crate::data::vocab::expr::mk_app4(
                    prod_mk(),
                    str_const(),
                    str_const(),
                    crate::data::vocab::expr::mk_str_lit(n),
                    crate::data::vocab::expr::mk_str_lit(LString::new("")),
                )))
            }
            AttrView::Interp(false, stx) => {
                let t = interp_term(&stx, false)?;
                Ok(Sum::inl(elab_ensuring(m, t, pair_type())?))
            }
            AttrView::Interp(true, stx) => {
                let t = interp_term(&stx, true)?;
                // `(ForIn.toArray (α := String × String) $(i.term))`
                let q = Quot::new(m);
                let string = q.ident(
                    "String",
                    name(&["String"]),
                    vec![
                        Preresolved::decl(name(&["String"]), lean_types::List::nil()),
                        Preresolved::namespace(name(&["Lean", "String"])),
                        Preresolved::namespace(name(&["Lean", "String"])),
                    ],
                );
                let pair = q.node(
                    name(&["term_×_"]),
                    vec![string.clone(), q.atom("×"), string],
                );
                let named = q.node(
                    name(&["Lean", "Parser", "Term", "namedArgument"]),
                    vec![
                        q.atom("("),
                        q.ident("α", name(&["α"]), Vec::new()),
                        q.atom(":="),
                        pair,
                        q.atom(")"),
                    ],
                );
                let f = q.ident(
                    "ForIn.toArray",
                    name(&["ForIn", "toArray"]),
                    vec![Preresolved::decl(
                        name(&["ForIn", "toArray"]),
                        lean_types::List::nil(),
                    )],
                );
                let quoted = q.node(
                    name(&["Lean", "Parser", "Term", "app"]),
                    vec![f, q.node(name(&["null"]), vec![named, t])],
                );
                let array_type = crate::data::vocab::expr::mk_app(
                    crate::data::vocab::expr::mk_const(
                        name(&["Array"]),
                        lean_types::List::from_vec(vec![level_zero()]),
                    ),
                    pair_type(),
                );
                Ok(Sum::inr(elab_ensuring(m, quoted, array_type)?))
            }
        }
    })
}

/// `elabAttrs stxs` (private): the attributes as one `Array (String × String)`.
#[lean_obj::lean_export("_private.Lean.Data.Html.Elab.0.Lean.Elab.Html.elabAttrs", boxed)]
pub fn elab_attrs(m: &mut TermM<'_>, stxs: &LArray<TSyntax>) -> CoreResult<Expr> {
    use lean_types::init::core::SumView;
    let pair = pair_type();
    let mut attrs = crate::meta::app_builder::exports::mk_array_lit(
        m.inner_mut(),
        pair.clone(),
        lean_types::List::nil(),
    )?;
    let array_fn = |f: &str| {
        crate::data::vocab::expr::mk_const(
            name_fresh(&["Array", f]),
            lean_types::List::from_vec(vec![level_zero()]),
        )
    };
    for attr in stxs.iter() {
        let e = elab_attr(m, attr)?;
        attrs = match e.view() {
            SumView::Inl { val } => crate::data::vocab::expr::mk_app3(
                array_fn("push"),
                pair.clone(),
                attrs,
                val.clone(),
            ),
            SumView::Inr { val } => crate::data::vocab::expr::mk_app3(
                array_fn("append"),
                pair.clone(),
                attrs,
                val.clone(),
            ),
            _ => unreachable!("Sum: two constructors"),
        };
    }
    Ok(attrs)
}

fn html_const(c: &str) -> Expr {
    crate::data::vocab::expr::mk_const(name_fresh(&["Lean", "Html", c]), lean_types::List::nil())
}

/// `elabContent stx` (private): the content as an `Html` term.
#[lean_obj::lean_export("_private.Lean.Data.Html.Elab.0.Lean.Elab.Html.elabContent", boxed)]
pub fn elab_content(m: &mut TermM<'_>, stx: &TSyntax) -> CoreResult<Expr> {
    let raw = Syntax::cast_ref(stx.as_obj()).clone();
    with_ref(m, &raw.clone(), |m| {
        let mut es: Vec<Expr> = Vec::new();
        for it in content_view(&raw)? {
            match it {
                ContentItemView::Element(stx) => with_ref(m, &stx.clone(), |m| {
                    check_names_match(core(m), ts(&stx))?;
                    check_no_void_children(core(m), ts(&stx))?;
                    let elem = element_view(&stx)?;
                    let tag_name = view_node_atom(&elem.start_tag.name)?;
                    let attrs = elab_attrs(
                        m,
                        &LArray::from_vec(elem.start_tag.attrs.iter().map(ts).collect()),
                    )?;
                    let children = match &elem.children {
                        Some(c) => Some(elab_content(m, &ts(c))?),
                        None => None,
                    };
                    es.push(crate::data::vocab::expr::mk_app3(
                        html_const("element"),
                        crate::data::vocab::expr::mk_str_lit(tag_name),
                        attrs,
                        children.unwrap_or_else(|| html_const("empty")),
                    ));
                    let _ = (&elem.start_tag.lt, &elem.start_tag.gt, &elem.end_tag);
                    Ok::<(), Exception>(())
                })?,
                ContentItemView::TextComments(tcs) => {
                    let r = crate::elab::html_syntax::get_syntax(tcs.clone());
                    with_ref(m, &r, |m| {
                        let val = crate::elab::html_syntax::get_text(core(m), &tcs)?;
                        if !val.as_str().is_empty() {
                            es.push(crate::data::vocab::expr::mk_app(
                                html_const("text"),
                                crate::data::vocab::expr::mk_str_lit(val),
                            ));
                        }
                        Ok::<(), Exception>(())
                    })?
                }
                ContentItemView::Interp(is_many, stx) => with_ref(m, &stx.clone(), |m| {
                    let t = interp_term(&stx, is_many)?;
                    let tm = if is_many {
                        // `(Html.ofCollection $(i.term))`
                        let q = Quot::new(m);
                        let f = q.ident(
                            "Html.ofCollection",
                            name(&["Html", "ofCollection"]),
                            vec![Preresolved::decl(
                                name(&["Lean", "Html", "ofCollection"]),
                                lean_types::List::nil(),
                            )],
                        );
                        q.node(
                            name(&["Lean", "Parser", "Term", "app"]),
                            vec![f, q.node(name(&["null"]), vec![t])],
                        )
                    } else {
                        t
                    };
                    let html = crate::data::vocab::expr::mk_const(
                        name(&["Lean", "Html"]),
                        lean_types::List::nil(),
                    );
                    es.push(elab_ensuring(m, tm, html)?);
                    Ok::<(), Exception>(())
                })?,
            }
        }
        if es.is_empty() {
            return Ok(html_const("empty"));
        }
        let html =
            crate::data::vocab::expr::mk_const(name(&["Lean", "Html"]), lean_types::List::nil());
        let children = crate::meta::app_builder::exports::mk_array_lit(
            m.inner_mut(),
            html,
            lean_types::List::from_vec(es),
        )?;
        Ok(crate::data::vocab::expr::mk_app(
            html_const("ofArray"),
            children,
        ))
    })
}

/// The `elab_rules : term | `(term| html%{$h:content}) => elabContent h` elaborator.
pub fn elab_html(
    m: &mut TermM<'_>,
    stx: Syntax,
    _expected_type: &lean_types::Option<Expr>,
) -> CoreResult<Expr> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &html_kind("html%")) {
        return Err(unsupported());
    }
    let h = arg(&stx, 2);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(h.clone(), &html_kind("content")) {
        return Err(unsupported());
    }
    elab_content(m, &ts(&h))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Html.htmlCmd", module = "Lean.Data.Html.Elab")] pub c_l_lean_elab_html_htmlcmd "Lean.Elab.Html.htmlCmd" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_11();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_0 "Lean.Elab.Html.htmlCmd._closed_0" = {
        let x_1 = s("Elab");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_1 "Lean.Elab.Html.htmlCmd._closed_1" = {
        let x_1 = s("htmlCmd");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_10 "Lean.Elab.Html.htmlCmd._closed_10" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_9();
        let x_2 = c_l_lean_elab_html_htmlcmd_closed_6();
        let x_3 = c_l_lean_elab_html_htmlcmd_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_11 "Lean.Elab.Html.htmlCmd._closed_11" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_10();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_elab_html_htmlcmd_closed_2();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_2 "Lean.Elab.Html.htmlCmd._closed_2" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_1();
        let x_2 = c_l_lean_html_syntax_element_view_at_00lean_html_syntax_element_checknamesmatch_spec_0_closed_1();
        let x_3 = c_l_lean_elab_html_htmlcmd_closed_0();
        let x_4 = c_l_lean_html_syntax_element_view_at_00lean_html_syntax_element_checknamesmatch_spec_0_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_3 "Lean.Elab.Html.htmlCmd._closed_3" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_4 "Lean.Elab.Html.htmlCmd._closed_4" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_3();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_5 "Lean.Elab.Html.htmlCmd._closed_5" = {
        let x_1 = s("#html ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_6 "Lean.Elab.Html.htmlCmd._closed_6" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_5();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_7 "Lean.Elab.Html.htmlCmd._closed_7" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_8 "Lean.Elab.Html.htmlCmd._closed_8" = {
        let x_1 = c_l_lean_elab_html_htmlcmd_closed_7();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_html_htmlcmd_closed_9 "Lean.Elab.Html.htmlCmd._closed_9" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_html_htmlcmd_closed_8();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_element_view_at_00lean_html_syntax_element_checknamesmatch_spec_0_closed_0 "Lean.Html.Syntax.Element.view._at_.Lean.Html.Syntax.Element.checkNamesMatch.spec_0._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_html_syntax_element_view_at_00lean_html_syntax_element_checknamesmatch_spec_0_closed_1 "Lean.Html.Syntax.Element.view._at_.Lean.Html.Syntax.Element.checkNamesMatch.spec_0._closed_1" = {
        let x_1 = s("Html");
        x_1
    } }
}
