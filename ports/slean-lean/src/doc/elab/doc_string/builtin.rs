//! Port of Lean v4.35.0's `src/Lean/Elab/DocString/Builtin.lean` (Copyright Lean FRO, LLC;
//! Apache 2.0) on the safe API: the builtin Verso roles, code blocks, commands and code
//! suggestions.

use crate::core::rt::message as msg;
use crate::doc::elab::doc_string::{self as ds, Inl};
use crate::m;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxApi, TSyntax, TSyntaxApi};
use lean_types::lean::doc_string::extension::{ElabInline, ElabInlineApi};
use lean_types::lean::doc_string::types::InlineApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::{CoreM, DocM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

type R<T> = Result<T, Exception>;

fn ls(s: &str) -> LString {
    LString::new(s)
}

fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

/// `Inline.custom val content`: `.other (.custom (.mk val)) content`, `val`'s type named by its
/// `TypeName` instance.
fn inline_custom(type_name: &Obj, val: Obj, content: Vec<Inl>) -> Inl {
    Inl::other(
        ElabInline::custom(ds::dynamic_mk(type_name, val)),
        LArray::from_vec(content),
    )
}

// The `Lean.Doc.Syntax` node kinds (src/Lean/DocString/Syntax.lean) this module's quotation
// patterns match. A pattern checks a node's kind, then each child pattern at its position: an atom
// or an untyped antiquotation matches anything, `$s:str` checks the child's kind, a `*` splice
// takes the child's arguments, and a fixed list of children checks a null node of that many.
names! {
    CODE_KIND = "Lean.Doc.Syntax.code";
    TEXT_KIND = "Lean.Doc.Syntax.text";
    ROLE_KIND = "Lean.Doc.Syntax.role";
    CODEBLOCK_KIND = "Lean.Doc.Syntax.codeblock";
    FLAG_ON_KIND = "Lean.Doc.Syntax.flag_on";
    STR_LIT_KIND = "str";
}

/// `stx.isOfKind k`.
fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `stx.matchesNull n`: a null node of `n` arguments.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(n))
}

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `onlyCodes stxs` (private): the string literals of the role's code elements, text of
/// whitespace only allowed between them; any other element is an error at it.
pub fn only_codes(m: &mut DocM<'_>, stxs: &LArray<TSyntax>) -> R<Vec<TSyntax>> {
    let mut codes = Vec::new();
    for stx in stxs.iter() {
        let stx = stx.raw();
        // `` `(inline|code($s)) ``.
        if is_of_kind(stx, CODE_KIND.get()) {
            codes.push(TSyntax::mk(at(stx, 1)));
            continue;
        }
        // `` `(inline|$s:str) ``: a `text` node whose child is a string literal.
        let s = at(stx, 0);
        if is_of_kind(stx, TEXT_KIND.get()) && is_of_kind(&s, STR_LIT_KIND.get()) {
            let text = slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::mk(s));
            if !text.as_str().chars().all(is_whitespace) {
                return ds::throw_error_at(m, stx, msg::of_str("Expected code"));
            }
            continue;
        }
        return ds::throw_error_at(m, stx, msg::of_str("Expected code"));
    }
    Ok(codes)
}

/// `onlyCode stxs` (private): the string literal of the role's single code element.
pub fn only_code(m: &mut DocM<'_>, stxs: &LArray<TSyntax>) -> R<TSyntax> {
    let mut codes = only_codes(m, stxs)?;
    if codes.len() == 1 {
        return Ok(codes.pop().expect("one code element"));
    }
    ds::throw_error(m, msg::of_str("Expected precisely 1 code argument"))
}

/// `s.getString`: a string literal's value.
fn get_string(s: &TSyntax) -> LString {
    slean_init::core_data::init::meta::defs::tsyntax_get_string(s)
}

/// `elabExtraTerm stx expectedType?`: the term elaborated and synthesized, its constants recorded
/// as extra module uses.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.elabExtraTerm", boxed)]
pub fn elab_extra_term(
    t: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    let e = crate::elab::synthetic_m_vars::elab_term_and_synthesize(t, stx, expected_type_q)?;
    for c_name in crate::data::util::fold_consts::get_used_constants(e.clone()).iter() {
        crate::doc::term_ops::record_extra_mod_use_from_decl(t, c_name.clone(), false)?;
    }
    Ok(e)
}

/// `mkIdentFrom' src val`: an identifier for `val` with `src`'s head info.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.mkIdentFrom'", boxed)]
pub fn mk_ident_from_prime(src: &Syntax, val: Name) -> TSyntax {
    let info = slean_init::core_data::init::prelude::syntax_get_head_info(src);
    let s = ds::name_to_string(&val);
    let raw = slean_init::core_data::init::prelude::string_to_raw_substring(s);
    TSyntax::mk(Syntax::ident(info, raw, val, List::nil()))
}

/// `checkNameExists d`: the deferred check that a `PostponedName` resolves to a constant.
pub fn check_name_exists_r(core: &mut CoreM<'_>, d: Obj) -> R<()> {
    use lean_types::lean::elab::doc_string::builtin::postponed::{PostponedName, PostponedNameApi};
    names! {
        POSTPONED_NAME = "Lean.Doc.PostponedName";
    }
    let inst =
        crate::lean_globals::lean::elab::doc_string::builtin::postponed::INST_TYPE_NAME_POSTPONED_NAME.get();
    let Some(v) = ds::dynamic_get(&d, inst.data()) else {
        let msg = m!(
            "internal error: expected a `",
            crate::data::vocab::message_format::of_const_name_port(
                POSTPONED_NAME.get().clone(),
                false
            ),
            "`"
        );
        return crate::doc::log::throw_error(core, msg);
    };
    let name = PostponedName::cast_ref(v).name().clone();
    let id = slean_init::core_data::init::meta::defs::mk_ident(name);
    crate::meta::reserved_name_action::realize_global_const_no_overload(core, id.raw().clone())
        .map(drop)
}

/// `getQualified x`: the non-private constants `x` is a suffix of, unresolved against the scope.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.getQualified", boxed)]
pub fn get_qualified(m: &mut DocM<'_>, x: &Name) -> R<LArray<Name>> {
    if is_anonymous(x) {
        return Ok(LArray::new());
    }
    let env = ds::get_env(m);
    let consts = crate::env::environment::constants(env);
    let names = crate::doc::elab::doc_string::smap_const_list(&consts.into_obj());
    let mut out = Vec::new();
    for p in names.iter() {
        let y = p.fst();
        if !crate::core::private_name::is_private_name(y)
            && crate::data::data::name::is_suffix_of(x, y)
        {
            out.push(y.clone());
        }
    }
    let mut res = Vec::with_capacity(out.len());
    for y in out {
        res.push(
            crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                crate::doc::elab::doc_string::term(m),
                &y,
                false,
            )?,
        );
    }
    Ok(LArray::from_vec(res))
}

/// `name full scope xs`: the role's code element as a reference to a local variable or a constant
/// (resolved now, or by a deferred check with an import scope).
pub fn name_r(m: &mut DocM<'_>, full: LOption<TSyntax>, scope: Obj, xs: &Obj) -> R<Inl> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::builtin::scopes::{DocScope, DocScopeView};
    use lean_types::lean::elab::doc_string::builtin::{Const, ConstApi, Local, LocalApi};
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, TermInfo, TermInfoApi,
    };
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::hint::SuggestionApi as _;
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let x = slean_init::core_data::init::meta::defs::string_to_name(code.clone());
    if is_anonymous(&x) {
        let trimmed = code
            .as_str()
            .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'));
        let h = if code.as_str() != trimmed && !trimmed.is_empty() {
            let text = ds::get_file_map(m);
            let ref_q = (|| {
                let stx = LArray::<Syntax>::cast_ref(xs).iter().next()?.clone();
                // `` `(inline|code(%$tk1 $_ )%$tk2) ``: the delimiters are the node's first and
                // last children.
                if !is_of_kind(&stx, CODE_KIND.get()) {
                    return None;
                }
                let (_, pos) = ds::get_range(&at(&stx, 0))?;
                let (tail_pos, _) = ds::get_range(&at(&stx, 2))?;
                use lean_types::init::prelude::{PosRaw, PosRawApi, SourceInfo, SourceInfoApi};
                let info = SourceInfo::synthetic(
                    PosRaw::mk(pos.clone()),
                    PosRaw::mk(tail_pos.clone()),
                    false,
                );
                Some(slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                    ds::extract(text.source(), &pos, &tail_pos),
                    info,
                ))
            })();
            match ref_q {
                Some(r) => {
                    let r = r.raw().clone();
                    let sugg = ds::hint_suggestion(ls(trimmed));
                    ds::lift(m, |t| {
                        ds::message_hint(
                            t,
                            msg::of_str("Remove surrounding whitespace:"),
                            vec![sugg],
                            Some(r),
                        )
                    })?
                }
                None => msg::of_str(""),
            }
        } else {
            msg::of_str("")
        };
        return ds::throw_error_at(m, s.raw(), m!("Not a valid name.", h));
    }
    let n = mk_ident_from_prime(s.raw(), x.clone());
    let n_id = slean_init::core_data::init::prelude::syntax_get_id(n.raw());
    match full.get() {
        Some(r) => {
            if !crate::data::data::name::is_suffix_of(
                &x,
                &slean_init::core_data::init::prelude::syntax_get_id(r.raw()),
            ) {
                ds::log_error_at(
                    m,
                    r.raw(),
                    msg::of_text_string(ls("Expected a qualified version of {x}")),
                )?;
                return Ok(Inl::code(code));
            }
        }
        None => {
            let local = ds::lift(m, |t| {
                crate::elab::term::term_elab_m::resolve_local_name(t, n_id.clone())
            })?;
            if let Some(p) = local.get() {
                let (e, fields) = (p.fst().clone(), p.snd().clone());
                let ty = ds::lift(m, |t| {
                    crate::meta::infer_type::exports::infer_type_imp(t.inner_mut(), e.clone())
                })?;
                if fields.is_nil() {
                    let lctx = ds::get_state(m).lctx().clone();
                    ds::push_info_leaf(
                        m,
                        Info::of_term_info(TermInfo::mk(
                            ElabInfo::mk(Name::anonymous(), n.raw().clone()),
                            lctx.clone(),
                            LOption::some(ty.clone()),
                            e.clone(),
                            false,
                            false,
                        )),
                    );
                    let ExprView::Fvar { fvar_id } = e.view() else {
                        unreachable!("a local's expression is a free variable");
                    };
                    let data = Local::mk(x.clone(), fvar_id.clone(), lctx, ty);
                    let inst =
                        crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LOCAL
                            .get();
                    return Ok(inline_custom(
                        inst.data(),
                        data.into_obj(),
                        vec![Inl::code(code)],
                    ));
                }
            }
        }
    }
    match DocScope::cast_ref(&scope).view() {
        DocScopeView::Local => {
            let x = match full.get() {
                Some(r) => {
                    let id = r.raw().clone();
                    let x = ds::lift(m, |t| {
                        crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                            t.inner_mut().inner_mut(),
                            id,
                            LOption::none(),
                        )
                    })?;
                    crate::doc::elab::doc_string::add_const_info(
                        m,
                        |m| crate::doc::elab::doc_string::term(m),
                        n.raw().clone(),
                        x.clone(),
                        LOption::none(),
                    )?;
                    x
                }
                None => {
                    let id = n.raw().clone();
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            ds::lift(m, |t| {
                                crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                                    t.inner_mut().inner_mut(),
                                    id,
                                    LOption::none(),
                                )
                            })
                            .map(Ok)
                        },
                        |_, e: Exception| Ok(Err(e)),
                    )?;
                    match r {
                        Ok(x) => x,
                        Err(err) => {
                            let r = ds::get_ref(m);
                            // `` `(inline|role{$_x $_args*}%$tok[$_*]) ``: `tok` is the role's
                            // closing brace.
                            if is_of_kind(&r, ROLE_KIND.get()) {
                                let tok = at(&r, 3);
                                let ss = get_qualified(m, &n_id)?;
                                let h = if ss.is_empty() {
                                    msg::of_str("")
                                } else {
                                    let suggs = ss
                                        .iter()
                                        .map(|q| {
                                            let s = format!(
                                                " (full := {})}}",
                                                ds::name_to_string(q).as_str()
                                            );
                                            ds::hint_suggestion(ls(&s))
                                                .with_preview_span_q(LOption::some(r.clone()))
                                        })
                                        .collect();
                                    ds::lift(m, |t| {
                                        ds::message_hint(
                                            t,
                                            msg::of_str("Insert a fully-qualified name:"),
                                            suggs,
                                            Some(tok),
                                        )
                                    })?
                                };
                                let em = crate::env::exception::to_message_data(err);
                                ds::log_error_at(m, s.raw(), m!(em, h))?;
                            } else {
                                let em = crate::env::exception::to_message_data(err);
                                ds::log_error_at(m, s.raw(), em)?;
                            }
                            return Ok(Inl::code(ds::name_to_string(&n_id)));
                        }
                    }
                }
            };
            let inst =
                crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_CONST.get();
            Ok(inline_custom(
                inst.data(),
                Const::mk(x).into_obj(),
                vec![Inl::code(code)],
            ))
        }
        DocScopeView::Import { mods } => {
            use lean_types::lean::elab::doc_string::builtin::postponed::{
                PostponedName, PostponedNameApi,
            };
            let nm = match full.get() {
                Some(r) => slean_init::core_data::init::prelude::syntax_get_id(r.raw()),
                None => x,
            };
            let inst = crate::lean_globals::lean::elab::doc_string::builtin::postponed::INST_TYPE_NAME_POSTPONED_NAME.get();
            let check = ds::dynamic_mk(inst.data(), PostponedName::mk(nm).into_obj());
            let r = ds::get_ref(m);
            let index = ds::add_deferred_check(m, check, mods.clone(), &r)?;
            Ok(Inl::other(
                ElabInline::deferred(index),
                LArray::from_vec(vec![Inl::code(code)]),
            ))
        }
        DocScopeView::_Phantom(..) => unreachable!(),
    }
}

/// `similarNames x xs`: the names of `xs` closest to `x` in edit distance, within a threshold that
/// grows with `x`'s length.
pub fn similar_names_r(x: &Name, xs: &LArray<Name>) -> LArray<Name> {
    let s = ds::name_to_string(x);
    let len = s.as_str().chars().count();
    let mut threshold: usize = if len < 5 {
        1
    } else if len < 8 {
        2
    } else {
        3
    };
    let mut candidates: Vec<(Name, usize)> = Vec::new();
    for y in xs.iter() {
        let ys = ds::name_to_string(y);
        let d = crate::data::data::edit_distance::levenshtein(&s, &ys, &Nat::small(threshold));
        if let Some(d) = d.get().and_then(|d| d.to_small()) {
            if d < threshold {
                threshold = d;
            }
            if d <= threshold {
                candidates.push((y.clone(), d));
            }
        }
    }
    LArray::from_vec(
        candidates
            .into_iter()
            .filter(|(_, d)| *d <= threshold)
            .map(|(y, _)| y)
            .collect(),
    )
}

/// `module checked xs`: the role's code element as a module name, checked (unless disabled) to be
/// transitively imported.
pub fn module_r(m: &mut DocM<'_>, checked: bool, xs: &Obj) -> R<Inl> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::builtin::{ModuleName, ModuleNameApi};
    use lean_types::lean::meta::hint::SuggestionApi as _;
    names! {
        CHECKED = "checked";
    }
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let x = slean_init::core_data::init::meta::defs::string_to_name(code.clone());
    let n = mk_ident_from_prime(s.raw(), x.clone());
    if checked {
        let env = ds::get_env(m);
        let header = crate::env::environment::header(&env);
        let module_names = lean_types::compat::env_header_module_names(&header);
        if x != crate::env::environment::main_module(&env) && !module_names.iter().any(|y| *y == x)
        {
            let ss = similar_names_r(&x, &module_names);
            let r = ds::get_ref(m);
            // `` `(inline|role{$x +checked}%$tk2[$_]) ``, then `` `(inline|role{$_}%$tk2[$_]) ``:
            // a role with the one argument `+checked` (or none) and one content element.
            let args = at(&r, 2);
            let one_content = matches_null(&at(&r, 5), 1);
            let unchecked = if !is_of_kind(&r, ROLE_KIND.get()) {
                None
            } else if matches_null(&args, 1) {
                let flag = at(&args, 0);
                if is_of_kind(&flag, FLAG_ON_KIND.get())
                    && slean_init::core_data::init::prelude::syntax_matches_ident(
                        &at(&flag, 1),
                        CHECKED.get(),
                    )
                    && one_content
                {
                    let b = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
                        &at(&r, 1),
                        false,
                    );
                    let e =
                        slean_init::core_data::init::prelude::syntax_get_pos_q(&at(&r, 3), false);
                    match (b.get(), e.get()) {
                        (Some(b), Some(e)) => {
                            use lean_types::init::prelude::PosRawApi;
                            use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
                            let text = ds::get_file_map(m);
                            let src = ds::extract(text.source(), b.byte_idx(), e.byte_idx());
                            let info = SourceInfo::synthetic(b.clone(), e.clone(), false);
                            let span = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                                src, info,
                            );
                            Some(
                                ds::hint_suggestion(ls(""))
                                    .with_span_q(LOption::some(span.raw().clone()))
                                    .with_preview_span_q(LOption::some(r.clone())),
                            )
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            } else if matches_null(&args, 0) && one_content {
                Some(
                    ds::hint_suggestion(ls(" -checked}"))
                        .with_span_q(LOption::some(at(&r, 3)))
                        .with_preview_span_q(LOption::some(r.clone())),
                )
            } else {
                None
            };
            let mut suggs: Vec<_> = unchecked.into_iter().collect();
            suggs.extend(ss.iter().map(|y| {
                ds::hint_suggestion(ds::name_to_string(y))
                    .with_span_q(LOption::some(n.raw().clone()))
                    .with_preview_span_q(LOption::some(r.clone()))
            }));
            let h = if suggs.is_empty() {
                msg::of_str("")
            } else {
                let r2 = r.clone();
                ds::lift(m, |t| {
                    ds::message_hint(
                        t,
                        msg::of_str(
                            "Either disable the existence check or use an imported module:",
                        ),
                        suggs,
                        Some(r2),
                    )
                })?
            };
            ds::log_error_at(
                m,
                n.raw(),
                m!(
                    "Module is not transitively imported by the current module.",
                    h
                ),
            )?;
        }
    }
    let inst =
        crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_MODULE_NAME.get();
    Ok(inline_custom(
        inst.data(),
        ModuleName::mk(x).into_obj(),
        vec![Inl::code(code)],
    ))
}

/// A `ParserFn` value of a compiled parser function.
pub fn parser_fn(
    f: fn(
        lean_types::lean::parser::types::ParserContext,
        lean_types::lean::parser::types::ParserState,
    ) -> lean_types::lean::parser::types::ParserState,
) -> Obj {
    lean_obj::closure::Closure::from_fn(2, move |args| {
        let mut it = args.into_iter();
        let c = Value::from_obj(it.next().unwrap());
        let s = Value::from_obj(it.next().unwrap());
        f(c, s).into_obj()
    })
    .into_obj()
}

/// `p >> q` on `ParserFn`s (`andthenFn p q`).
pub fn andthen(p: Obj, q: Obj) -> Obj {
    lean_obj::closure::Closure::from_fn_with(vec![p, q], 2, |caps, args| {
        let mut it = args.into_iter();
        let c = Value::from_obj(it.next().unwrap());
        let s = Value::from_obj(it.next().unwrap());
        crate::parser::safe::entries::andthen_fn(caps[0].clone(), caps[1].clone(), c, s).into_obj()
    })
    .into_obj()
}

/// `categoryParserFn cat` as a `ParserFn` value.
pub fn category_parser_fn(cat: Name) -> Obj {
    lean_obj::closure::Closure::from_fn_with(vec![cat.into_obj()], 2, |caps, args| {
        let mut it = args.into_iter();
        let c = Value::from_obj(it.next().unwrap());
        let s = Value::from_obj(it.next().unwrap());
        crate::parser::safe::entries::category_parser_fn(Name::from_obj(caps[0].clone()), c, s)
            .into_obj()
    })
    .into_obj()
}

/// `whitespace >> categoryParserFn cat`.
pub fn whitespace_then_category(cat: Name) -> Obj {
    andthen(
        parser_fn(crate::parser::safe::entries::whitespace),
        category_parser_fn(cat),
    )
}

/// `parseStrLit p s` at `DocM`.
pub fn parse_str_lit(m: &mut DocM<'_>, p: Obj, s: &TSyntax) -> R<Syntax> {
    parsing::parse_str_lit(m, &p, s)
}

/// A `CodeSuggestion` of the role `role` with no arguments or details.
fn code_suggestion(role: &Name) -> Obj {
    use lean_types::lean::elab::doc_string::{CodeSuggestion, CodeSuggestionApi};
    CodeSuggestion::mk(role.clone(), LOption::none(), LOption::none()).into_obj()
}

names! {
    NAME_ROLE = "Lean.Doc.name";
    GIVEN_ROLE = "Lean.Doc.given";
    TACTIC_ROLE = "Lean.Doc.tactic";
    SYNTAX_CAT_ROLE = "Lean.Doc.syntaxCat";
    MODULE_ROLE = "Lean.Doc.module";
    TACTIC_CAT = "tactic";
}

/// `suggestName code`: `name` when the code is an identifier naming a constant or a local without
/// field accesses, else `given` for a one-component identifier.
pub fn suggest_name_r(m: &mut DocM<'_>, code: TSyntax) -> R<LArray<Obj>> {
    let p = parser_fn(crate::parser::safe::entries::ident_fn);
    let stx = parse_str_lit(m, p, &code)?;
    let mut suggestions = Vec::new();
    let resolved = lean_obj::except::try_catch(
        m,
        |m| {
            let stx = stx.clone();
            ds::lift(m, |t| {
                crate::meta::reserved_name_action::realize_global_const_no_overload(
                    t.inner_mut().inner_mut(),
                    stx,
                )
            })
            .map(|_| true)
        },
        |_, _| Ok(false),
    )?;
    if resolved {
        suggestions.push(code_suggestion(NAME_ROLE.get()));
    } else {
        let id = slean_init::core_data::init::prelude::syntax_get_id(&stx);
        let local = {
            let id = id.clone();
            ds::lift(m, |t| {
                crate::elab::term::term_elab_m::resolve_local_name(t, id)
            })?
        };
        if local.get().is_some_and(|p| p.snd().is_nil()) {
            suggestions.push(code_suggestion(NAME_ROLE.get()));
        } else if crate::data::data::name::components(id.clone()).len() == 1 {
            suggestions.push(code_suggestion(GIVEN_ROLE.get()));
        }
    }
    Ok(LArray::from_vec(suggestions))
}

/// `suggestTactic code`: `tactic` when the code names exactly one documented tactic or parses as a
/// tactic.
pub fn suggest_tactic_r(m: &mut DocM<'_>, code: TSyntax) -> R<LArray<Obj>> {
    use lean_types::lean::elab::tactic::doc::TacticDocApi;
    let as_string = get_string(&code);
    let as_name = slean_init::core_data::init::meta::defs::string_to_name(as_string.clone());
    let all = ds::lift(m, |t| {
        crate::tactic::elab::tactic::doc::exports::all_tactic_docs(t.inner_mut(), true)
    })?;
    let found = all
        .iter()
        .filter(|tac| {
            tac.user_name().as_str() == as_string.as_str() || *tac.internal_name() == as_name
        })
        .count();
    if found == 1 {
        return Ok(LArray::from_vec(vec![code_suggestion(TACTIC_ROLE.get())]));
    }
    let p = whitespace_then_category(TACTIC_CAT.get().clone());
    let parsed = lean_obj::except::try_catch(
        m,
        |m| parse_str_lit(m, p, &code).map(|_| true),
        |_, _| Ok(false),
    )?;
    Ok(if parsed {
        LArray::from_vec(vec![code_suggestion(TACTIC_ROLE.get())])
    } else {
        LArray::new()
    })
}

/// `suggestCat code`: `syntaxCat` when the code names a syntax category.
pub fn suggest_cat_r(m: &mut DocM<'_>, code: TSyntax) -> R<LArray<Obj>> {
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let env = ds::get_env(m);
    let parsers = crate::parser::safe::extension::ext_state(&env);
    let text = get_string(&code);
    let n = slean_init::core_data::init::meta::defs::string_to_name(text);
    Ok(if parsers.categories().contains(&n) {
        LArray::from_vec(vec![code_suggestion(SYNTAX_CAT_ROLE.get())])
    } else {
        LArray::new()
    })
}

/// `suggestModule code`: `module` when the code is the name of an imported module.
pub fn suggest_module_r(m: &mut DocM<'_>, code: TSyntax) -> R<LArray<Obj>> {
    let env = ds::get_env(m);
    let header = crate::env::environment::header(&env);
    let s = get_string(&code);
    Ok(
        if lean_types::compat::env_header_module_names(&header)
            .iter()
            .any(|n| ds::name_to_string(n).as_str() == s.as_str())
        {
            LArray::from_vec(vec![code_suggestion(MODULE_ROLE.get())])
        } else {
            LArray::new()
        },
    )
}

/// `introduceAntiquotes stx`: each antiquotation of the syntax added to the docstring's local
/// context as a variable of its syntax kind, with its term info.
pub fn introduce_antiquotes_r(m: &mut DocM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::init::prelude::SyntaxView;
    // `rewriteBottomUpM`: children first, then the node; `f` returns every node unchanged.
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            let args: Vec<Syntax> = args.iter().cloned().collect();
            for a in args.iter() {
                introduce_antiquotes_r(m, a)?;
            }
        }
        _ => {}
    }
    introduce_antiquotes_visit(m, stx)
}

/// The rewriting function of `introduceAntiquotes` on one syntax node.
fn introduce_antiquotes_visit(m: &mut DocM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::init::prelude::SyntaxView;
    use lean_types::lean::elab::doc_string::StateApi;
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        TSYNTAX = "Lean.TSyntax";
        SYNTAX_NODE_KIND = "Lean.SyntaxNodeKind";
    }
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        return Ok(());
    };
    if args.len() != 4 {
        return Ok(());
    }
    let NameView::Str { pre: k, str: last } = kind.view() else {
        return Ok(());
    };
    if last.as_str() != "antiquot" {
        return Ok(());
    }
    let name = args.iter().nth(2).unwrap().clone();
    let k = match k.view() {
        NameView::Str { pre: k2, str: s } if s.as_str() == "pseudo" => k2.clone(),
        _ => k.clone(),
    };
    let ty = {
        let k_expr = crate::data::vocab::to_expr::name_to_expr_aux(k);
        ds::lift(m, |t| {
            let kind_ty = Expr::r#const(SYNTAX_NODE_KIND.get().clone(), List::nil());
            let lst = crate::meta::app_builder::exports::mk_list_lit(
                t.inner_mut(),
                kind_ty,
                List::from_vec(vec![k_expr]),
            )?;
            crate::meta::app_builder::exports::mk_app_m(
                t.inner_mut(),
                TSYNTAX.get().clone(),
                LArray::from_vec(vec![lst]),
            )
        })?
    };
    let lctx = ds::get_state(m).lctx().clone();
    let fv = ds::lift(m, |t| {
        crate::doc::elab::doc_string::mk_fresh_fvar_id_term(t)
    })?;
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        lctx,
        fv.clone(),
        slean_init::core_data::init::prelude::syntax_get_id(&name),
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(0),
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    {
        let (name, lctx2, ty) = (name.clone(), lctx.clone(), ty.clone());
        ds::lift(m, |t| {
            crate::elab::term::term_elab_m::add_term_info_prime(
                t,
                name,
                Expr::fvar(fv),
                LOption::some(ty),
                LOption::some(lctx2),
                Name::anonymous(),
                true,
                false,
            )
        })?;
    }
    ds::modify_state(m, |st| st.with_lctx(lctx));
    Ok(())
}

/// `firstToken? stx`: the first identifier or atom with original source info.
pub fn first_token_q_r(stx: &Syntax) -> LOption<Syntax> {
    fn go(stx: &Syntax) -> Option<Syntax> {
        use lean_types::init::prelude::SyntaxView;
        match stx.view() {
            SyntaxView::Ident { info, .. } | SyntaxView::Atom { info, .. }
                if first_token_q_usable(info) =>
            {
                Some(stx.clone())
            }
            SyntaxView::Node { args, .. } => args.iter().find_map(go),
            _ => None,
        }
    }
    LOption::from_option(go(stx))
}

/// `firstToken?.usable info`: original source info.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.firstToken?.usable",
    boxed
)]
pub fn first_token_q_usable(info: &lean_types::init::prelude::SourceInfo) -> bool {
    use lean_types::init::prelude::SourceInfoView;
    matches!(info.view(), SourceInfoView::Original { .. })
}

/// `onlyIdent stx`: the syntax is an identifier wrapped in nodes whose other children are empty.
pub fn only_ident_r(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            let non_empty: Vec<&Syntax> = args.iter().filter(|a| !only_ident_is_empty(a)).collect();
            if non_empty.len() == 1 {
                only_ident_r(non_empty[0])
            } else {
                false
            }
        }
        SyntaxView::Ident { .. } => true,
        _ => false,
    }
}

/// `onlyIdent.isEmpty stx`: a node of empty nodes only.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.onlyIdent.isEmpty",
    boxed
)]
pub fn only_ident_is_empty(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().all(only_ident_is_empty),
        _ => false,
    }
}

/// `validateCat x`: the identifier names a syntax category; otherwise an error with a hint of
/// every category name.
pub fn validate_cat_r(m: &mut DocM<'_>, x: &TSyntax) -> R<bool> {
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let c = slean_init::core_data::init::prelude::syntax_get_id(x.raw());
    let env = ds::get_env(m);
    let parsers = crate::parser::safe::extension::ext_state(&env);
    if parsers.categories().contains(&c) {
        return Ok(true);
    }
    let mut all: Vec<LString> = parsers.categories().foldl(Vec::new(), |mut acc, k, _| {
        acc.push(ds::name_to_string(k));
        acc
    });
    ds::qsort(&mut all, &mut |a, b| a.as_str() < b.as_str());
    let suggs = all.into_iter().map(ds::hint_suggestion).collect();
    let r = x.raw().clone();
    let h = ds::lift(m, |t| {
        ds::message_hint(
            t,
            msg::of_str("Use a syntax category name:"),
            suggs,
            Some(r),
        )
    })?;
    ds::log_error_at(
        m,
        x.raw(),
        m!("Unknown syntax category `", msg::of_name(&c), "`", h),
    )?;
    Ok(false)
}

/// `syntaxCat xs`: the role's code element as the name of a syntax category.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.syntaxCat Lean.Doc.syntaxCat.getArgs",
    arity = "12",
    value = "Lean.Doc.syntaxCat.getArgs",
    decl = "Lean.Doc.syntaxCat",
    lean_src = "Lean/Elab/DocString/Builtin.lean:482"
)]
#[lean_obj::lean_export("Lean.Doc.syntaxCat", boxed)]
pub fn syntax_cat(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use lean_types::lean::elab::doc_string::builtin::{SyntaxCat, SyntaxCatApi};
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let p = parser_fn(|c, s| crate::parser::safe::entries::raw_ident_fn(true, c, s));
    let x = parse_str_lit(m, p, &s)?;
    let c_name = slean_init::core_data::init::prelude::syntax_get_id(&x);
    let text = ds::name_to_string(&c_name);
    if validate_cat_r(m, &TSyntax::mk(x))? {
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_SYNTAX_CAT.get();
        Ok(inline_custom(
            inst.data(),
            SyntaxCat::mk(c_name).into_obj(),
            vec![Inl::code(text)],
        ))
    } else {
        Ok(Inl::code(text))
    }
}

/// `syntax cat xs`: the role's code element parsed as syntax of the category, its antiquotations
/// introduced as variables.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.syntax Lean.Doc.syntax.getArgs",
    arity = "12",
    value = "Lean.Doc.syntax.getArgs",
    decl = "Lean.Doc.syntax",
    lean_src = "Lean/Elab/DocString/Builtin.lean:508"
)]
#[lean_obj::lean_export("Lean.Doc.syntax", boxed)]
pub fn syntax(m: &mut DocM<'_>, cat: TSyntax, xs: &Obj) -> R<Inl> {
    use lean_types::lean::elab::doc_string::builtin::{Syntax as DataSyntax, SyntaxApi as _};
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    if validate_cat_r(m, &cat)? {
        let cat = slean_init::core_data::init::prelude::syntax_get_id(cat.raw());
        let stx = parse_str_lit(m, category_parser_fn(cat.clone()), &s)?;
        introduce_antiquotes_r(m, &stx)?;
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_SYNTAX.get();
        Ok(inline_custom(
            inst.data(),
            DataSyntax::mk(cat, stx).into_obj(),
            vec![Inl::code(code)],
        ))
    } else {
        Ok(Inl::code(code))
    }
}

/// `suggestSyntax code`: `syntax` with each category, other than by a bare identifier, the code
/// parses in.
pub fn suggest_syntax_r(m: &mut DocM<'_>, code: TSyntax) -> R<LArray<Obj>> {
    use lean_types::lean::elab::doc_string::{CodeSuggestion, CodeSuggestionApi};
    use lean_types::lean::parser::extension::StateApi;
    use lean_types::lean::parser::types::ParserApi;
    use slean_rt::containers::PersistentHashMapExt;
    names! {
        SYNTAX_ROLE = "Lean.Doc.syntax";
    }
    let env = ds::get_env(m);
    let parsers = crate::parser::safe::extension::ext_state(&env);
    let cats: Vec<Name> = parsers.categories().foldl(Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    let mut candidates = Vec::new();
    for cat_name in cats {
        let p = crate::parser::safe::entries::category_parser(cat_name.clone(), Nat::small(0));
        let p = andthen(
            parser_fn(crate::parser::safe::entries::whitespace),
            p.r#fn().clone(),
        );
        let parsed = lean_obj::except::try_catch(
            m,
            |m| parse_str_lit(m, p, &code).map(Some),
            |_, _| Ok(None),
        )?;
        if let Some(stx) = parsed {
            if !only_ident_r(&stx) {
                candidates.push(cat_name);
            }
        }
    }
    Ok(LArray::from_vec(
        candidates
            .into_iter()
            .map(|cat| {
                CodeSuggestion::mk(
                    SYNTAX_ROLE.get().clone(),
                    LOption::some(ds::name_to_string(&cat)),
                    LOption::none(),
                )
                .into_obj()
            })
            .collect(),
    ))
}

/// `stx[i]`.
fn at(stx: &Syntax, i: usize) -> Syntax {
    ds::arg(stx, i)
}

/// The even-indexed arguments of a separated list's node (`getArgs.mapIdx Prod.mk |>.filterMap`).
fn even_args(stx: &Syntax) -> Vec<Syntax> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .enumerate()
        .filter(|(n, _)| n % 2 == 0)
        .map(|(_, s)| s.clone())
        .collect()
}

/// `outStrs.map Inline.code |>.toList |>.intersperse (Inline.text ", ") |>.toArray |> Inline.concat`.
fn codes_comma_separated(out: Vec<LString>) -> Inl {
    let mut v = Vec::new();
    for (i, s) in out.into_iter().enumerate() {
        if i > 0 {
            v.push(Inl::text(ls(", ")));
        }
        v.push(Inl::code(s));
    }
    Inl::concat(LArray::from_vec(v))
}

/// `Meta.mkFreshExprMVar type? (userName := userName)` at `DocM`.
fn fresh_expr_mvar(
    m: &mut DocM<'_>,
    ty: LOption<lean_types::lean::expr::Expr>,
    user_name: Name,
) -> R<lean_types::lean::expr::Expr> {
    ds::lift(m, |t| {
        crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            t.inner_mut(),
            ty,
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            user_name,
        )
    })
}

names! {
    GIVEN_DECL = "Lean.Doc.given";
    GIVEN_INSTANCE_DECL = "Lean.Doc.givenInstance";
    IDENT_KIND = "ident";
}

/// `given type typeIsMeta show xs`: the code element's comma-separated variables (`x`, `x : A`,
/// `x := e`) added to the docstring's local context, shown unless `show` is off.
pub fn given_r(
    m: &mut DocM<'_>,
    r#type: LOption<TSyntax>,
    type_is_meta: bool,
    show: bool,
    xs: &Obj,
) -> R<Inl> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::StateApi;
    use lean_types::lean::expr::{Expr, ExprApi};
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let stxs = parse_str_lit(m, parser_fn(contents::given_contents), &s)?;
    let stxs = even_args(&stxs);
    let mut lctx = ds::get_state(m).lctx().clone();
    for stx in stxs.iter() {
        let x = at(stx, 0);
        let ty: Option<Syntax> = {
            let ty_stx = at(&at(stx, 2), 1);
            if slean_init::core_data::init::prelude::syntax_is_missing(&ty_stx) {
                match r#type.get() {
                    Some(type_str) => {
                        let p = andthen(parser_fn(crate::parser::safe::entries::whitespace), {
                            use lean_types::lean::parser::types::ParserApi;
                            crate::parser::safe::entries::term_parser(Nat::small(0))
                                .r#fn()
                                .clone()
                        });
                        Some(parsing::parse_quoted_str_lit(m, &p, &type_str)?)
                    }
                    None => None,
                }
            } else {
                if let Some(s2) = r#type.get() {
                    ds::log_warning_at(
                        m,
                        s2.raw(),
                        msg::of_str("Ignoring `type` argument because a type was provided"),
                    )?;
                }
                Some(ty_stx)
            }
        };
        let x_id = slean_init::core_data::init::prelude::syntax_get_id(&x);
        let ty2 = match ty {
            Some(ty_stx) => {
                if type_is_meta {
                    if slean_init::core_data::init::prelude::syntax_get_kind(ty_stx.clone())
                        == *IDENT_KIND.get()
                    {
                        let xt = ty_stx.clone();
                        let xt_id = slean_init::core_data::init::prelude::syntax_get_id(&xt);
                        let u = ds::lift(m, |t| {
                            crate::meta::meta_basic::exports::mk_fresh_level_mvar(t.inner_mut())
                        })?;
                        let fv = ds::lift(m, |t| {
                            crate::doc::elab::doc_string::mk_fresh_fvar_id_term(t)
                        })?;
                        let uni = Expr::sort(u);
                        let tv = Expr::fvar(fv.clone());
                        let mv = fresh_expr_mvar(m, LOption::some(uni.clone()), xt_id.clone())?;
                        lctx = crate::data::vocab::local_context::mk_let_decl(
                            lctx,
                            fv,
                            xt_id,
                            uni.clone(),
                            mv,
                            false,
                            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                        );
                        let (lc, tv2, uni2) = (lctx.clone(), tv.clone(), uni.clone());
                        ds::lift(m, |t| {
                            crate::elab::term::term_elab_m::add_term_info_prime(
                                t,
                                xt,
                                tv2,
                                LOption::some(uni2),
                                LOption::some(lc),
                                Name::anonymous(),
                                true,
                                false,
                            )
                        })?;
                        tv
                    } else {
                        let msg = m!(
                            "Expected identifier because flag `typeIsMeta` is set, but got ",
                            msg::of_syntax(&ty_stx)
                        );
                        ds::log_error_at(m, &ty_stx, msg)?;
                        fresh_expr_mvar(m, LOption::none(), Name::anonymous())?
                    }
                } else {
                    let ty3 =
                        ds::lift(m, |t| crate::elab::term::term_elab_m::elab_type(t, ty_stx))?;
                    let (ty4, x2) = (ty3.clone(), x.clone());
                    let loc = m!("type of variable `", msg::of_name(&x_id), "`");
                    ds::lift(m, |t| {
                        ds::register_doc_m_var(t, GIVEN_DECL.get().clone(), ty4, x2, loc)
                    })?;
                    ty3
                }
            }
            None => {
                let mv = fresh_expr_mvar(m, LOption::none(), Name::anonymous())?;
                let (mv2, x2) = (mv.clone(), x.clone());
                let loc = m!("type of variable `", msg::of_name(&x_id), "`");
                ds::lift(m, |t| {
                    ds::register_doc_m_var(t, GIVEN_DECL.get().clone(), mv2, x2, loc)
                })?;
                mv
            }
        };
        let val = {
            let val_stx = at(&at(stx, 1), 1);
            if slean_init::core_data::init::prelude::syntax_is_missing(&val_stx) {
                None
            } else {
                let ty5 = ty2.clone();
                let v = ds::lift(m, |t| elab_extra_term(t, val_stx, LOption::some(ty5)))?;
                let (v2, x2) = (v.clone(), x.clone());
                let loc = m!("value of variable `", msg::of_name(&x_id), "`");
                ds::lift(m, |t| {
                    ds::register_doc_m_var(t, GIVEN_DECL.get().clone(), v2, x2, loc)
                })?;
                Some(v)
            }
        };
        let fv = ds::lift(m, |t| {
            crate::doc::elab::doc_string::mk_fresh_fvar_id_term(t)
        })?;
        lctx = match val {
            Some(v) => crate::data::vocab::local_context::mk_let_decl(
                lctx,
                fv.clone(),
                x_id.clone(),
                ty2.clone(),
                v,
                false,
                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
            ),
            None => crate::data::vocab::local_context::mk_local_decl(
                lctx,
                fv.clone(),
                x_id.clone(),
                ty2.clone(),
                lean_types::lean::expr::BinderInfo::from_repr(0),
                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
            ),
        };
        let (lc, ty6, x2) = (lctx.clone(), ty2.clone(), x.clone());
        ds::lift(m, |t| {
            crate::elab::term::term_elab_m::add_term_info_prime(
                t,
                x2,
                Expr::fvar(fv),
                LOption::some(ty6),
                LOption::some(lc),
                Name::anonymous(),
                true,
                false,
            )
        })?;
    }
    ds::modify_state(m, |st| st.with_lctx(lctx));
    if !show {
        return Ok(lean_obj::retype(
            crate::data::doc_string_types::inline_empty(),
        ));
    }
    let text = ds::get_file_map(m);
    let mut out = Vec::new();
    for stx in stxs.iter() {
        let Some((b, e)) = ds::get_range(&at(stx, 0)) else {
            return Ok(Inl::code(code));
        };
        match ds::get_range(&at(&at(stx, 2), 1)) {
            Some((b2, e2)) => {
                let a = ds::extract(text.source(), &b, &e);
                let t2 = ds::extract(text.source(), &b2, &e2);
                out.push(ls(&format!("{} : {}", a.as_str(), t2.as_str())));
            }
            None => out.push(ds::extract(text.source(), &b, &e)),
        }
    }
    Ok(codes_comma_separated(out))
}

/// `givenInstance show xs`: the code element's comma-separated instances (`T` or `x : T`) added to
/// the docstring's local context and local instances, shown unless `show` is off.
pub fn given_instance_r(m: &mut DocM<'_>, show: bool, xs: &Obj) -> R<Inl> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::StateApi;
    use lean_types::lean::expr::{Expr, ExprApi};
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    names! {
        INST = "inst";
    }
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let stxs = parse_str_lit(m, parser_fn(contents::given_instance_contents), &s)?;
    let stxs = even_args(&stxs);
    let st = ds::get_state(m);
    let mut lctx = st.lctx().clone();
    let mut local_instances = st.local_instances().clone();
    for stx in stxs.iter() {
        let name_colon_opt = at(&at(stx, 0), 0);
        let ty_stx = at(stx, 1);
        let ty2 = {
            let ty_stx = ty_stx.clone();
            ds::lift(m, |t| crate::elab::term::term_elab_m::elab_type(t, ty_stx))?
        };
        {
            let (ty3, r) = (ty2.clone(), ty_stx.clone());
            ds::lift(m, |t| {
                ds::register_doc_m_var(
                    t,
                    GIVEN_INSTANCE_DECL.get().clone(),
                    ty3,
                    r,
                    msg::of_str("instance type"),
                )
            })?;
        }
        let class_q = {
            let ty3 = ty2.clone();
            ds::lift(m, |t| {
                crate::meta::basic_misc::exports::is_class_q(t.inner_mut(), ty3)
            })?
        };
        let Some(class_name) = class_q.get().cloned() else {
            let msg = m!("Expected a type class, but got `", msg::of_expr(&ty2), "`");
            return ds::throw_error(m, msg);
        };
        let (user_name, has_user_name) =
            if slean_init::core_data::init::prelude::syntax_is_missing(&name_colon_opt) {
                let base = ds::name_append(INST.get(), &class_name);
                let n = ds::lift(m, |t| {
                    crate::env::core_m_ops::mk_fresh_user_name(t.inner_mut().inner_mut(), base)
                })?;
                (n, false)
            } else {
                (
                    slean_init::core_data::init::prelude::syntax_get_id(&name_colon_opt),
                    true,
                )
            };
        let fv = ds::lift(m, |t| {
            crate::doc::elab::doc_string::mk_fresh_fvar_id_term(t)
        })?;
        lctx = crate::data::vocab::local_context::mk_local_decl(
            lctx,
            fv.clone(),
            user_name,
            ty2.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(3),
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        );
        local_instances =
            local_instances.push(LocalInstance::mk(class_name, Expr::fvar(fv.clone())));
        if has_user_name {
            let (lc, ty3, x) = (lctx.clone(), ty2.clone(), at(&name_colon_opt, 0));
            ds::lift(m, |t| {
                crate::elab::term::term_elab_m::add_term_info_prime(
                    t,
                    x,
                    Expr::fvar(fv),
                    LOption::some(ty3),
                    LOption::some(lc),
                    Name::anonymous(),
                    true,
                    false,
                )
            })?;
        }
    }
    ds::modify_state(m, |st| {
        st.with_lctx(lctx).with_local_instances(local_instances)
    });
    if !show {
        return Ok(lean_obj::retype(
            crate::data::doc_string_types::inline_empty(),
        ));
    }
    let text = ds::get_file_map(m);
    let mut out = Vec::new();
    for stx in stxs.iter() {
        let name_colon_opt = at(&at(stx, 0), 0);
        let Some((b2, e2)) = ds::get_range(&at(stx, 1)) else {
            return Ok(Inl::code(code));
        };
        if slean_init::core_data::init::prelude::syntax_is_missing(&name_colon_opt) {
            out.push(ds::extract(text.source(), &b2, &e2));
        } else {
            let Some((b, e)) = ds::get_range(&at(&name_colon_opt, 0)) else {
                return Ok(Inl::code(code));
            };
            let a = ds::extract(text.source(), &b, &e);
            let t2 = ds::extract(text.source(), &b2, &e2);
            out.push(ls(&format!("{} : {}", a.as_str(), t2.as_str())));
        }
    }
    Ok(codes_comma_separated(out))
}

/// `lit xs`: the role's code element as literal code, with no suggestions.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.lit Lean.Doc.lit.getArgs",
    arity = "12",
    value = "Lean.Doc.lit.getArgs",
    decl = "Lean.Doc.lit",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1078"
)]
#[lean_obj::lean_export("Lean.Doc.lit", boxed)]
pub fn lit(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    Ok(Inl::code(get_string(&s)))
}

// ---------------------------------------------------------------------------------------------
// The port entries, with abi-gen's signatures.

type CodeSuggestions = LArray<lean_types::lean::elab::doc_string::CodeSuggestion>;

fn suggestions(v: LArray<Obj>) -> CodeSuggestions {
    LArray::from_vec(v.iter().map(|o| Value::from_obj(o.clone())).collect())
}

/// `checkNameExists`.
#[lean_obj::lean_export("Lean.Doc.checkNameExists", boxed)]
pub fn check_name_exists(core: &mut CoreM<'_>, d: &Obj) -> R<()> {
    check_name_exists_r(core, d.clone())
}
/// `name`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.name Lean.Doc.name.getArgs",
    arity = "12",
    value = "Lean.Doc.name.getArgs",
    decl = "Lean.Doc.name",
    lean_src = "Lean/Elab/DocString/Builtin.lean:168"
)]
#[lean_obj::lean_export("Lean.Doc.name", boxed)]
pub fn name(
    m: &mut DocM<'_>,
    full: LOption<TSyntax>,
    scope: lean_types::lean::elab::doc_string::builtin::scopes::DocScope,
    xs: &Obj,
) -> R<Inl> {
    name_r(m, full, scope.into_obj(), xs)
}
/// `similarNames`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.similarNames", boxed)]
pub fn similar_names(x: Name, xs: &LArray<Name>) -> LArray<Name> {
    similar_names_r(&x, xs)
}
/// `module`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.module Lean.Doc.module.getArgs",
    arity = "12",
    value = "Lean.Doc.module.getArgs",
    decl = "Lean.Doc.module",
    lean_src = "Lean/Elab/DocString/Builtin.lean:256"
)]
#[lean_obj::lean_export("Lean.Doc.module", boxed)]
pub fn module(m: &mut DocM<'_>, checked: u8, xs: &Obj) -> R<Inl> {
    module_r(m, checked != 0, xs)
}
/// `introduceAntiquotes`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.introduceAntiquotes",
    boxed
)]
pub fn introduce_antiquotes(m: &mut DocM<'_>, stx: Syntax) -> R<()> {
    introduce_antiquotes_r(m, &stx)
}
/// `firstToken?`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.firstToken?")]
pub fn first_token_q(stx: Syntax) -> LOption<Syntax> {
    first_token_q_r(&stx)
}
/// `onlyIdent`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.onlyIdent", boxed)]
pub fn only_ident(stx: Syntax) -> bool {
    only_ident_r(&stx)
}
/// `validateCat`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.validateCat", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn validate_cat(m: &mut DocM<'_>, x: TSyntax) -> R<bool> {
    validate_cat_r(m, &x)
}
/// `given`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.given Lean.Doc.given.getArgs",
    arity = "12",
    value = "Lean.Doc.given.getArgs",
    decl = "Lean.Doc.given",
    lean_src = "Lean/Elab/DocString/Builtin.lean:542"
)]
#[lean_obj::lean_export("Lean.Doc.given", boxed)]
pub fn given(
    m: &mut DocM<'_>,
    r#type: &LOption<TSyntax>,
    type_is_meta: u8,
    show: u8,
    xs: &Obj,
) -> R<Inl> {
    given_r(m, r#type.clone(), type_is_meta != 0, show != 0, xs)
}
/// `givenInstance`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.givenInstance Lean.Doc.givenInstance.getArgs",
    arity = "12",
    value = "Lean.Doc.givenInstance.getArgs",
    decl = "Lean.Doc.givenInstance",
    lean_src = "Lean/Elab/DocString/Builtin.lean:646"
)]
#[lean_obj::lean_export("Lean.Doc.givenInstance", boxed)]
pub fn given_instance(m: &mut DocM<'_>, show: u8, xs: &Obj) -> R<Inl> {
    given_instance_r(m, show != 0, xs)
}
/// `suggestName`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestName",
    arity = "11",
    decl = "Lean.Doc.suggestName",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1361"
)]
#[lean_obj::lean_export("Lean.Doc.suggestName", boxed)]
pub fn suggest_name(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    suggest_name_r(m, code.clone()).map(suggestions)
}
/// `suggestTactic`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestTactic",
    arity = "11",
    decl = "Lean.Doc.suggestTactic",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1437"
)]
#[lean_obj::lean_export("Lean.Doc.suggestTactic", boxed)]
pub fn suggest_tactic(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    suggest_tactic_r(m, code.clone()).map(suggestions)
}
/// `suggestCat`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestCat",
    arity = "11",
    decl = "Lean.Doc.suggestCat",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1517"
)]
#[lean_obj::lean_export("Lean.Doc.suggestCat", boxed, red_arg(x0 borrowed, x3 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn suggest_cat(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    suggest_cat_r(m, code.clone()).map(suggestions)
}
/// `suggestSyntax`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestSyntax",
    arity = "11",
    decl = "Lean.Doc.suggestSyntax",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1529"
)]
#[lean_obj::lean_export("Lean.Doc.suggestSyntax", boxed)]
pub fn suggest_syntax(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    suggest_syntax_r(m, code.clone()).map(suggestions)
}
/// `suggestModule`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestModule",
    arity = "11",
    decl = "Lean.Doc.suggestModule",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1550"
)]
#[lean_obj::lean_export("Lean.Doc.suggestModule", boxed, red_arg(x0 borrowed, x3 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn suggest_module(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    suggest_module_r(m, code.clone()).map(suggestions)
}

names! {
    CONV_CAT = "conv";
    CONV_ROLE = "Lean.Doc.conv";
}

/// `getConvTactic name`: the conv tactic kind the identifier in the string literal is a suffix of.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.getConvTactic", boxed)]
pub fn get_conv_tactic(m: &mut DocM<'_>, name: &TSyntax) -> R<Name> {
    use lean_types::lean::parser::basic::ParserCategoryApi;
    use lean_types::lean::parser::extension::StateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let stx = parse_str_lit(
        m,
        parser_fn(|c, s| crate::parser::safe::entries::raw_ident_fn(true, c, s)),
        name,
    )?;
    let name = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    let env = ds::get_env(m);
    let parser_state = crate::parser::safe::extension::ext_state(&env);
    let Some(convs) = parser_state.categories().find(CONV_CAT.get()).cloned() else {
        return ds::throw_error(m, msg::of_str("Couldn't find conv tactic list"));
    };
    let found: Vec<Name> = convs.kinds().foldl(Vec::new(), |mut acc, x, _| {
        if crate::data::data::name::is_suffix_of(&name, x) {
            acc.push(x.clone());
        }
        acc
    });
    match found.len() {
        0 => ds::throw_error(m, m!("Conv tactic not found: `", msg::of_name(&name), "`")),
        1 => Ok(found.into_iter().next().unwrap()),
        _ => {
            let opts = found
                .into_iter()
                .map(|n| crate::data::vocab::message_format::of_const_name_port(n, false))
                .collect();
            let list = crate::data::vocab::message::message_and_list(List::from_vec(opts));
            ds::throw_error(m, m!("Multiple matching conv tactics: ", list))
        }
    }
}

/// `conv xs`: the role's code element as a conv tactic kind or as conv syntax.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.conv Lean.Doc.conv.getArgs",
    arity = "12",
    value = "Lean.Doc.conv.getArgs",
    decl = "Lean.Doc.conv",
    lean_src = "Lean/Elab/DocString/Builtin.lean:384"
)]
#[lean_obj::lean_export("Lean.Doc.conv", boxed)]
pub fn conv(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use lean_types::lean::elab::doc_string::builtin::{ConvTactic, ConvTacticApi};
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let r = s.raw().clone();
    ds::with_ref(m, &r, |m| {
        let mut exns: Vec<Exception> = Vec::new();
        let first = lean_obj::except::try_catch(
            m,
            |m| {
                let t = get_conv_tactic(m, &s)?;
                crate::doc::elab::doc_string::add_const_info(
                    m,
                    |m| crate::doc::elab::doc_string::term(m),
                    s.raw().clone(),
                    t.clone(),
                    LOption::none(),
                )?;
                Ok(Ok(t))
            },
            |_, e: Exception| Ok(Err(e)),
        )?;
        match first {
            Ok(t) => {
                let inst = crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_CONV_TACTIC.get();
                return Ok(inline_custom(
                    inst.data(),
                    ConvTactic::mk(t).into_obj(),
                    vec![Inl::code(code)],
                ));
            }
            Err(e) => exns.push(e),
        }
        let second = lean_obj::except::try_catch(
            m,
            |m| {
                let p = whitespace_then_category(CONV_CAT.get().clone());
                let stx = parse_str_lit(m, p, &s)?;
                introduce_antiquotes_r(m, &stx)?;
                Ok(None)
            },
            |_, e: Exception| Ok(Some(e)),
        )?;
        match second {
            None => return Ok(Inl::code(code)),
            Some(e) => exns.push(e),
        }
        throw_or_nest(
            m,
            msg::of_str("Couldn't resolve conv tactic"),
            LArray::from_vec(exns),
        )
    })
}

/// `suggestConvTactic code`: `conv` when the code names a conv tactic or parses as one.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestConvTactic",
    arity = "11",
    decl = "Lean.Doc.suggestConvTactic",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1454"
)]
#[lean_obj::lean_export("Lean.Doc.suggestConvTactic", boxed)]
pub fn suggest_conv_tactic(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    let ok = lean_obj::except::try_catch(
        m,
        |m| get_conv_tactic(m, code).map(|_| true),
        |m, _| {
            lean_obj::except::try_catch(
                m,
                |m| {
                    let p = whitespace_then_category(CONV_CAT.get().clone());
                    parse_str_lit(m, p, code).map(|_| true)
                },
                |_, _| Ok(false),
            )
        },
    )?;
    Ok(if ok {
        suggestions(LArray::from_vec(vec![code_suggestion(CONV_ROLE.get())]))
    } else {
        LArray::new()
    })
}

/// `DocCode.push code str hl?`.
#[lean_obj::lean_export("Lean.Doc.DocCode.push")]
pub fn doc_code_push(
    code: lean_types::lean::elab::doc_string::builtin::DocCode,
    str: LString,
    hl_q: LOption<lean_types::lean::elab::doc_string::builtin::DocHighlight>,
) -> lean_types::lean::elab::doc_string::builtin::DocCode {
    use lean_types::lean::elab::doc_string::builtin::{DocCode, DocCodeApi};
    DocCode::mk(code.code().clone().push(Prod::new(str, hl_q)))
}

/// `output.withNl s`: `s` ending in a newline.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.output.withNl")]
pub fn output_with_nl(s: LString) -> LString {
    if s.as_str().ends_with('\n') {
        s
    } else {
        ls(&format!("{}\n", s.as_str()))
    }
}

names! {
    ATTRIBUTES_KIND = "Lean.Parser.Term.attributes";
    ATTR_SIMPLE_KIND = "Lean.Parser.Attr.simple";
}

/// `attr xs`: the role's code element as `@[...]` attributes or as one attribute, each simple
/// attribute's name checked.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.attr Lean.Doc.attr.getArgs",
    arity = "12",
    value = "Lean.Doc.attr.getArgs",
    decl = "Lean.Doc.attr",
    lean_src = "Lean/Elab/DocString/Builtin.lean:408"
)]
#[lean_obj::lean_export("Lean.Doc.attr", boxed)]
pub fn attr(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use lean_types::lean::elab::doc_string::builtin::{
        Attribute, AttributeApi, Attributes, AttributesApi,
    };
    use lean_types::lean::parser::types::ParserApi;
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let r = s.raw().clone();
    ds::with_ref(m, &r, |m| {
        let mut exns: Vec<Exception> = Vec::new();
        let first = lean_obj::except::try_catch(
            m,
            |m| {
                let p = (*crate::lean_globals::lean::parser::term::ATTRIBUTES.get())
                    .r#fn()
                    .clone();
                let stx = parse_str_lit(m, p, &s)?;
                if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                    stx.clone(),
                    ATTRIBUTES_KIND.get(),
                ) {
                    return ds::throw_error(m, msg::of_str("Not `@[attribute]` syntax"));
                }
                for a in even_args(&at(&stx, 1)).iter() {
                    attr_validate_attr(m, at(a, 1))?;
                }
                Ok(Ok(stx))
            },
            |_, e: Exception| Ok(Err(e)),
        )?;
        match first {
            Ok(stx) => {
                let inst =
                    crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_ATTRIBUTES
                        .get();
                return Ok(inline_custom(
                    inst.data(),
                    Attributes::mk(stx).into_obj(),
                    vec![Inl::code(code)],
                ));
            }
            Err(e) => exns.push(e),
        }
        let second = lean_obj::except::try_catch(
            m,
            |m| {
                let p = crate::grammar::attr::attr_parser(Nat::small(0))
                    .r#fn()
                    .clone();
                let stx = parse_str_lit(m, p, &s)?;
                attr_validate_attr(m, stx.clone())?;
                Ok(Ok(stx))
            },
            |_, e: Exception| Ok(Err(e)),
        )?;
        match second {
            Ok(stx) => {
                let inst =
                    crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_ATTRIBUTE
                        .get();
                return Ok(inline_custom(
                    inst.data(),
                    Attribute::mk(stx).into_obj(),
                    vec![Inl::code(code)],
                ));
            }
            Err(e) => exns.push(e),
        }
        throw_or_nest(
            m,
            msg::of_str("Couldn't parse attributes"),
            LArray::from_vec(exns),
        )
    })
}

/// `attr.validateAttr stx`: an error, with a hint of the nearest attribute names, for a simple
/// attribute that does not exist.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.attr.validateAttr", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn attr_validate_attr(m: &mut DocM<'_>, stx: Syntax) -> R<()> {
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()) != *ATTR_SIMPLE_KIND.get()
    {
        return Ok(());
    }
    let attr_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(&at(&stx, 0)),
    );
    let env = ds::get_env(m);
    if crate::env::attributes::is_attribute(env.clone(), &attr_name) {
        return Ok(());
    }
    let name_str = ds::name_to_string(&attr_name);
    let threshold = std::cmp::max(2, name_str.as_str().chars().count() / 3);
    let mut attrs: Vec<(LString, Nat)> = crate::env::attributes::get_attribute_names(env)
        .iter()
        .filter_map(|x| {
            let x = ds::name_to_string(x);
            crate::data::data::edit_distance::levenshtein(&x, &name_str, &Nat::small(threshold))
                .get()
                .map(|d| (x, d.clone()))
        })
        .collect();
    ds::qsort(&mut attrs, &mut |a, b| a.1 < b.1);
    let attrs: Vec<LString> = attrs.into_iter().map(|(x, _)| x).collect();
    let hint = if attrs.is_empty() {
        msg::of_str("")
    } else {
        let suggs = attrs.into_iter().map(ds::hint_suggestion).collect();
        let r = stx.clone();
        ds::lift(m, |t| {
            ds::message_hint(t, msg::of_str("Use a known attribute:"), suggs, Some(r))
        })?
    };
    ds::log_error_at(
        m,
        &stx,
        m!("Unknown attribute `", msg::of_name(&attr_name), "`", hint),
    )
}

/// `optionNameAndVal stx`: a `set_option` syntax's option name and value.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.optionNameAndVal",
    boxed
)]
pub fn option_name_and_val(
    m: &mut DocM<'_>,
    stx: &Syntax,
) -> R<Prod<TSyntax, lean_types::lean::data::kv_map::DataValue>> {
    use lean_types::init::prelude::SyntaxView;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    let id = at(stx, 1);
    let val = at(stx, 3);
    let is_atom =
        |v: &Syntax, s: &str| matches!(v.view(), SyntaxView::Atom { val, .. } if val.as_str() == s);
    let dv = if let Some(s) =
        slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&val).get()
    {
        DataValue::of_string(s.clone())
    } else if let Some(n) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&val).get()
    {
        DataValue::of_nat(n.clone())
    } else if is_atom(&val, "true") {
        DataValue::of_bool(true)
    } else if is_atom(&val, "false") {
        DataValue::of_bool(false)
    } else {
        let msg = m!(
            "Invalid option value. Expected a string, a number, `true`, or `false`,but got ",
            msg::of_syntax(&val),
            "."
        );
        return ds::throw_error_at(m, &val, msg);
    };
    Ok(Prod::new(TSyntax::mk(id), dv))
}

type Blk = lean_types::lean::doc_string::types::Block<
    ElabInline,
    lean_types::lean::doc_string::extension::ElabBlock,
>;

fn block_empty() -> Blk {
    lean_obj::retype(crate::data::doc_string_types::block_empty())
}

/// `getOptionDecl optionName` lifted into `DocM`: an I/O error becomes an error at the current
/// reference.
fn get_option_decl(m: &mut DocM<'_>, name: Name) -> R<lean_types::lean::data::options::OptionDecl> {
    use lean_types::lean::exception::ExceptionApi;
    let env = ds::get_env(m);
    match crate::data::data::options::option_decl(Some(&env), name) {
        Ok(d) => Ok(d),
        Err(e) => {
            let r = ds::get_ref(m);
            let s = slean_init::system::init::system::io_error::to_string(e);
            Err(Exception::error(r, msg::of_text_string(s)))
        }
    }
}

/// `open n scoped only`: the namespaces opened (or only their scoped extensions activated, or only
/// the given names brought into scope) for the rest of the docstring.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocCommand",
    names = "Lean.Doc.open Lean.Doc.open.getArgs",
    arity = "11",
    value = "Lean.Doc.open.getArgs",
    decl = "Lean.Doc.open",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1307"
)]
#[lean_obj::lean_export("Lean.Doc.open", boxed)]
pub fn open(m: &mut DocM<'_>, n: TSyntax, scoped: u8, only: &Obj) -> R<Blk> {
    let only = LArray::<TSyntax>::cast_ref(only);
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclApi};
    use lean_types::lean::elab::doc_string::StateApi;
    let scoped = scoped != 0;
    let nss = crate::env::resolve_name::direct::resolve_namespace(
        crate::doc::elab::doc_string::term(m),
        n.raw(),
        &mut crate::elab::log::term_add_error_message_context,
    )?;
    if only.is_empty() {
        for ns in nss.iter() {
            if !scoped {
                let d = OpenDecl::simple(ns.clone(), List::nil());
                ds::modify_state(m, |st| {
                    let decls = List::cons(d, st.open_decls().clone());
                    st.with_open_decls(decls)
                });
            }
            activate_scoped(m, &ns);
        }
    } else {
        if scoped {
            return ds::throw_error(
                m,
                msg::of_str("`scoped` and `only` cannot be used together"),
            );
        }
        for id_stx in only.iter() {
            let decl_name = crate::doc::term_ops::resolve_name_using_namespaces_core(
                crate::doc::elab::doc_string::term(m),
                nss.clone(),
                id_stx.raw().clone(),
            )?;
            let d = OpenDecl::explicit(
                slean_init::core_data::init::prelude::syntax_get_id(id_stx.raw()),
                decl_name.clone(),
            );
            ds::modify_state(m, |st| {
                let decls = List::cons(d, st.open_decls().clone());
                st.with_open_decls(decls)
            });
            if ds::term(m).get_info_state().enabled() {
                crate::doc::elab::doc_string::add_const_info(
                    m,
                    |m| crate::doc::elab::doc_string::term(m),
                    id_stx.raw().clone(),
                    decl_name,
                    LOption::none(),
                )?;
            }
        }
    }
    Ok(block_empty())
}

/// `set_option option value`: the option set for the rest of the docstring.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocCommand",
    names = "Lean.Doc.set_option Lean.Doc.set_option.getArgs",
    arity = "11",
    value = "Lean.Doc.set_option.getArgs",
    decl = "Lean.Doc.set_option",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1330"
)]
#[lean_obj::lean_export("Lean.Doc.set_option", boxed)]
pub fn set_option(
    m: &mut DocM<'_>,
    option: TSyntax,
    value: lean_types::lean::data::kv_map::DataValue,
) -> R<Blk> {
    use lean_types::lean::data::options::OptionDeclApi;
    use lean_types::lean::elab::doc_string::StateApi;
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi, Info, InfoApi, OptionInfo, OptionInfoApi,
    };
    crate::doc::elab::doc_string::add_completion_info(
        m,
        CompletionInfo::option(option.raw().clone()),
    )?;
    let option_name = slean_init::core_data::init::prelude::syntax_get_id(option.raw());
    let r = option.raw().clone();
    let decl = {
        let n = option_name.clone();
        ds::with_ref(m, &r, |m| get_option_decl(m, n))?
    };
    ds::push_info_leaf(
        m,
        Info::of_option_info(OptionInfo::mk(
            option.raw().clone(),
            option_name.clone(),
            decl.decl_name().clone(),
        )),
    );
    validate_option_value(m, option_name.clone(), &decl, value.clone())?;
    let o = ds::get_options(m);
    // `o.set optionName value` at `DataValue` (`toDataValue` is the identity): `o.insert`.
    let o2 = crate::data::data::options::insert(o, option_name, value);
    ds::modify_state(m, |st| st.with_options(o2));
    Ok(block_empty())
}

names! {
    ATTR_ROLE = "Lean.Doc.attr";
    OPTION_ROLE = "Lean.Doc.option";
}

/// `manual domain name content`: a link to the language reference's entry `name` in `domain`.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.manual Lean.Doc.manual.getArgs",
    arity = "12",
    value = "Lean.Doc.manual.getArgs",
    decl = "Lean.Doc.manual",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1346"
)]
#[lean_obj::lean_export("Lean.Doc.manual", boxed)]
pub fn manual(m: &mut DocM<'_>, domain: TSyntax, name: &LString, content: Obj) -> R<Inl> {
    let content = LArray::<TSyntax>::from_obj(content);
    let dom_str = ds::name_to_string(&slean_init::core_data::init::prelude::syntax_get_id(
        domain.raw(),
    ));
    let domains = crate::lean_globals::lean::doc_string::links::MANUAL_DOMAINS.get();
    if !domains.iter().any(|d| d.as_str() == dom_str.as_str()) {
        let suggs = domains.iter().cloned().map(ds::hint_suggestion).collect();
        let r = domain.raw().clone();
        let h = ds::lift(m, |t| {
            ds::message_hint(
                t,
                msg::of_text_string(ls("Use one of the valid documentation domains:")),
                suggs,
                Some(r),
            )
        })?;
        return ds::throw_error_at(m, domain.raw(), m!("Invalid documentation domain.", h));
    }
    match crate::parser::safe::links::entries::manual_link(&dom_str, name).view() {
        lean_types::init::prelude::ExceptView::Ok { a0: url } => {
            let url = url.clone();
            let mut v = Vec::new();
            for x in content.iter() {
                v.push(ds::elab_inline(m, x.clone())?);
            }
            Ok(Inl::link(LArray::from_vec(v), url))
        }
        lean_types::init::prelude::ExceptView::Error { a0: e } => {
            let e = e.clone();
            ds::throw_error(m, msg::of_str(e.as_str()))
        }
        lean_types::init::prelude::ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `suggestGiven code`: `given` for the code `given` parses with a type or a value.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestGiven",
    arity = "11",
    decl = "Lean.Doc.suggestGiven",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1379"
)]
#[lean_obj::lean_export("Lean.Doc.suggestGiven", boxed)]
pub fn suggest_given(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    let stx = parse_str_lit(m, parser_fn(contents::given_contents), code)?;
    if slean_init::core_data::init::prelude::syntax_is_missing(&at(&at(&stx, 1), 1))
        && slean_init::core_data::init::prelude::syntax_is_missing(&at(&at(&stx, 2), 1))
    {
        Ok(LArray::new())
    } else {
        Ok(suggestions(LArray::from_vec(vec![code_suggestion(
            GIVEN_ROLE.get(),
        )])))
    }
}

/// `suggestAttr code`: `attr` for `@[...]` attributes, or for one attribute that exists.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestAttr",
    arity = "11",
    decl = "Lean.Doc.suggestAttr",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1472"
)]
#[lean_obj::lean_export("Lean.Doc.suggestAttr", boxed)]
pub fn suggest_attr(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    use lean_types::lean::parser::types::ParserApi;
    let yes = || suggestions(LArray::from_vec(vec![code_suggestion(ATTR_ROLE.get())]));
    // `Some(r)`: the function returns `r`; `None`: the attempt failed.
    let first = lean_obj::except::try_catch(
        m,
        |m| {
            let p = (*crate::lean_globals::lean::parser::term::ATTRIBUTES.get())
                .r#fn()
                .clone();
            let stx = parse_str_lit(m, p, code)?;
            Ok(Some(
                slean_init::core_data::init::prelude::syntax_is_of_kind(stx, ATTRIBUTES_KIND.get()),
            ))
        },
        |_, _| Ok(None),
    )?;
    match first {
        Some(true) => return Ok(yes()),
        Some(false) => return Ok(LArray::new()),
        None => {}
    }
    let second = lean_obj::except::try_catch(
        m,
        |m| {
            let p = crate::grammar::attr::attr_parser(Nat::small(0))
                .r#fn()
                .clone();
            let stx = parse_str_lit(m, p, code)?;
            if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
                == *ATTR_SIMPLE_KIND.get()
            {
                let attr_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &slean_init::core_data::init::prelude::syntax_get_id(&at(&stx, 0)),
                );
                let env = ds::get_env(m);
                Ok(Some(crate::env::attributes::is_attribute(env, &attr_name)))
            } else {
                Ok(Some(true))
            }
        },
        |_, _| Ok(None),
    )?;
    Ok(match second {
        Some(true) => yes(),
        _ => LArray::new(),
    })
}

/// `suggestOption code`: `option` for `set_option` syntax or the name of an option.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestOption",
    arity = "11",
    decl = "Lean.Doc.suggestOption",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1498"
)]
#[lean_obj::lean_export("Lean.Doc.suggestOption", boxed)]
pub fn suggest_option(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    use lean_types::lean::parser::types::ParserApi;
    let ok = lean_obj::except::try_catch(
        m,
        |m| {
            let p = (*crate::lean_globals::lean::parser::command::COMMAND_SET_OPTION.get())
                .r#fn()
                .clone();
            parse_str_lit(m, p, code).map(|_| true)
        },
        |m, _| {
            lean_obj::except::try_catch(
                m,
                |m| {
                    let p =
                        parser_fn(|c, s| crate::parser::safe::entries::raw_ident_fn(true, c, s));
                    let stx = parse_str_lit(m, p, code)?;
                    let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                        &slean_init::core_data::init::prelude::syntax_get_id(&stx),
                    );
                    get_option_decl(m, name).map(|_| true)
                },
                |_, _| Ok(false),
            )
        },
    )?;
    Ok(if ok {
        suggestions(LArray::from_vec(vec![code_suggestion(OPTION_ROLE.get())]))
    } else {
        LArray::new()
    })
}

/// `withoutErrToSorry x` at `TermElabM`.
pub fn without_err_to_sorry<T>(t: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    let ctx = t.ctx().clone().with_err_to_sorry(false);
    t.with_ctx(&ctx, |t| x(t))
}

names! {
    TACTIC_CAT2 = "tactic";
    LEAN_ROLE = "Lean.Doc.lean";
    LEAN_TERM_BLOCK = "Lean.Doc.leanTerm";
}

/// `tactic checked xs`: the role's code element as the name of exactly one tactic, else as tactic
/// syntax.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.tactic Lean.Doc.tactic.getArgs",
    arity = "12",
    value = "Lean.Doc.tactic.getArgs",
    decl = "Lean.Doc.tactic",
    lean_src = "Lean/Elab/DocString/Builtin.lean:319"
)]
#[lean_obj::lean_export("Lean.Doc.tactic", boxed)]
pub fn tactic(m: &mut DocM<'_>, checked: u8, xs: &Obj) -> R<Inl> {
    use lean_types::lean::elab::doc_string::builtin::{Tactic, TacticApi};
    use lean_types::lean::elab::tactic::doc::{TacticDoc, TacticDocApi};
    use lean_types::lean::exception::ExceptionApi;
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    if checked == 0 {
        return Ok(Inl::code(code));
    }
    let r = s.raw().clone();
    ds::with_ref(m, &r, |m| {
        let as_string = code.clone();
        let as_name = slean_init::core_data::init::meta::defs::string_to_name(as_string.clone());
        let all = ds::lift(m, |t| {
            crate::tactic::elab::tactic::doc::exports::all_tactic_docs(t.inner_mut(), true)
        })?;
        let found: Vec<TacticDoc> = all
            .iter()
            .filter(|tac| {
                tac.user_name().as_str() == as_string.as_str() || *tac.internal_name() == as_name
            })
            .cloned()
            .collect();
        let mut exns: Vec<Exception> = Vec::new();
        if found.is_empty() {
            let msg = m!("Tactic `", msg::of_str(as_string.as_str()), "` not found");
            let msg = ds::lift(m, |t| {
                use crate::core::rt::trace::TraceM as _;
                t.inner_mut().add_message_context(msg)
            })?;
            exns.push(Exception::error(s.raw().clone(), msg));
        } else if found.len() > 1 {
            let names = found
                .iter()
                .map(|t| {
                    crate::data::vocab::message_format::of_const_name_port(
                        t.internal_name().clone(),
                        false,
                    )
                })
                .collect();
            let list = crate::data::vocab::message::message_and_list(List::from_vec(names));
            let msg = m!(
                "Tactic name `",
                msg::of_str(as_string.as_str()),
                "` matches ",
                list
            );
            let msg = ds::lift(m, |t| {
                use crate::core::rt::trace::TraceM as _;
                t.inner_mut().add_message_context(msg)
            })?;
            exns.push(Exception::error(s.raw().clone(), msg));
        } else {
            let found = found[0].internal_name().clone();
            crate::doc::elab::doc_string::add_const_info(
                m,
                |m| crate::doc::elab::doc_string::term(m),
                s.raw().clone(),
                found.clone(),
                LOption::none(),
            )?;
            let inst =
                crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_TACTIC.get();
            return Ok(inline_custom(
                inst.data(),
                Tactic::mk(found).into_obj(),
                vec![Inl::code(code)],
            ));
        }
        let parsed = lean_obj::except::try_catch(
            m,
            |m| {
                let p = whitespace_then_category(TACTIC_CAT2.get().clone());
                let stx = parse_str_lit(m, p, &s)?;
                introduce_antiquotes_r(m, &stx)?;
                Ok(None)
            },
            |_, e: Exception| Ok(Some(e)),
        )?;
        match parsed {
            None => return Ok(Inl::code(code)),
            Some(e) => exns.push(e),
        }
        if exns.len() == 1 {
            Err(exns.pop().unwrap())
        } else {
            crate::doc::log::throw_error_with_nested_errors(
                m,
                msg::of_str("Couldn't resolve tactic"),
                &LArray::from_vec(exns),
            )
        }
    })
}

/// The type of a `leanTermContents` syntax (`stx[1][1]`) elaborated without error recovery, or
/// none without a type.
fn lean_term_type(m: &mut DocM<'_>, stx: &Syntax) -> R<LOption<lean_types::lean::expr::Expr>> {
    let ty_stx = at(&at(stx, 1), 1);
    ds::lift(m, |t| {
        without_err_to_sorry(t, |t| {
            if slean_init::core_data::init::prelude::syntax_is_missing(&ty_stx) {
                Ok(LOption::none())
            } else {
                crate::elab::term::term_elab_m::elab_type(t, ty_stx).map(LOption::some)
            }
        })
    })
}

/// `suggestLean code`: `lean` for a term that parses (an identifier only when it elaborates).
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeSuggestion",
    names = "Lean.Doc.suggestLean",
    arity = "11",
    decl = "Lean.Doc.suggestLean",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1389"
)]
#[lean_obj::lean_export("Lean.Doc.suggestLean", boxed)]
pub fn suggest_lean(m: &mut DocM<'_>, code: &TSyntax) -> R<CodeSuggestions> {
    let ok = lean_obj::except::try_catch(
        m,
        |m| {
            let stx = parse_str_lit(m, term_contents_parser(), code)?;
            if only_ident_r(&stx) {
                let ty_q = lean_term_type(m, &stx)?;
                let tm = at(&stx, 0);
                ds::lift(m, |t| {
                    without_err_to_sorry(t, |t| elab_extra_term(t, tm, ty_q))
                })?;
            }
            Ok(true)
        },
        |_, _| Ok(false),
    )?;
    Ok(if ok {
        suggestions(LArray::from_vec(vec![code_suggestion(LEAN_ROLE.get())]))
    } else {
        LArray::new()
    })
}

/// A `CodeBlockSuggestion` of the code block `name` with no arguments or details.
fn code_block_suggestion(name: &Name) -> lean_types::lean::elab::doc_string::CodeBlockSuggestion {
    use lean_types::lean::elab::doc_string::{CodeBlockSuggestion, CodeBlockSuggestionApi};
    CodeBlockSuggestion::mk(name.clone(), LOption::none(), LOption::none())
}

/// `suggestLeanTermBlock code`: `leanTerm` for a term that parses (an identifier only when it
/// elaborates).
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeBlockSuggestion",
    names = "Lean.Doc.suggestLeanTermBlock",
    arity = "11",
    decl = "Lean.Doc.suggestLeanTermBlock",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1408"
)]
#[lean_obj::lean_export("Lean.Doc.suggestLeanTermBlock", boxed)]
pub fn suggest_lean_term_block(
    m: &mut DocM<'_>,
    code: &TSyntax,
) -> R<LArray<lean_types::lean::elab::doc_string::CodeBlockSuggestion>> {
    let ok = lean_obj::except::try_catch(
        m,
        |m| {
            let stx = parse_str_lit(m, term_contents_parser(), code)?;
            if only_ident_r(&stx) {
                let ty_q = lean_term_type(m, &stx)?;
                let tm = at(&stx, 0);
                ds::lift(m, |t| {
                    without_err_to_sorry(t, |t| elab_extra_term(t, tm, ty_q))
                })?;
            }
            Ok(true)
        },
        |_, _| Ok(false),
    )?;
    Ok(if ok {
        LArray::from_vec(vec![code_block_suggestion(LEAN_TERM_BLOCK.get())])
    } else {
        LArray::new()
    })
}

/// `suggestLeanBlock code`: `lean` for code that parses as commands.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinCodeBlockSuggestion",
    names = "Lean.Doc.suggestLeanBlock",
    arity = "11",
    decl = "Lean.Doc.suggestLeanBlock",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1426"
)]
#[lean_obj::lean_export("Lean.Doc.suggestLeanBlock", boxed)]
pub fn suggest_lean_block(
    m: &mut DocM<'_>,
    code: &TSyntax,
) -> R<LArray<lean_types::lean::elab::doc_string::CodeBlockSuggestion>> {
    use lean_types::lean::parser::types::ParserApi;
    let cmd = crate::parser::safe::extension::wrap_entries::command_parser(Nat::small(0))
        .r#fn()
        .clone();
    let many1 = lean_obj::closure::Closure::from_fn_with(vec![cmd], 2, |caps, args| {
        let mut it = args.into_iter();
        let c = Value::from_obj(it.next().unwrap());
        let s = Value::from_obj(it.next().unwrap());
        crate::parser::safe::entries::many1_fn(caps[0].clone(), c, s).into_obj()
    })
    .into_obj();
    let p = andthen(parser_fn(crate::parser::safe::entries::whitespace), many1);
    let ok = lean_obj::except::try_catch(
        m,
        |m| parse_str_lit(m, p, code).map(|_| true),
        |_, _| Ok(false),
    )?;
    Ok(if ok {
        LArray::from_vec(vec![code_block_suggestion(LEAN_ROLE.get())])
    } else {
        LArray::new()
    })
}

type Trees = lean_types::lean::data::persistent_array::PersistentArray<
    lean_types::lean::elab::info_tree::types::InfoTree,
>;

/// `CommandContextInfo.save` at `DocM`: the docstring's options and open declarations.
fn command_context_info_save(
    m: &mut DocM<'_>,
) -> lean_types::lean::elab::info_tree::types::CommandContextInfo {
    use lean_types::lean::elab::doc_string::StateApi;
    use lean_types::lean::elab::info_tree::types::{CommandContextInfo, CommandContextInfoApi};
    let options = ds::get_options(m);
    let open_decls = ds::get_state(m).open_decls().clone();
    let t = ds::term(m);
    let core = t.inner().inner();
    let env = core.get_state().env().clone();
    let ngen = core.get_state().ngen().clone();
    let file_map = core.ctx().to_cold().file_map().clone();
    let curr_namespace = core.ctx().to_cold().curr_namespace().clone();
    let mctx = t.inner().get_state().mctx().clone();
    CommandContextInfo::mk(
        env,
        LOption::none(),
        file_map,
        mctx,
        options,
        curr_namespace,
        open_decls,
        ngen,
    )
}

/// `withSaveInfoContext x` at `DocM`: the trees `x` adds wrapped in the command context.
pub fn with_save_info_context<T>(m: &mut DocM<'_>, x: impl FnOnce(&mut DocM<'_>) -> R<T>) -> R<T> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::{
        InfoTree, InfoTreeApi, PartialContextInfo, PartialContextInfoApi,
    };
    if !ds::term(m).get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = crate::elab::info_tree::main::get_reset_info_trees(ds::term(m));
    let r = x(m);
    let st = ds::term(m).get_info_state();
    let mut trees: Vec<InfoTree> = Vec::new();
    for tree in crate::data::data::persistent_array::to_array(st.trees()).iter() {
        let tree = crate::elab::info_tree::basic::substitute(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(tree.clone())),
            st.assignment(),
        );
        let ctx = command_context_info_save(m);
        trees.push(InfoTree::context(
            PartialContextInfo::command_ctx(ctx),
            tree,
        ));
    }
    let mut all = trees_saved;
    for t in trees {
        all = crate::data::data::persistent_array::push(all, t);
    }
    ds::term(m).modify_info_state(|s| s.with_trees(all));
    r
}

/// `withHighlightingInfoTrees act`: `act`'s result with the info trees it produced; the
/// document's trees are restored, and `act`'s added only when they were enabled.
pub fn with_highlighting_info_trees<T>(
    m: &mut DocM<'_>,
    act: impl FnOnce(&mut DocM<'_>) -> R<T>,
) -> R<(T, Trees)> {
    use crate::elab::info_tree::main::InfoTreeM;
    let enabled = ds::term(m).get_info_state().enabled();
    let outer = crate::elab::info_tree::main::get_reset_info_trees(ds::term(m));
    let a = ds::with_enable_info_tree(m, true, |m| with_save_info_context(m, act))?;
    let trees = ds::term(m).get_info_state().trees().clone();
    let new_trees = if enabled {
        let mut all = outer;
        for t in crate::data::data::persistent_array::to_array(&trees).iter() {
            all = ::lean_obj::retype(crate::data::data::persistent_array::push(all, t.clone()));
        }
        all
    } else {
        outer
    };
    ds::term(m).modify_info_state(|s| s.with_trees(new_trees));
    Ok((a, trees))
}

/// `withHighlightingInfoTrees act`, the port entry: `act` a `DocM α` closure.
#[lean_obj::lean_export("Lean.Doc.withHighlightingInfoTrees", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_highlighting_info_trees_entry(m: &mut DocM<'_>, act: Obj) -> R<Prod<Obj, Trees>> {
    let (a, trees) = with_highlighting_info_trees(m, |m| {
        lean_obj::closure::Closure::from_obj(act)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })?;
    Ok(Prod::new(a, trees))
}

/// `Block.other (.custom (.mk val)) content`.
fn block_custom(type_name: &Obj, val: Obj, content: Vec<Blk>) -> Blk {
    use lean_types::lean::doc_string::extension::{ElabBlock, ElabBlockApi};
    let dynamic = ds::dynamic_mk(type_name, val);
    Blk::other(ElabBlock::custom(dynamic), LArray::from_vec(content))
}

/// A `Data.LeanTerm` of the highlighted syntax.
fn lean_term_data(m: &mut DocM<'_>, trees: Trees, stx: Syntax) -> R<Obj> {
    use lean_types::lean::elab::doc_string::builtin::{LeanTerm, LeanTermApi};
    let code = highlight::highlight_syntax(m, trees, stx)?;
    Ok(LeanTerm::mk(code).into_obj())
}

/// `leanRole type xs`: the role's code element elaborated as a term (at the type after a colon or
/// the `type` argument), highlighted when it produced info.
#[lean_obj::lean_export("Lean.Doc.leanRole", boxed)]
pub fn lean_role(m: &mut DocM<'_>, r#type: LOption<TSyntax>, xs: &Obj) -> R<Inl> {
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let stx = parse_str_lit(m, term_contents_parser(), &s)?;
    let (_, trees) = with_highlighting_info_trees(m, |m| {
        let ty_stx = at(&at(&stx, 1), 1);
        let ty_q = if slean_init::core_data::init::prelude::syntax_is_missing(&ty_stx) {
            match r#type.get() {
                Some(ty_str) => {
                    use lean_types::lean::parser::types::ParserApi;
                    let p = andthen(
                        parser_fn(crate::parser::safe::entries::whitespace),
                        crate::parser::safe::entries::term_parser(Nat::small(0))
                            .r#fn()
                            .clone(),
                    );
                    let tstx = parsing::parse_quoted_str_lit(m, &p, &ty_str)?;
                    let ty = ds::lift(m, |t| {
                        without_err_to_sorry(t, |t| {
                            crate::elab::term::term_elab_m::elab_type(t, tstx)
                        })
                    })?;
                    LOption::some(ty)
                }
                None => LOption::none(),
            }
        } else {
            if let Some(t) = r#type.get() {
                let msg = m!(
                    "Ignoring `",
                    msg::of_str(code.as_str()),
                    "` in favor of type provided after colon"
                );
                ds::log_error_at(m, t.raw(), msg)?;
            }
            let ty = ds::lift(m, |t| {
                without_err_to_sorry(t, |t| crate::elab::term::term_elab_m::elab_type(t, ty_stx))
            })?;
            LOption::some(ty)
        };
        let tm = at(&stx, 0);
        ds::lift(m, |t| {
            without_err_to_sorry(t, |t| elab_extra_term(t, tm, ty_q))
        })?;
        Ok(())
    })?;
    if slean_rt::containers::persistent_array::PersistentArrayExt::size(&trees) > 0 {
        let tm = lean_term_data(m, trees, stx)?;
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LEAN_TERM.get();
        Ok(inline_custom(inst.data(), tm, vec![Inl::code(code)]))
    } else {
        Ok(Inl::code(code))
    }
}

/// `leanTerm code`: the code block elaborated as a term, highlighted when it produced info.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocCodeBlock",
    names = "Lean.Doc.leanTerm Lean.Doc.leanTerm.getArgs",
    arity = "12",
    value = "Lean.Doc.leanTerm.getArgs",
    decl = "Lean.Doc.leanTerm",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1135"
)]
#[lean_obj::lean_export("Lean.Doc.leanTerm", boxed)]
pub fn lean_term(m: &mut DocM<'_>, code: &TSyntax) -> R<Blk> {
    let text = get_string(code);
    let stx = parse_str_lit(m, term_contents_parser(), code)?;
    let (_, trees) = with_highlighting_info_trees(m, |m| {
        let ty_q = lean_term_type(m, &stx)?;
        let tm = at(&stx, 0);
        ds::lift(m, |t| {
            without_err_to_sorry(t, |t| elab_extra_term(t, tm, ty_q))
        })?;
        Ok(())
    })?;
    if slean_rt::containers::persistent_array::PersistentArrayExt::size(&trees) > 0 {
        let tm = lean_term_data(m, trees, stx)?;
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LEAN_TERM.get();
        Ok(block_custom(inst.data(), tm, vec![Blk::code(text)]))
    } else {
        Ok(Blk::code(text))
    }
}

names! {
    BOOL_TRUE = "Bool.true";
    BOOL_FALSE = "Bool.false";
    NULL_KIND = "null";
}

/// `option xs`: the role's code element as `set_option` syntax or as the name of an option.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.option Lean.Doc.option.getArgs",
    arity = "12",
    value = "Lean.Doc.option.getArgs",
    decl = "Lean.Doc.option",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1162"
)]
#[lean_obj::lean_export("Lean.Doc.option", boxed)]
pub fn option(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use lean_types::lean::data::kv_map::DataValueView;
    use lean_types::lean::data::options::OptionDeclApi;
    use lean_types::lean::elab::doc_string::builtin::{
        DocCode, DocCodeApi, DocHighlight, DocHighlightApi, Option as DataOption, OptionApi as _,
        SetOption, SetOptionApi,
    };
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi, Info, InfoApi, OptionInfo, OptionInfoApi,
    };
    use lean_types::lean::parser::types::ParserApi;
    use lean_types::lean::util::pp_ext::FormatWithInfosApi;
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let r = s.raw().clone();
    ds::with_ref(m, &r, |m| {
        // `Ok(stx)`: `set_option` syntax; `Err(stx)`: an option name.
        let spec: lean_types::init::core::Sum<Syntax, Syntax> = lean_obj::except::try_catch(
            m,
            |m| {
                let p = (*crate::lean_globals::lean::parser::command::COMMAND_SET_OPTION.get())
                    .r#fn()
                    .clone();
                parse_str_lit(m, p, &s).map(lean_types::init::core::Sum::inl)
            },
            |m, e1: Exception| {
                lean_obj::except::try_catch(
                    m,
                    |m| {
                        let id_fn =
                            (*crate::lean_globals::lean::parser::extra::IDENT_WITH_PARTIAL_TRAILING_DOT
                                .get())
                            .r#fn()
                            .clone();
                        let null = NULL_KIND.get().clone();
                        let p = lean_obj::closure::Closure::from_fn_with(
                            vec![null.into_obj(), id_fn],
                            2,
                            |caps, args| {
                                let mut it = args.into_iter();
                                let c = Value::from_obj(it.next().unwrap());
                                let st = Value::from_obj(it.next().unwrap());
                                crate::parser::safe::entries::node_fn(
                                    Name::from_obj(caps[0].clone()),
                                    caps[1].clone(),
                                    c,
                                    st,
                                )
                                .into_obj()
                            },
                        )
                        .into_obj();
                        let res = parsing::parse_str_lit_prime(m, &p, &s)?;
                        let (stx, err) = (res.fst().clone(), res.snd().get());
                        crate::doc::elab::doc_string::add_completion_info(
                            m,
                            CompletionInfo::option(at(&stx, 0)),
                        )?;
                        if err {
                            Err(e1.clone())
                        } else {
                            Ok(lean_types::init::core::Sum::inr(at(&stx, 0)))
                        }
                    },
                    |m, e2: Exception| {
                        let msg = msg::of_str("Expected an option name or a valid `set_option`");
                        throw_or_nest(m, msg, LArray::from_vec(vec![e1.clone(), e2]))
                    },
                )
            },
        )?;
        let on_error = |m: &mut DocM<'_>, e: Exception| -> R<Inl> {
            let r0 = crate::env::exception::get_ref(&e);
            let r1 = if slean_init::core_data::init::prelude::syntax_is_missing(&r0) {
                ds::get_ref(m)
            } else {
                r0
            };
            ds::log_error_at(m, &r1, crate::env::exception::to_message_data(e))?;
            Ok(Inl::code(code.clone()))
        };
        match spec.view() {
            lean_types::init::core::SumView::Inl { val: stx } => {
                let stx = stx.clone();
                let nv = option_name_and_val(m, &stx)?;
                let (id, val) = (nv.fst().clone(), nv.snd().clone());
                let first3: Vec<Syntax> =
                    slean_init::core_data::init::prelude::syntax_get_args(&stx)
                        .iter()
                        .take(3)
                        .cloned()
                        .collect();
                let cstx = slean_init::core_data::init::syntax::syntax_set_args(
                    stx.clone(),
                    LArray::from_vec(first3),
                );
                crate::doc::elab::doc_string::add_completion_info(m, CompletionInfo::option(cstx))?;
                let option_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &slean_init::core_data::init::prelude::syntax_get_id(id.raw()),
                );
                lean_obj::except::try_catch(
                    m,
                    |m| {
                        let decl = get_option_decl(m, option_name.clone())?;
                        ds::push_info_leaf(
                            m,
                            Info::of_option_info(OptionInfo::mk(
                                id.raw().clone(),
                                option_name.clone(),
                                decl.decl_name().clone(),
                            )),
                        );
                        validate_option_value(m, option_name.clone(), &decl, val.clone())?;
                        let val_str = match val.view() {
                            DataValueView::OfString { v } => {
                                slean_init::core_data::init::data::repr::string_quote(v.clone())
                            }
                            _ => crate::data::data::kv_map::data_value_str(val.clone()),
                        };
                        let val_hl = match val.view() {
                            DataValueView::OfBool { v } => {
                                let const_name =
                                    if v { BOOL_TRUE.get() } else { BOOL_FALSE.get() }.clone();
                                let sig = {
                                    let n = const_name.clone();
                                    ds::lift(m, |t| {
                                        crate::pp::pretty_printer::entries3::pp_signature(
                                            t.inner_mut(),
                                            n,
                                        )
                                    })?
                                };
                                DocHighlight::r#const(const_name, sig.fmt_().clone())
                            }
                            _ => DocHighlight::literal(
                                slean_init::core_data::init::prelude::syntax_get_kind(at(&stx, 3)),
                                LOption::none(),
                            ),
                        };
                        let kw = LOption::some(DocHighlight::keyword());
                        let none = LOption::none;
                        let entries = vec![
                            Prod::new(ls("set_option"), kw),
                            Prod::new(ls(" "), none()),
                            Prod::new(
                                ds::name_to_string(&option_name),
                                LOption::some(DocHighlight::option(
                                    option_name.clone(),
                                    decl.decl_name().clone(),
                                )),
                            ),
                            Prod::new(ls(" "), none()),
                            Prod::new(val_str, LOption::some(val_hl)),
                        ];
                        let data = SetOption::mk(DocCode::mk(LArray::from_vec(entries)));
                        let inst = crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_SET_OPTION.get();
                        Ok(inline_custom(
                            inst.data(),
                            data.into_obj(),
                            vec![Inl::code(code.clone())],
                        ))
                    },
                    |m, e| on_error(m, e),
                )
            }
            lean_types::init::core::SumView::Inr { val: stx } => {
                let stx = stx.clone();
                let option_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &slean_init::core_data::init::prelude::syntax_get_id(&stx),
                );
                lean_obj::except::try_catch(
                    m,
                    |m| {
                        let decl = get_option_decl(m, option_name.clone())?;
                        ds::push_info_leaf(
                            m,
                            Info::of_option_info(OptionInfo::mk(
                                stx.clone(),
                                option_name.clone(),
                                decl.decl_name().clone(),
                            )),
                        );
                        let data = DataOption::mk(option_name.clone(), decl.decl_name().clone());
                        let inst = crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_OPTION.get();
                        Ok(inline_custom(
                            inst.data(),
                            data.into_obj(),
                            vec![Inl::code(code.clone())],
                        ))
                    },
                    |m, e| on_error(m, e),
                )
            }
            lean_types::init::core::SumView::_Phantom(..) => unreachable!(),
        }
    })
}

names! {
    SEV_ERROR = "Lean.MessageSeverity.error";
    SEV_WARNING = "Lean.MessageSeverity.warning";
    SEV_INFORMATION = "Lean.MessageSeverity.information";
}

/// `String.trimAscii`: the string without leading and trailing `Char.isWhitespace` characters.
fn trim_ascii(s: &str) -> &str {
    s.trim_matches(|c: char| c == ' ' || c == '\t' || c == '\r' || c == '\n')
}

/// `output.sortByDistance target strings`: the pairs by the Levenshtein distance of their strings
/// to `target` (capped at its length), nearest first.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.output.sortByDistance", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn output_sort_by_distance(
    target: &LString,
    strings: LArray<Prod<Obj, LString>>,
) -> LArray<Prod<Obj, LString>> {
    let len = target.as_str().chars().count();
    let mut with_distance: Vec<(Prod<Obj, LString>, Nat)> = strings
        .iter()
        .map(|p| {
            let d =
                crate::data::data::edit_distance::levenshtein(target, p.snd(), &Nat::small(len));
            let d = d.get().cloned().unwrap_or_else(|| Nat::small(len));
            (p.clone(), d)
        })
        .collect();
    ds::qsort(&mut with_distance, &mut |a, b| a.1 < b.1);
    LArray::from_vec(with_distance.into_iter().map(|(p, _)| p).collect())
}

/// `output name severity code`: the code block checked against an output of the named `lean`
/// block (and its severity), with hints of the named blocks or the nearest outputs.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocCodeBlock",
    names = "Lean.Doc.output Lean.Doc.output.getArgs",
    arity = "12",
    value = "Lean.Doc.output.getArgs",
    decl = "Lean.Doc.output",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1035"
)]
#[lean_obj::lean_export("Lean.Doc.output", boxed)]
pub fn output(
    m: &mut DocM<'_>,
    name: TSyntax,
    severity: LOption<
        lean_types::lean::elab::doc_string::WithSyntax<
            lean_types::Boxed<lean_types::lean::message::MessageSeverity>,
        >,
    >,
    code: TSyntax,
) -> R<Blk> {
    use lean_types::lean::meta::hint::{
        DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as _,
    };
    use lean_types::lean::meta::try_this::{
        Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi,
    };
    let env = ds::get_env(m);
    let ext = crate::lean_globals::lean::elab::doc_string::builtin::LEAN_OUTPUT_EXT.get();
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        slean_rt::containers::tree_map::raw::empty(),
    );
    let async_mode = {
        use lean_types::lean::environment::EnvExtensionApi;
        ext.async_mode().clone()
    };
    let all_out = crate::core::rt::compat::env_ext_get_state_unsafe(
        &inh,
        ext,
        env,
        &async_mode,
        Name::anonymous(),
    );
    let name_id = slean_init::core_data::init::prelude::syntax_get_id(name.raw());
    let Some(outs) = ds::name_map_get(&all_out, &name_id) else {
        let keys: Vec<Name> =
            slean_rt::containers::tree_map::raw::foldl(&all_out, Vec::new(), |mut acc, k, _| {
                acc.push(Name::cast_ref(k).clone());
                acc
            });
        let possible: Vec<HintSuggestion> = keys
            .iter()
            .map(|k| {
                HintSuggestion::mk(
                    TryThisSuggestion::mk(
                        SuggestionText::string(ds::name_to_string(k)),
                        LOption::none(),
                        LOption::none(),
                        LOption::none(),
                        LOption::none(),
                        LOption::none(),
                    ),
                    LOption::none(),
                    LOption::none(),
                    DiffGranularity::Word,
                )
            })
            .collect();
        let plurality = if possible.len() > 1 {
            msg::of_str("one of the named blocks")
        } else {
            msg::of_str("the named block")
        };
        let r = name.raw().clone();
        let h = ds::lift(m, |t| {
            ds::message_hint(t, m!("Use ", plurality, ":"), possible, Some(r))
        })?;
        ds::log_error_at(
            m,
            name.raw(),
            m!(
                "Output from block `",
                msg::of_name(&name_id),
                "` not found",
                h
            ),
        )?;
        return Ok(Blk::code(get_string(&code)));
    };
    let outs: LArray<Prod<Obj, LString>> = Value::from_obj(outs.clone());
    let code_str = get_string(&code);
    for o in outs.iter() {
        let (sev, out) = (o.fst().clone(), o.snd().clone());
        if trim_ascii(out.as_str()) == trim_ascii(code_str.as_str()) {
            if let Some(s) = severity.get() {
                let ws = lean_types::lean::elab::doc_string::WithSyntax::<lean_types::Boxed<u8>>::cast_ref(s.as_obj());
                let (s_stx, s_val) = {
                    use lean_types::lean::elab::doc_string::WithSyntaxApi;
                    (ws.stx().clone(), ws.val().get())
                };
                let sev_u8 = lean_types::Boxed::<u8>::cast_ref(&sev).get();
                if s_val != sev_u8 {
                    let sev_name = match sev_u8 {
                        2 => SEV_ERROR.get(),
                        1 => SEV_WARNING.get(),
                        _ => SEV_INFORMATION.get(),
                    }
                    .clone();
                    let sev_name =
                        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                            crate::doc::elab::doc_string::term(m),
                            &sev_name,
                            false,
                        )?;
                    let suggs = vec![ds::hint_suggestion(ds::name_to_string(&sev_name))];
                    let r = s_stx.clone();
                    let h = ds::lift(m, |t| {
                        ds::message_hint(t, msg::of_str("Update severity:"), suggs, Some(r))
                    })?;
                    let sev_text = crate::data::vocab::message::severity_to_string(
                        lean_types::lean::message::MessageSeverity::from_repr(sev_u8),
                    );
                    let msg = m!(
                        "Mismatched severity. Message has severity `",
                        msg::of_text_string(sev_text),
                        "`.",
                        h
                    );
                    ds::log_error_at(m, &s_stx, msg)?;
                }
            }
            return Ok(Blk::code(code_str));
        }
    }
    let outs = output_sort_by_distance(&code_str, outs);
    let hint_text = if outs.len() > 1 {
        msg::of_str("Use one of the outputs:")
    } else {
        msg::of_str("Use the output:")
    };
    let suggs = outs
        .iter()
        .map(|p| ds::hint_suggestion(output_with_nl(p.snd().clone())))
        .collect();
    let r = code.raw().clone();
    let h = ds::lift(m, |t| ds::message_hint(t, hint_text, suggs, Some(r)))?;
    ds::log_error_at(m, code.raw(), m!("Output not found.", h))?;
    Ok(Blk::code(code_str))
}

names! {
    EQ_NAME = "Eq";
}

/// `match_expr e with | Eq _ lhs rhs`: the sides of an equality, after instantiating a
/// metavariable head and cleaning up annotations at each application.
fn match_eq(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<Option<(lean_types::lean::expr::Expr, lean_types::lean::expr::Expr)>> {
    use lean_types::lean::expr::ExprView;
    let e = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(m, e)?;
    let e = crate::data::vocab::expr2::cleanup_annotations(e);
    let ExprView::App { r#fn: f1, arg: rhs } = e.view() else {
        return Ok(None);
    };
    let (f1, rhs) = (
        crate::data::vocab::expr2::cleanup_annotations(f1.clone()),
        rhs.clone(),
    );
    let ExprView::App { r#fn: f2, arg: lhs } = f1.view() else {
        return Ok(None);
    };
    let (f2, lhs) = (
        crate::data::vocab::expr2::cleanup_annotations(f2.clone()),
        lhs.clone(),
    );
    let ExprView::App { r#fn: f3, .. } = f2.view() else {
        return Ok(None);
    };
    let f3 = crate::data::vocab::expr2::cleanup_annotations(f3.clone());
    match f3.view() {
        ExprView::Const { decl_name, .. } if decl_name == EQ_NAME.get() => Ok(Some((lhs, rhs))),
        _ => Ok(None),
    }
}

/// `assert xs`: the role's code element elaborated as a type that must be an equality of
/// definitionally equal sides, highlighted when it produced info.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.assert Lean.Doc.assert.getArgs",
    arity = "12",
    value = "Lean.Doc.assert.getArgs",
    decl = "Lean.Doc.assert",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1282"
)]
#[lean_obj::lean_export("Lean.Doc.assert", boxed)]
pub fn assert(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use lean_types::lean::parser::types::ParserApi;
    let s = only_code(m, LArray::<TSyntax>::cast_ref(xs))?;
    let code = get_string(&s);
    let p = crate::parser::safe::entries::term_parser(Nat::small(0))
        .r#fn()
        .clone();
    let stx = parse_str_lit(m, p, &s)?;
    let (_, trees) = with_highlighting_info_trees(m, |m| {
        let ty = {
            let stx = stx.clone();
            ds::lift(m, |t| {
                without_err_to_sorry(t, |t| crate::elab::term::term_elab_m::elab_type(t, stx))
            })?
        };
        let e = ds::lift(m, |t| {
            crate::meta::whnf::exports::whnf_imp(t.inner_mut(), ty)
        })?;
        match ds::lift(m, |t| match_eq(t.inner_mut(), e))? {
            Some((lhs, rhs)) => {
                let eq = {
                    let (l, r) = (lhs.clone(), rhs.clone());
                    ds::lift(m, |t| {
                        crate::meta::meta_basic::exports::is_expr_def_eq(t.inner_mut(), l, r)
                    })?
                };
                if !eq {
                    let msg = m!(
                        "Expected ",
                        msg::of_expr(&lhs),
                        " = ",
                        msg::of_expr(&rhs),
                        ", but they are not definitionally equal"
                    );
                    return ds::throw_error_at(m, &stx, msg);
                }
                Ok(())
            }
            None => ds::throw_error_at(m, &stx, msg::of_str("Expected equality type")),
        }
    })?;
    if slean_rt::containers::persistent_array::PersistentArrayExt::size(&trees) > 0 {
        let tm = lean_term_data(m, trees, stx)?;
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LEAN_TERM.get();
        Ok(inline_custom(inst.data(), tm, vec![Inl::code(code)]))
    } else {
        Ok(Inl::code(code))
    }
}

/// `code ++ s` on `DocCode` (`s` unhighlighted).
fn doc_code_append_str(
    code: lean_types::lean::elab::doc_string::builtin::DocCode,
    s: &str,
) -> lean_types::lean::elab::doc_string::builtin::DocCode {
    doc_code_push(code, ls(s), LOption::none())
}

/// `c1 ++ c2` on `DocCode`.
fn doc_code_append(
    c1: lean_types::lean::elab::doc_string::builtin::DocCode,
    c2: &lean_types::lean::elab::doc_string::builtin::DocCode,
) -> lean_types::lean::elab::doc_string::builtin::DocCode {
    use lean_types::lean::elab::doc_string::builtin::{DocCode, DocCodeApi};
    let mut v: Vec<_> = c1.code().iter().cloned().collect();
    v.extend(c2.code().iter().cloned());
    DocCode::mk(LArray::from_vec(v))
}

/// `assert' xs`: two code elements (and optionally their type) elaborated as terms that must be
/// definitionally equal at `.all` transparency, highlighted when they produced info.
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.assert' Lean.Doc.assert'.getArgs",
    arity = "12",
    value = "Lean.Doc.assert'.getArgs",
    decl = "Lean.Doc.assert'",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1247"
)]
#[lean_obj::lean_export("Lean.Doc.assert'", boxed)]
pub fn assert_prime(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::elab::doc_string::builtin::{LeanTerm, LeanTermApi};
    let codes = only_codes(m, LArray::<TSyntax>::cast_ref(xs))?;
    let (lhs_code, rhs_code, ty_code_q) = match codes.len() {
        2 => (codes[0].clone(), codes[1].clone(), None),
        3 => (codes[0].clone(), codes[1].clone(), Some(codes[2].clone())),
        n => {
            let msg = m!(
                "Expected two or three code arguments: the two sides of the equality, optionally followed by their type, but got ",
                msg::of_text_string(ls(&n.to_string())),
                " arguments."
            );
            return ds::throw_error(m, msg);
        }
    };
    let atc = || parser_fn(contents::assert_term_contents);
    let lhs_stx = parse_str_lit(m, atc(), &lhs_code)?;
    let rhs_stx = parse_str_lit(m, atc(), &rhs_code)?;
    let ty_stx_q = match &ty_code_q {
        Some(c0) => Some(parse_str_lit(m, atc(), c0)?),
        None => None,
    };
    let (_, trees) = with_highlighting_info_trees(m, |m| {
        let ty_q = match &ty_stx_q {
            Some(ty_stx) => {
                let ty_stx = ty_stx.clone();
                LOption::some(ds::lift(m, |t| {
                    without_err_to_sorry(t, |t| {
                        crate::elab::term::term_elab_m::elab_type(t, ty_stx)
                    })
                })?)
            }
            None => LOption::none(),
        };
        let lhs = {
            let (s0, ty) = (lhs_stx.clone(), ty_q.clone());
            ds::lift(m, |t| elab_extra_term(t, s0, ty))?
        };
        let rhs = {
            let (s0, ty) = (rhs_stx.clone(), ty_q.clone());
            ds::lift(m, |t| elab_extra_term(t, s0, ty))?
        };
        let eq = {
            let (l, r) = (lhs.clone(), rhs.clone());
            ds::lift(m, |t| {
                t.inner_mut()
                    .with_transparency(lean_types::init::meta_types::TransparencyMode::All, |mm| {
                        crate::meta::meta_basic::exports::is_expr_def_eq(mm, l, r)
                    })
            })?
        };
        if !eq {
            let wl = {
                let l = lhs.clone();
                ds::lift(m, |t| {
                    crate::meta::whnf::exports::whnf_imp(t.inner_mut(), l)
                })?
            };
            let wr = {
                let r = rhs.clone();
                ds::lift(m, |t| {
                    crate::meta::whnf::exports::whnf_imp(t.inner_mut(), r)
                })?
            };
            let rl = {
                let l = lhs.clone();
                ds::lift(m, |t| {
                    crate::meta::reduce::exports::reduce_all(t.inner_mut(), l)
                })?
            };
            let rr = {
                let r = rhs.clone();
                ds::lift(m, |t| {
                    crate::meta::reduce::exports::reduce_all(t.inner_mut(), r)
                })?
            };
            let msg = m!(
                "Expected ",
                msg::of_expr(&lhs),
                " = ",
                msg::of_expr(&rhs),
                ", which is ",
                msg::of_expr(&wl),
                " = ",
                msg::of_expr(&wr),
                ", reducing to ",
                msg::of_expr(&rl),
                " = ",
                msg::of_expr(&rr),
                " but they are not equal."
            );
            return ds::throw_error(m, msg);
        }
        Ok(())
    })?;
    let lhs_text = get_string(&lhs_code);
    let rhs_text = get_string(&rhs_code);
    let ty_text = ty_code_q
        .as_ref()
        .map(|c0| format!(" : {}", get_string(c0).as_str()))
        .unwrap_or_default();
    let str = ls(&format!(
        "{} = {}{}",
        lhs_text.as_str(),
        rhs_text.as_str(),
        ty_text
    ));
    if slean_rt::containers::persistent_array::PersistentArrayExt::size(&trees) > 0 {
        let hl = highlight::highlight_syntax(m, trees.clone(), lhs_stx)?;
        let hr = highlight::highlight_syntax(m, trees.clone(), rhs_stx)?;
        let mut code = doc_code_append(doc_code_append_str(hl, " = "), &hr);
        if let Some(ty_stx) = ty_stx_q {
            let ht = highlight::highlight_syntax(m, trees, ty_stx)?;
            code = doc_code_append(doc_code_append_str(code, " : "), &ht);
        }
        let inst =
            crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LEAN_TERM.get();
        Ok(inline_custom(
            inst.data(),
            LeanTerm::mk(code).into_obj(),
            vec![Inl::code(str)],
        ))
    } else {
        Ok(Inl::code(str))
    }
}

/// `lean.flagHint hintText suggestions`: a hint that adds a flag (each suggestion) after the
/// code block's or role's name and arguments, when the reference is one.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.lean.flagHint", boxed, red_arg(x0, x1, x4 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn lean_flag_hint(
    m: &mut DocM<'_>,
    hint_text: MessageData,
    suggestions: LArray<LString>,
) -> R<LOption<MessageData>> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
    use lean_types::lean::data::position::FileMapApi;
    let r = ds::get_ref(m);
    // `mkNullNode (#[name] ++ args)`.
    let null_node = |name: Syntax, args: &Syntax| -> Syntax {
        let mut v = vec![name];
        v.extend(
            slean_init::core_data::init::prelude::syntax_get_args(args)
                .iter()
                .cloned(),
        );
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(v))
    };
    let range = if is_of_kind(&r, CODEBLOCK_KIND.get()) {
        // `` `(block|```$name $args* | $s ```) ``: a code block with a name, its optional
        // `(ident doc_arg*)` a null node of two.
        let name_args = at(&r, 1);
        if matches_null(&name_args, 2) {
            ds::get_range(&null_node(at(&name_args, 0), &at(&name_args, 1)))
        } else {
            None
        }
    } else if is_of_kind(&r, ROLE_KIND.get()) && matches_null(&at(&r, 5), 1) {
        // `` `(inline|role{$name $args*}[$_]) ``: a role of one content element.
        ds::get_range(&null_node(at(&r, 1), &at(&r, 2)))
    } else {
        None
    };
    let Some((b, e)) = range else {
        return Ok(LOption::none());
    };
    let text = ds::get_file_map(m);
    let s = ds::extract(text.source(), &b, &e);
    let s = match s.as_str().strip_prefix("kw?") {
        Some(rest) => ls(&format!("kw{rest}")),
        None => s,
    };
    let info = SourceInfo::synthetic(
        lean_types::init::prelude::PosRaw::mk(b),
        lean_types::init::prelude::PosRaw::mk(e),
        true,
    );
    let stx = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(s.clone(), info)
        .raw()
        .clone();
    let suggs = suggestions
        .iter()
        .map(|x| ds::hint_suggestion(ls(&format!("{}{}", s.as_str(), x.as_str()))))
        .collect();
    let h = ds::lift_core(m, |c0| {
        ds::core_message_hint(c0, hint_text, suggs, Some(stx))
    })?;
    Ok(LOption::some(h))
}

pub mod contents;
pub mod get_args;
pub mod highlight;
pub mod keywords;
pub mod parsing;
pub mod postponed;
pub mod scopes;

/// `throwOrNest msg exns`: the only exception itself, or `msg` with all of them nested.
pub fn throw_or_nest<T>(m: &mut DocM<'_>, msg: MessageData, exns: LArray<Exception>) -> R<T> {
    if exns.len() == 1 {
        return Err(exns.iter().next().expect("one exception").clone());
    }
    crate::doc::log::throw_error_with_nested_errors(m, msg, &exns)
}

/// `throwOrNest`'s entry.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.throwOrNest", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn throw_or_nest_entry(m: &mut DocM<'_>, msg: MessageData, exns: LArray<Exception>) -> R<Obj> {
    throw_or_nest(m, msg, exns)
}

// ---------------------------------------------------------------------------------------------
// The `lean` code block (Lean/Elab/DocString/Builtin.lean): Lean commands elaborated as examples.

mod lean_paps {
    lean_obj::import! {
        /// `Command.elabCommand stx`, a `CommandElabM Unit` closure.
        pub pap fn elab_command(stx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
    }
}

type CmdContext = lean_types::lean::elab::command::Context;
type CmdState = lean_types::lean::elab::command::State;

/// `lean.runCommand act stx cctx cmdState`: `act` run from `cmdState` with the standard streams
/// captured (an exception is logged and leaves the state); any output is then logged as
/// information at the command's first token.
pub fn lean_run_command(
    m: &mut DocM<'_>,
    act: Obj,
    stx: &Syntax,
    cctx: CmdContext,
    cmd_state: CmdState,
) -> R<CmdState> {
    // `withIsolatedStreams (EIO.toIO' ((act.run cctx).run cmdState))`: the command run from
    // `cmdState` (its `StateRefT` cell), its exception kept as a value.
    let (output, (r, st)) = {
        let io = ds::io(m);
        with_isolated_streams(true, || {
            lean_obj::monad::Layer::run(&cctx, cmd_state.clone(), io, |cm| {
                use lean_obj::monad::MonadHandle as _;
                let mut cm = cm.reborrow();
                lean_obj::closure::Closure::cast_ref(&act).call(&mut cm, vec![])
            })
        })
    };
    // `EIO.toIO'`: Lean catches every exception here.
    let cmd_state = match r {
        Err(e) => {
            let e = Exception::from_obj(e);
            ds::log_error(m, crate::env::exception::to_message_data(e))?;
            cmd_state
        }
        Ok(_) => st,
    };
    if trim_ascii(output.as_str()).is_empty() {
        return Ok(cmd_state);
    }
    let out_msg = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(output),
    );
    let tok = first_token_q(stx.clone());
    let io = ds::io(m);
    let (r, st) = lean_obj::monad::Layer::run(&cctx, cmd_state.clone(), io, |cm| {
        use lean_obj::monad::MonadHandle as _;
        let mut cm = cm.reborrow();
        match tok.get() {
            Some(tok) => cmd_log_info(&mut cm, Some(tok.clone()), out_msg),
            None => cmd_log_info(&mut cm, None, out_msg),
        }
    });
    // `EIO.toIO'`: Lean catches every exception here.
    match r {
        Err(_) => Ok(cmd_state),
        Ok(_) => Ok(st),
    }
}

/// `lean.runCommand`'s entry.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.lean.runCommand",
    boxed
)]
pub fn lean_run_command_entry(
    m: &mut DocM<'_>,
    act: Obj,
    stx: Syntax,
    cctx: CmdContext,
    cmd_state: CmdState,
) -> R<CmdState> {
    lean_run_command(m, act, &stx, cctx, cmd_state)
}

/// `lean name error warning show code`: the code block's commands elaborated in a fresh top-level
/// scope, their environment kept for the rest of the docstring; their messages are expected
/// errors or warnings (by the flags) or logged silently, and saved under `name`; with `show`, the
/// block highlighted by the elaboration's info.
pub fn lean(
    m: &mut DocM<'_>,
    name: LOption<TSyntax>,
    error: bool,
    warning: bool,
    show: bool,
    code: &TSyntax,
) -> R<Blk> {
    use lean_types::init::prelude::{PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SyntaxApi};
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::elab::command::scope::ScopeApi;
    use lean_types::lean::elab::doc_string::StateApi as _;
    use lean_types::lean::elab::doc_string::builtin::{LeanBlock, LeanBlockApi};
    use lean_types::lean::message::{BaseMessageApi, MessageSeverity};
    use lean_types::lean::parser::types::{
        InputContextApi, ParserModuleContext, ParserModuleContextApi,
    };
    let env = ds::get_env(m);
    let file_name = ds::get_file_name(m);
    let (text, ictx, pos) =
        match slean_init::core_data::init::prelude::syntax_get_pos_q(code.raw(), true)
            .get()
            .cloned()
        {
            Some(pos) => {
                let text = ds::get_file_map(m);
                let source = text.source().clone();
                let src_end = PosRaw::mk(Nat::small(source.as_str().len()));
                let end_pos =
                    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(code.raw(), true)
                        .get()
                        .cloned()
                        .unwrap_or_else(|| src_end.clone());
                let end_pos = if end_pos.byte_idx() <= src_end.byte_idx() {
                    end_pos
                } else {
                    src_end
                };
                let ictx = crate::parser::safe::extension::ext_entries3::mk_input_context(
                    source,
                    file_name.clone(),
                    true,
                    end_pos,
                );
                (text, ictx, pos)
            }
            None => {
                let s = get_string(code);
                let end = PosRaw::mk(Nat::small(s.as_str().len()));
                let ictx = crate::parser::safe::extension::ext_entries3::mk_input_context(
                    s,
                    file_name.clone(),
                    true,
                    end,
                );
                (ictx.file_map().clone(), ictx, PosRaw::mk(Nat::small(0)))
            }
        };
    let cctx = lean_types::compat::command_context_mk(
        file_name,
        text.clone(),
        Nat::small(0),
        PosRaw::mk(Nat::small(0)),
        List::nil(),
        LOption::none(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        Syntax::missing(),
        LOption::none(),
        LOption::none(),
        false,
    );
    let scopes = ds::get_state(m).scopes().clone();
    let ((cmds, cmd_state), trees) = with_highlighting_info_trees(m, |m| {
        let max_rec_depth = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            ds::core(m).ctx().to_cold().max_rec_depth().clone()
        };
        // `{ env, maxRecDepth, scopes }`: the other fields' defaults are `mkState`'s.
        let mut cmd_state = crate::elab::command::mk_state(
            env.clone(),
            crate::lean_globals::lean::message::EMPTY.get().clone(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
        )
        .with_scopes(scopes)
        .with_max_rec_depth(max_rec_depth);
        let mut pstate = lean_types::compat::module_parser_state_mk(pos.clone(), false, None);
        let mut cmds: Vec<Syntax> = Vec::new();
        loop {
            let scope: lean_types::lean::elab::command::scope::Scope = lean_obj::retype(
                slean_init::core_data::init::data::list::basic_aux::list_head_bang(
                    lean_obj::retype_ref(
                        crate::lean_globals::lean::elab::command::scope::INST_INHABITED_SCOPE.get(),
                    ),
                    lean_obj::retype_ref(cmd_state.scopes()),
                ),
            );
            let pmctx = ParserModuleContext::mk(
                cmd_state.env().clone(),
                scope.opts().clone(),
                scope.curr_namespace().clone(),
                scope.open_decls().clone(),
            );
            let r = crate::parser::safe::entries2::parse_command(
                ictx.clone(),
                pmctx,
                pstate,
                cmd_state.messages().clone(),
            );
            let cmd = r.fst().clone();
            pstate = r.snd().fst().clone();
            cmds.push(cmd.clone());
            cmd_state = cmd_state.with_messages(r.snd().snd().clone());
            let act = lean_paps::elab_command(cmd.clone().into_obj());
            cmd_state = lean_run_command(m, act.into_obj(), &cmd, cctx.clone(), cmd_state)?;
            if crate::parser::safe::entries2::is_terminal_command(cmd) {
                break;
            }
        }
        ds::set_env(m, cmd_state.env().clone());
        let sc = cmd_state.scopes().clone();
        ds::modify_state(m, |st| st.with_scopes(sc));
        for t in
            crate::data::data::persistent_array::to_array(cmd_state.info_state().trees()).iter()
        {
            ds::push_info_tree(m, t.clone());
        }
        Ok((cmds, cmd_state))
    })?;
    let mut output: Vec<Prod<lean_types::Boxed<u8>, LString>> = Vec::new();
    for msg in crate::data::vocab::message::to_array(cmd_state.messages()).iter() {
        let source = text.source();
        let b = crate::data::data::position::of_position(&text, msg.pos().clone());
        let e = match msg.end_pos().get() {
            Some(p) => crate::data::data::position::of_position(&text, p.clone()),
            None => ::lean_obj::retype(slean_rt::string::utf8_next(
                source,
                ::lean_obj::retype_ref(&b),
            )),
        };
        let msg_str = slean_rt::string::utf8_extract(
            source,
            ::lean_obj::retype_ref(&b),
            ::lean_obj::retype_ref(&e),
        );
        let msg_stx = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
            msg_str,
            SourceInfo::synthetic(b, e, true),
        );
        if !msg.is_silent() {
            if name.get().is_some() {
                let s = crate::data::vocab::message_format::message_to_string(msg.data().clone());
                output.push(Prod::new(
                    lean_types::Boxed::<u8>::new(msg.severity() as u8),
                    s,
                ));
            }
            if msg.severity() == MessageSeverity::Error && !error {
                let hint = lean_flag_hint(
                    m,
                    m!("The `+error` flag indicates that errors are expected:"),
                    LArray::from_vec(vec![LString::new(" +error")]),
                )?;
                let hint = hint.get().cloned().unwrap_or_else(|| m!(""));
                ds::log_error_at(
                    m,
                    msg_stx.raw(),
                    m!(
                        "Unexpected error:",
                        crate::data::vocab::message::indent_d(msg.data().clone()),
                        hint
                    ),
                )?;
            }
            if msg.severity() == MessageSeverity::Warning && !warning {
                let hint = lean_flag_hint(
                    m,
                    m!("The `+warning` flag indicates that warnings are expected:"),
                    LArray::from_vec(vec![LString::new(" +warning")]),
                )?;
                let hint = hint.get().cloned().unwrap_or_else(|| m!(""));
                ds::log_error_at(
                    m,
                    msg_stx.raw(),
                    m!(
                        "Unexpected warning:",
                        crate::data::vocab::message::indent_d(msg.data().clone()),
                        hint
                    ),
                )?;
            } else {
                crate::doc::log::log_at(
                    m,
                    msg_stx.raw(),
                    msg.data().clone(),
                    lean_types::lean::message::MessageSeverity::Information,
                    true,
                )?;
            }
        }
        if let Some(x) = name.get() {
            let key = slean_init::core_data::init::meta::defs::tsyntax_get_id(x);
            let out = LArray::from_vec(output.clone());
            let f = lean_obj::closure::Closure::from_fn_with(
                vec![key.into_obj(), out.into_obj()],
                1,
                |caps, args| {
                    let cmp = |a: &Obj, b: &Obj| {
                        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
                    };
                    slean_rt::containers::tree_map::raw::insert(
                        &cmp,
                        args[0].clone(),
                        caps[0].clone(),
                        caps[1].clone(),
                    )
                },
            );
            let ext = crate::lean_globals::lean::elab::doc_string::builtin::LEAN_OUTPUT_EXT
                .get()
                .clone();
            let env = ds::get_env(m);
            use lean_types::lean::environment::EnvExtensionApi as _;
            let am = ext.async_mode().clone();
            let env = crate::core::rt::compat::env_ext_modify_state(
                ext,
                env,
                f.into_obj(),
                &am,
                Name::anonymous(),
            );
            ds::set_env(m, env);
        }
    }
    let block = get_string(code);
    if show {
        if slean_rt::containers::persistent_array::PersistentArrayExt::size(&trees) > 0 {
            let null = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(cmds));
            let hl = LeanBlock::mk(highlight::highlight_syntax(m, trees, null)?);
            let inst =
                crate::lean_globals::lean::elab::doc_string::builtin::INST_TYPE_NAME_LEAN_BLOCK
                    .get();
            Ok(block_custom(
                inst.data(),
                hl.into_obj(),
                vec![Blk::code(block)],
            ))
        } else {
            Ok(Blk::code(block))
        }
    } else {
        Ok(block_empty())
    }
}

/// `lean`'s entry (flags as `u8`).
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocCodeBlock",
    names = "Lean.Doc.lean Lean.Doc.lean.getArgs",
    arity = "12",
    value = "Lean.Doc.lean.getArgs",
    decl = "Lean.Doc.lean",
    lean_src = "Lean/Elab/DocString/Builtin.lean:927"
)]
#[lean_obj::builtin_registrar(
    "Lean.Doc.addBuiltinDocRole",
    names = "Lean.Doc.lean Lean.Doc.leanRole.getArgs",
    arity = "12",
    value = "Lean.Doc.leanRole.getArgs",
    decl = "Lean.Doc.lean",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1108",
    ordinal = "1"
)]
#[lean_obj::lean_export("Lean.Doc.lean", boxed)]
pub fn lean_entry(
    m: &mut DocM<'_>,
    name: LOption<TSyntax>,
    error: u8,
    warning: u8,
    show: u8,
    code: &TSyntax,
) -> R<Blk> {
    lean(m, name, error != 0, warning != 0, show != 0, code)
}

/// The instances of `Lean.Elab.DocString.Builtin` (spec 002 FR16): `import!` paps of their
/// ported methods.
pub mod constants {
    use lean_obj::{LString, Obj, Value};
    use lean_types::lean::elab::doc_string::builtin::DocCode;
    use lean_types::{Option as LOption, OptionApi};

    mod paps {
        lean_obj::import! {
            /// `Append DocCode`'s `append`: `⟨c1 ++ c2⟩`, which (DocCode being a single-field
            /// structure) is `Array.append` itself.
            pub pap fn append() -> lean_obj::closure::Closure = "l_Array_append___redArg___boxed" / 2;
            /// `HAppend DocCode String DocCode`'s `hAppend`.
            pub pap fn h_append() -> lean_obj::closure::Closure = "l_Lean_Doc_instHAppendDocCodeString___lam__0" / 2;
        }
    }

    /// `instHAppendDocCodeString`'s method: `⟨c⟩, s => ⟨c.push (s, none)⟩`.
    #[lean_obj::lean_export("Lean.Doc.instHAppendDocCodeString._lam_0")]
    pub fn inst_h_append_doc_code_string_lam_0(c: Obj, s: Obj) -> Obj {
        super::doc_code_push(DocCode::from_obj(c), LString::from_obj(s), LOption::none()).into_obj()
    }

    /// `instHAppendDocCodeString`.
    #[lean_obj::lean_export(
        "Lean.Doc.instHAppendDocCodeString",
        module = "Lean.Elab.DocString.Builtin"
    )]
    pub fn inst_h_append_doc_code_string() -> Obj {
        paps::h_append().into_obj()
    }

    /// `instAppendDocCode`.
    #[lean_obj::lean_export("Lean.Doc.instAppendDocCode", module = "Lean.Elab.DocString.Builtin")]
    pub fn inst_append_doc_code() -> Obj {
        paps::append().into_obj()
    }
}

/// `logInfoAt tok msg` (or `logInfo msg` without a token) in `CommandElabM`, over its `Monad`,
/// `MonadLog`, `AddMessageContext` and `MonadOptions` instances.
fn cmd_log_info(
    cm: &mut lean_types::monad::CommandM<'_>,
    tok: Option<Syntax>,
    msg: MessageData,
) -> R<Obj> {
    let (monad, log, ctx, opts) = (
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    let action = match tok {
        Some(tok) => crate::env::log::log_info_at(monad, log, ctx, opts, tok, msg),
        None => crate::env::log::log_info(monad, log, ctx, opts, msg),
    };
    lean_obj::closure::Closure::from_obj(action)
        .call(cm, vec![])
        .map_err(Exception::from_obj)
}

/// `IO.FS.withIsolatedStreams x isolateStderr` (at `IO`, `x` unable to fail): `x` with stdin an
/// empty buffer and stdout (and stderr, when isolated) a buffer, whose contents (`String.fromUTF8!`)
/// are returned with `x`'s result; the previous streams restored, innermost first.
fn with_isolated_streams<T>(isolate_stderr: bool, x: impl FnOnce() -> T) -> (LString, T) {
    use lean_types::init::system::io::{Buffer, BufferApi as _};
    let empty = || {
        Buffer::mk(
            slean_init::lean_globals::init::prelude::BYTE_ARRAY_EMPTY
                .get()
                .clone(),
            lean_obj::Nat::small(0),
        )
    };
    let b_in = slean_init::system::init::system::io::mk_ref(::lean_obj::retype(empty()));
    let b_out = slean_init::system::init::system::io::mk_ref(::lean_obj::retype(empty()));
    let prev_in = lean_types::externs::init::system::io::set_stdin(
        slean_init::system::init::system::io::of_buffer(b_in),
    );
    let prev_out = lean_types::externs::init::system::io::set_stdout(
        slean_init::system::init::system::io::of_buffer(b_out.clone()),
    );
    let prev_err = isolate_stderr.then(|| {
        lean_types::externs::init::system::io::set_stderr(
            slean_init::system::init::system::io::of_buffer(b_out.clone()),
        )
    });
    let r = x();
    if let Some(p) = prev_err {
        lean_types::externs::init::system::io::set_stderr(p);
    }
    lean_types::externs::init::system::io::set_stdout(prev_out);
    lean_types::externs::init::system::io::set_stdin(prev_in);
    let buf = lean_obj::monad::LeanRef::<Buffer>::new(b_out)
        .expect("an IO.Ref")
        .get();
    let out =
        slean_init::core_data::init::data::string::basic::string_from_utf8_bang(buf.data().clone());
    (out, r)
}

/// `ctorType?` (Lean/Elab/SetOption.lean): the type of a `DataValue` that `set_option` can
/// write (`String`, `Nat` or `Bool`).
fn option_ctor_type(
    v: &lean_types::lean::data::kv_map::DataValue,
) -> Option<lean_types::lean::expr::Expr> {
    let c = |n: &[&str]| {
        lean_types::lean::expr::Expr::r#const(crate::elab::quot::name(n), lean_types::List::nil())
    };
    match v.as_obj().ctor().map(|o| o.tag()) {
        // `ofString`, `ofBool`, `ofName`, `ofNat`, `ofInt`, `ofSyntax`.
        Some(0) => Some(c(&["String"])),
        Some(1) => Some(c(&["Bool"])),
        Some(3) => Some(c(&["Nat"])),
        _ => None,
    }
}

/// `validateOptionValue optionName decl val` (Lean/Elab/SetOption.lean) at `DocM`: unless `val`
/// has the default value's constructor, a type mismatch error (`throwMistypedOptionValue`), or
/// `throwUnconfigurable` for an option `set_option` cannot write.
fn validate_option_value(
    m: &mut DocM<'_>,
    option_name: Name,
    decl: &lean_types::lean::data::options::OptionDecl,
    val: lean_types::lean::data::kv_map::DataValue,
) -> R<()> {
    use lean_types::lean::data::options::OptionDeclApi as _;
    let def = decl.def_value().clone();
    if crate::data::data::kv_map::same_ctor(&def, &val) {
        return Ok(());
    }
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let compose = |parts: Vec<MessageData>| {
        let mut it = parts.into_iter();
        let first = it.next().expect("parts");
        it.fold(first, MessageData::compose)
    };
    let Some(def_ty) = option_ctor_type(&def) else {
        return crate::doc::log::throw_error(
            m,
            compose(vec![
                s("Invalid `set_option` command: The option `"),
                crate::data::vocab::message::message_of_name(option_name),
                s("` cannot be configured using `set_option`"),
            ]),
        );
    };
    // `ctorType? found |>.get!`.
    let found_ty = option_ctor_type(&val).unwrap_or_else(|| {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Init.Data.Option.BasicAux"),
            &LString::new("Option.get!"),
            lean_obj::Nat::small(22),
            lean_obj::Nat::small(14),
            &LString::new("value is none"),
        );
        lean_types::externs::init::prelude::panic_core(
            &crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .clone(),
            msg,
        )
    });
    // `toMessageData found`: `.ofFormat (format found)` (`instToFormatDataValue`: strings quoted).
    let fmt = lean_obj::closure::Closure::cast_ref(
        crate::lean_globals::lean::data::format::INST_TO_FORMAT_DATA_VALUE
            .get()
            .as_obj(),
    )
    .apply1(val.into_obj());
    let found = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::from_obj(fmt),
    );
    crate::doc::log::throw_error(
        m,
        compose(vec![
            s("set_option value type mismatch: The value"),
            crate::data::vocab::message::indent_d(found),
            s("\nhas type"),
            crate::data::vocab::message::indent_d(
                crate::data::vocab::message_format::of_expr_port(found_ty),
            ),
            s("\nbut the option `"),
            crate::data::vocab::message::message_of_name(option_name),
            s("` expects a value of type"),
            crate::data::vocab::message_format::indent_expr_port(def_ty),
        ]),
    )
}

/// `activateScoped ns` (Lean/ScopedEnvExtension.lean) at `DocM`: each registered scoped
/// extension's entries for `ns` activated (`modifyEnv` per extension, `MetaM`'s).
fn activate_scoped(m: &mut DocM<'_>, ns: &Name) {
    let exts = lean_obj::monad::LeanRef::<LArray<Obj>>::new(
        crate::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("scopedEnvExtensionsRef: an IO.Ref")
    .get();
    for ext in exts.iter() {
        let ext =
            lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
                ext.clone(),
            );
        crate::meta::imports::meta_modify_env(
            crate::doc::elab::doc_string::term(m).inner_mut(),
            |env| crate::env::scoped_env_extension::activate_scoped(ext, env, ns.clone()),
        );
    }
}

/// `leanTermContents := whitespace >> (node nullKind (termParser >> optional (symbol ":" >>
/// termParser))).fn` (private in Lean.Elab.DocString.Builtin), as a `ParserFn` value.
fn term_contents_parser() -> Obj {
    use crate::parser::safe::basic as pb;
    let term = || pb::term_parser(Nat::small(0));
    let colon_term = pb::andthen(&pb::symbol(&LString::new(":")), &term());
    let opt = crate::grammar::extra::optional(colon_term);
    let p = pb::node(&pb::null_kind(), &pb::andthen(&term(), &opt));
    andthen(
        parser_fn(crate::parser::safe::entries::whitespace),
        p.r#fn().clone().into_obj(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8 "Lean.Doc.Data.instImpl._closed_0._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8 "Lean.Doc.Data.instImpl._closed_1._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8" = {
        s("Doc")
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8 "Lean.Doc.Data.instImpl._closed_2._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8" = {
        s("Data")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameAttribute", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameattribute "Lean.Doc.Data.instTypeNameAttribute" = {
        let v166_x_1 = s("Attribute");
        let v166_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v166_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v166_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v166_x_4.clone(), v166_x_3.clone(), v166_x_2.clone(), v166_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameAttributes", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameattributes "Lean.Doc.Data.instTypeNameAttributes" = {
        let v169_x_1 = s("Attributes");
        let v169_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v169_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v169_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v169_x_4.clone(), v169_x_3.clone(), v169_x_2.clone(), v169_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameConst", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameconst "Lean.Doc.Data.instTypeNameConst" = {
        let v176_x_1 = s("Const");
        let v176_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v176_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v176_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v176_x_4.clone(), v176_x_3.clone(), v176_x_2.clone(), v176_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameConvTactic", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameconvtactic "Lean.Doc.Data.instTypeNameConvTactic" = {
        let v167_x_1 = s("ConvTactic");
        let v167_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v167_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v167_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v167_x_4.clone(), v167_x_3.clone(), v167_x_2.clone(), v167_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameLeanBlock", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameleanblock "Lean.Doc.Data.instTypeNameLeanBlock" = {
        let v163_x_1 = s("LeanBlock");
        let v163_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v163_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v163_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v163_x_4.clone(), v163_x_3.clone(), v163_x_2.clone(), v163_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameLeanTerm", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameleanterm "Lean.Doc.Data.instTypeNameLeanTerm" = {
        let v170_x_1 = s("LeanTerm");
        let v170_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v170_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v170_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v170_x_4.clone(), v170_x_3.clone(), v170_x_2.clone(), v170_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameLocal", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenamelocal "Lean.Doc.Data.instTypeNameLocal" = {
        let v168_x_1 = s("Local");
        let v168_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v168_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v168_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v168_x_4.clone(), v168_x_3.clone(), v168_x_2.clone(), v168_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameModuleName", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenamemodulename "Lean.Doc.Data.instTypeNameModuleName" = {
        let v171_x_1 = s("ModuleName");
        let v171_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v171_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v171_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v171_x_4.clone(), v171_x_3.clone(), v171_x_2.clone(), v171_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameOption", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenameoption "Lean.Doc.Data.instTypeNameOption" = {
        let v165_x_1 = s("Option");
        let v165_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v165_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v165_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v165_x_4.clone(), v165_x_3.clone(), v165_x_2.clone(), v165_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameSetOption", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenamesetoption "Lean.Doc.Data.instTypeNameSetOption" = {
        let v164_x_1 = s("SetOption");
        let v164_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v164_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v164_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v164_x_4.clone(), v164_x_3.clone(), v164_x_2.clone(), v164_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameSyntax", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenamesyntax "Lean.Doc.Data.instTypeNameSyntax" = {
        let v161_x_1 = s("Syntax");
        let v161_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v161_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v161_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v161_x_4.clone(), v161_x_3.clone(), v161_x_2.clone(), v161_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameSyntaxCat", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenamesyntaxcat "Lean.Doc.Data.instTypeNameSyntaxCat" = {
        let v162_x_1 = s("SyntaxCat");
        let v162_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v162_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v162_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v162_x_4.clone(), v162_x_3.clone(), v162_x_2.clone(), v162_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instTypeNameTactic", module = "Lean.Elab.DocString.Builtin")] pub c_l_lean_doc_data_insttypenametactic "Lean.Doc.Data.instTypeNameTactic" = {
        let v160_x_1 = s("Tactic");
        let v160_x_2 = c_l_lean_doc_data_instimpl_closed_2_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v160_x_3 = c_l_lean_doc_data_instimpl_closed_1_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        let v160_x_4 = c_l_lean_doc_data_instimpl_closed_0_00_x40_lean_elab_docstring_builtin_984454940_hygctx_hyg_8();
        f_l_lean_name_mkstr4(v160_x_4.clone(), v160_x_3.clone(), v160_x_2.clone(), v160_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3372342900._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3372342900_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3372342900._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Attribute")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3992687814._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3992687814_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3992687814._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Attributes")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_984454940_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Const")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3430689252._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3430689252_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3430689252._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.ConvTactic")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.264819094._hygCtx._hyg.15", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_264819094_hygctx_hyg_15 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.264819094._hygCtx._hyg.15" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.LeanBlock")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.933202971._hygCtx._hyg.15", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_933202971_hygctx_hyg_15 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.933202971._hygCtx._hyg.15" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.LeanTerm")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3817989530._hygCtx._hyg.14", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3817989530_hygctx_hyg_14 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3817989530._hygCtx._hyg.14" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Local")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.975656928._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_975656928_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.975656928._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.ModuleName")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3165776479._hygCtx._hyg.10", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3165776479_hygctx_hyg_10 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3165776479._hygCtx._hyg.10" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Option")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3070054517._hygCtx._hyg.15", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_3070054517_hygctx_hyg_15 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3070054517._hygCtx._hyg.15" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.SetOption")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1741536020._hygCtx._hyg.10", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_1741536020_hygctx_hyg_10 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1741536020._hygCtx._hyg.10" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Syntax")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.2108039916._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_2108039916_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.2108039916._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.SyntaxCat")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1563348410._hygCtx._hyg.8", module = "Lean.Elab.DocString.Builtin")] pub c_lean_doc_data_instimpl_lean_elab_docstring_builtin_1563348410_hygctx_hyg_8 "Lean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1563348410._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Doc.Data.Tactic")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.805460910._hygCtx._hyg.7", module = "Lean.Elab.DocString.Builtin")] pub c_private_lean_elab_docstring_builtin_0_lean_doc_instimpl_lean_elab_docstring_builtin_805460910_hygctx_hyg_7 "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.805460910._hygCtx._hyg.7" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.NoInfo")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instTypeNameNoInfo", module = "Lean.Elab.DocString.Builtin")] pub c_private_lean_elab_docstring_builtin_0_lean_doc_insttypenamenoinfo "_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instTypeNameNoInfo" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.NoInfo")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "builtin/derived.rs"]
pub mod derived;
