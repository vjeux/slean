//! Port of Lean v4.36.0's `Lean.Elab.Deriving.FromToJson` (Lean/Elab/Deriving/FromToJson.lean):
//! the `ToJson` and `FromJson` deriving handlers' code generation.
//!
//! Not ported yet (the compiled originals run): `mkToJsonInstanceHandler` and
//! `mkFromJsonInstanceHandler` (CommandElabM).

use super::util::{self as u, K_APP, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_EXPLICIT_BINDER, K_LET_CONFIG, K_MATCH_DISCR};
use super::util::{K_TERMINATION_SUFFIX, K_TYPE_SPEC};
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_ident};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanStatic, Nat, Value};
use lean_types::init::prelude::{Name, NameView, Preresolved, PreresolvedApi, SourceInfo};
use lean_types::init::prelude::{SourceInfoApi, Syntax, SyntaxApi};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::elab::deriving::util::{Context, ContextApi, Header, HeaderApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{CoreM, MetaM, TermFamily, TermM};
use lean_types::prelude::*;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(crate::tactic::elab::deriving::dotted(&[$($p),*]));)*
        }
    };
}

names! {
    K_MATCH = ["Lean", "Parser", "Term", "match"];
    K_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    K_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    K_HOLE = ["Lean", "Parser", "Term", "hole"];
    K_PROJ = ["Lean", "Parser", "Term", "proj"];
    K_LIST = ["term[_]"];
    K_ARRAY = ["term#[_,]"];
    K_TUPLE = ["Lean", "Parser", "Term", "tuple"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_PIPE = ["term_<|_"];
    K_APPEND = ["term_++_"];
    K_STR = ["str"];
    K_NUM = ["num"];
    K_NAME = ["name"];
    K_QUOTED_NAME = ["Lean", "Parser", "Term", "quotedName"];
    K_DO_EXPR = ["Lean", "Parser", "Term", "doExpr"];
    K_GET_ELEM_BANG = ["term__[_]_!"];
    K_GROUP = ["group"];
    K_TERM_RETURN = ["Lean", "Parser", "Term", "termReturn"];
    K_FUN = ["Lean", "Parser", "Term", "fun"];
    K_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    K_DO = ["Lean", "Parser", "Term", "do"];
    K_DO_SEQ_INDENT = ["Lean", "Parser", "Term", "doSeqIndent"];
    K_DO_SEQ_ITEM = ["Lean", "Parser", "Term", "doSeqItem"];
    K_DO_LET_ARROW = ["Lean", "Parser", "Term", "doLetArrow"];
    K_DO_ID_DECL = ["Lean", "Parser", "Term", "doIdDecl"];
    K_DO_RETURN = ["Lean", "Parser", "Term", "doReturn"];
    K_STRUCT_INST = ["Lean", "Parser", "Term", "structInst"];
    K_STRUCT_INST_FIELDS = ["Lean", "Parser", "Term", "structInstFields"];
    K_STRUCT_INST_FIELD = ["Lean", "Parser", "Term", "structInstField"];
    K_STRUCT_INST_LVAL = ["Lean", "Parser", "Term", "structInstLVal"];
    K_STRUCT_INST_FIELD_DEF = ["Lean", "Parser", "Term", "structInstFieldDef"];
    K_OPT_ELLIPSIS = ["Lean", "Parser", "Term", "optEllipsis"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    N_JSON_VAR = ["json"];
    N_NS_JSON_JSON = ["Lean", "Json", "json"];
    N_JSON = ["Json"];
    N_LEAN_JSON = ["Lean", "Json"];
    N_OPT = ["opt"];
    N_JSON_OPT = ["Lean", "Json", "opt"];
    N_TO_JSON = ["toJson"];
    N_TO_JSON_FN = ["Lean", "ToJson", "toJson"];
    N_MK_OBJ = ["mkObj"];
    N_JSON_MK_OBJ = ["Lean", "Json", "mkObj"];
    N_LIST_FLATTEN = ["List", "flatten"];
    N_JSON_ARR = ["Json", "arr"];
    N_LEAN_JSON_ARR = ["Lean", "Json", "arr"];
    N_GET_OBJ_VAL_AS = ["getObjValAs?"];
    N_JSON_GET_OBJ_VAL_AS = ["Lean", "Json", "getObjValAs?"];
    N_EXCEPT_MAP_ERROR = ["Except", "mapError"];
    N_S = ["s"];
    N_TO_STRING = ["toString"];
    N_TO_STRING_FN = ["ToString", "toString"];
    N_GET_TAG = ["Json", "getTag?"];
    N_JSON_GET_TAG = ["Lean", "Json", "getTag?"];
    N_SOME = ["some"];
    N_OPTION_SOME = ["Option", "some"];
    N_NONE = ["none"];
    N_OPTION_NONE = ["Option", "none"];
    N_TAG = ["tag"];
    N_EXCEPT_ERROR = ["Except", "error"];
    N_JSONS = ["jsons"];
    N_FROM_JSON = ["fromJson?"];
    N_FROM_JSON_FN = ["Lean", "FromJson", "fromJson?"];
    N_PARSE_CTOR_FIELDS = ["Json", "parseCtorFields"];
    N_JSON_PARSE_CTOR_FIELDS = ["Lean", "Json", "parseCtorFields"];
    N_BIND = ["bind"];
    N_BIND_BIND = ["Bind", "bind"];
    N_EXCEPT = ["Except"];
    N_LEAN_EXCEPT = ["Lean", "Except"];
    N_STRING = ["String"];
    N_LEAN_STRING = ["Lean", "String"];
    N_A = ["a"];
    N_TO_JSON_CLASS = ["Lean", "ToJson"];
    N_FROM_JSON_CLASS = ["Lean", "FromJson"];
    NS_FROM_TO_JSON = ["Lean", "Elab", "Deriving", "FromToJson"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    NS_ELAB_COMMAND = ["Lean", "Elab", "Command"];
    N_TRACE_TO_JSON = ["Elab", "Deriving", "toJson"];
    N_TRACE_FROM_JSON = ["Elab", "Deriving", "fromJson"];
}

fn mkq(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn sep_by(q: &Q, xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(q.atom(sep));
        }
        out.push(x);
    }
    out
}

/// An identifier of the quotation resolving to the declaration `full` (and, with `ns`, to the
/// namespace of the same name).
fn qid(q: &Q, raw: &str, n: &LeanStatic<Name>, full: &LeanStatic<Name>, ns: bool) -> Syntax {
    let mut pre = vec![decl(full.get())];
    if ns {
        pre.push(Preresolved::namespace(full.get().clone()));
    }
    q.ident(raw, n.get(), pre)
}

fn json_var(q: &Q) -> Syntax {
    q.ident(
        "json",
        N_JSON_VAR.get(),
        vec![Preresolved::namespace(N_NS_JSON_JSON.get().clone())],
    )
}

fn lparen(q: &Q) -> Syntax {
    q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_FROM_TO_JSON.get().clone(),
                    NS_META.get().clone(),
                    NS_PARSER_TERM.get().clone(),
                    N_LEAN_JSON.get().clone(),
                    NS_ELAB_COMMAND.get().clone(),
                ],
            ),
        ],
    )
}

fn paren(q: &Q, inner: Syntax) -> Syntax {
    q.node(&K_PAREN, vec![lparen(q), inner, q.atom(")")])
}

/// `($a, $b)`.
fn pair(q: &Q, a: Syntax, b: Syntax) -> Syntax {
    q.node(
        &K_TUPLE,
        vec![
            lparen(q),
            q.null(vec![a, q.atom(","), q.null(vec![b])]),
            q.atom(")"),
        ],
    )
}

/// `[$xs,*]`.
fn list(q: &Q, xs: Vec<Syntax>) -> Syntax {
    q.node(
        &K_LIST,
        vec![q.atom("["), q.null(sep_by(q, xs, ",")), q.atom("]")],
    )
}

/// `#[$xs,*]`.
fn array(q: &Q, xs: Vec<Syntax>) -> Syntax {
    q.node(
        &K_ARRAY,
        vec![q.atom("#["), q.null(sep_by(q, xs, ",")), q.atom("]")],
    )
}

fn app(q: &Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(&K_APP, vec![f, q.null(args)])
}

fn mk_obj(q: &Q, arg: Syntax) -> Syntax {
    app(
        q,
        qid(q, "mkObj", &N_MK_OBJ, &N_JSON_MK_OBJ, false),
        vec![arg],
    )
}

fn none_info() -> SourceInfo {
    SourceInfo::none()
}

/// `Syntax.mkStrLit s`: a string literal without source info (also `quote s`).
fn mk_str_lit(s: &str) -> Syntax {
    let info = none_info();
    Syntax::node(
        info.clone(),
        K_STR.get().clone(),
        LArray::from_vec(vec![Syntax::atom(
            info,
            slean_init::core_data::init::data::repr::string_quote(LString::new(s)),
        )]),
    )
}

/// `quote n` for a `Nat`: a numeric literal without source info.
fn quote_nat(n: usize) -> Syntax {
    let info = none_info();
    Syntax::node(
        info.clone(),
        K_NUM.get().clone(),
        LArray::from_vec(vec![Syntax::atom(info, LString::new(&n.to_string()))]),
    )
}

/// `quote n` for a `Name` (Init/Meta/Defs.lean's `Quote Name` instance).
fn quote_name(n: &Name) -> Syntax {
    match slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(
        lean_types::List::nil(),
        n.clone(),
    )
    .get()
    {
        Some(ss) => {
            let parts: Vec<String> = ss.iter().map(|s| s.as_str().to_string()).collect();
            let lit = format!("`{}", parts.join("."));
            let name_lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&lit),
                none_info(),
            );
            Syntax::node(
                none_info(),
                K_QUOTED_NAME.get().clone(),
                LArray::from_vec(vec![Syntax::from_obj(name_lit.into_obj())]),
            )
        }
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::quote_name_mk(n.clone()).into_obj(),
        ),
    }
}

fn hole(m: &MetaM<'_>) -> Syntax {
    let q = mkq(m);
    q.node(&K_HOLE, vec![q.atom("_")])
}

fn nat(n: &Nat) -> usize {
    crate::tactic::calls::nat_to_usize(n)
}

fn ctor_info(
    m: &mut MetaM<'_>,
    ctor_name: &Name,
) -> MetaResult<lean_types::lean::declaration::ConstructorVal> {
    let info = crate::env::environment::find_q(m.env(), ctor_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
        _ => crate::tactic::meta::tactic::util::throw_error(
            m,
            crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            ),
        ),
    }
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, n))
}

/// `n.eraseMacroScopes.getString!`.
fn erased_string(n: &Name) -> String {
    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(n);
    match n.view() {
        NameView::Str { str, .. } => str.as_str().to_string(),
        _ => {
            crate::tactic::calls::lean_panic("unexpected Name");
            String::new()
        }
    }
}

/// `mkToJsonHeader indVal`.
pub fn mk_to_json_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    u::mk_header(m, N_TO_JSON_CLASS.get(), 1, ind_val)
}

/// `mkFromJsonHeader indVal`: `mkHeader` with a `(json : Json)` binder.
pub fn mk_from_json_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    let header = u::mk_header(m, N_FROM_JSON_CLASS.get(), 0, ind_val)?;
    let q = mkq(m);
    let json_arg = q.node(
        &K_EXPLICIT_BINDER,
        vec![
            q.atom("("),
            q.null(vec![json_var(&q)]),
            q.null(vec![
                q.atom(":"),
                qid(&q, "Json", &N_JSON, &N_LEAN_JSON, true),
            ]),
            q.null(vec![]),
            q.atom(")"),
        ],
    );
    let binders = header
        .binders()
        .clone()
        .push(lean_types::init::prelude::TSyntax::from_obj(
            json_arg.into_obj(),
        ));
    Ok(header.with_binders(binders))
}

/// `mkJsonField n`: whether the field is optional (its name ends in `?`) and its JSON key.
pub fn mk_json_field(core: &mut CoreM<'_>, n: &Name) -> MetaResult<(bool, Syntax)> {
    let s = match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            str.as_str().to_string()
        }
        _ => {
            use crate::core::rt::trace::TraceM;
            let msg = core.add_message_context(crate::m!("invalid json field name ", n.clone()))?;
            return Err(lean_types::lean::exception::Exception::error(
                core.ctx().r#ref().clone(),
                msg,
            ));
        }
    };
    let s1 = s.trim_end_matches('?').to_string();
    Ok((s != s1, mk_str_lit(&s1)))
}

/// `mkToJsonBodyForStruct header indName`: `mkObj <| List.flatten [field entries]`.
pub fn mk_to_json_body_for_struct(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_name: &Name,
) -> MetaResult<Syntax> {
    let fields: Vec<Name> =
        crate::env::structure::get_structure_fields_flattened(m.env(), ind_name.clone(), false)
            .iter()
            .cloned()
            .collect();
    let mut entries = Vec::with_capacity(fields.len());
    for field in &fields {
        let (is_opt, nm) = mk_json_field(m.inner_mut(), field)?;
        let target = mk_ident(&header.target_names().get(0).cloned().unwrap_or_else(|| {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        }));
        let q = mkq(m);
        entries.push(if is_opt {
            let proj = q.node(&K_PROJ, vec![target, q.atom("."), mk_ident(field)]);
            app(
                &q,
                qid(&q, "opt", &N_OPT, &N_JSON_OPT, false),
                vec![nm, proj],
            )
        } else {
            let proj = q.node(
                &K_PROJ,
                vec![paren(&q, target), q.atom("."), mk_ident(field)],
            );
            let to_json = app(
                &q,
                qid(&q, "toJson", &N_TO_JSON, &N_TO_JSON_FN, false),
                vec![proj],
            );
            list(&q, vec![pair(&q, nm, to_json)])
        });
    }
    let q = mkq(m);
    let flat = app(
        &q,
        qid(&q, "List.flatten", &N_LIST_FLATTEN, &N_LIST_FLATTEN, true),
        vec![list(&q, entries)],
    );
    Ok(q.node(
        &K_PIPE,
        vec![
            qid(&q, "mkObj", &N_MK_OBJ, &N_JSON_MK_OBJ, false),
            q.atom("<|"),
            flat,
        ],
    ))
}

/// A constructor's fields for `mkToJsonBodyForInduct.mkAlts`: the fresh identifiers and types,
/// and the user names when every field has an accessible one.
fn ctor_fields(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    num_params: usize,
    num_fields: usize,
) -> MetaResult<(Vec<(Syntax, Expr)>, Vec<Name>)> {
    let mut binders = Vec::new();
    let mut user_names = Vec::new();
    for i in 0..num_fields {
        let x = xs[num_params + i].clone();
        let local_decl = m.get_fvar_local_decl(&x)?;
        let user_name = crate::data::vocab::local_context::user_name(&local_decl);
        if !crate::tactic::calls::has_macro_scopes(&user_name) {
            user_names.push(user_name);
        }
        let a = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
            m.inner_mut(),
            N_A.get().clone(),
        )?);
        binders.push((a, crate::data::vocab::local_context::ty(&local_decl)));
    }
    Ok((binders, user_names))
}

/// `mkToJsonBodyForInduct ctx header indName`: a `match` with an alternative per constructor.
pub fn mk_to_json_body_for_induct(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    ind_name: &Name,
) -> MetaResult<Syntax> {
    let ind_val = u::get_const_info_induct(m, ind_name)?;
    let ind_val_name = ind_val.to_constant_val().name().clone();
    let to_json_func_id = mk_ident(&ctx.aux_fun_names().get(0).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    }));
    let mk_to_json = |q: &Q, id: &Syntax, ty: &Expr| -> Syntax {
        if is_app_of(ty, &ind_val_name) {
            app(q, to_json_func_id.clone(), vec![id.clone()])
        } else {
            app(
                q,
                qid(q, "toJson", &N_TO_JSON, &N_TO_JSON_FN, false),
                vec![id.clone()],
            )
        }
    };
    let discrs = u::mk_discrs(m, header, &ind_val);
    let num_params = nat(ind_val.num_params());
    let num_indices = nat(ind_val.num_indices());
    let mut alts = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let ctor_str = erased_string(ci.to_constant_val().name());
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            let mut ctor_args = Vec::new();
            for _ in 0..num_params {
                ctor_args.push(hole(m));
            }
            let (binders, user_names) = ctor_fields(m, xs, num_params, num_fields)?;
            ctor_args.extend(binders.iter().map(|(a, _)| a.clone()));
            let q = mkq(m);
            patterns.push(app(
                &q,
                q.node(&K_EXPLICIT, vec![q.atom("@"), mk_ident(ctor_name)]),
                ctor_args,
            ));
            let user_names = (user_names.len() == binders.len()).then_some(user_names);
            let ctor_lit = mk_str_lit(&ctor_str);
            let rhs = match (binders.len(), user_names) {
                (0, _) => app(
                    &q,
                    qid(&q, "toJson", &N_TO_JSON, &N_TO_JSON_FN, false),
                    vec![ctor_lit],
                ),
                (1, None) => {
                    let (x, t) = &binders[0];
                    mk_obj(&q, list(&q, vec![pair(&q, ctor_lit, mk_to_json(&q, x, t))]))
                }
                (_, None) => {
                    let xs: Vec<Syntax> =
                        binders.iter().map(|(x, t)| mk_to_json(&q, x, t)).collect();
                    let arr = app(
                        &q,
                        qid(&q, "Json.arr", &N_JSON_ARR, &N_LEAN_JSON_ARR, true),
                        vec![array(&q, xs)],
                    );
                    mk_obj(&q, list(&q, vec![pair(&q, ctor_lit, arr)]))
                }
                (_, Some(names)) => {
                    let xs: Vec<Syntax> = binders
                        .iter()
                        .enumerate()
                        .map(|(idx, (x, t))| {
                            let key = mk_str_lit(&erased_string(&names[idx]));
                            pair(&q, key, mk_to_json(&q, x, t))
                        })
                        .collect();
                    mk_obj(
                        &q,
                        list(&q, vec![pair(&q, ctor_lit, mk_obj(&q, list(&q, xs)))]),
                    )
                }
            };
            let pats = sep_by(&q, patterns, ",");
            Ok(q.node(
                &K_MATCH_ALT,
                vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs],
            ))
        })?;
        alts.push(alt);
    }
    let q = mkq(m);
    Ok(q.node(
        &K_MATCH,
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(sep_by(&q, discrs, ",")),
            q.atom("with"),
            q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
        ],
    ))
}

fn do_seq_item(q: &Q, e: Syntax) -> Syntax {
    q.node(&K_DO_SEQ_ITEM, vec![e, q.null(vec![])])
}

fn do_let_arrow(q: &Q, x: &Syntax, v: Syntax) -> Syntax {
    q.node(
        &K_DO_LET_ARROW,
        vec![
            q.atom("let"),
            q.null(vec![]),
            q.node(&K_LET_CONFIG, vec![q.null(vec![])]),
            q.node(
                &K_DO_ID_DECL,
                vec![x.clone(), q.null(vec![]), q.atom("←"), v],
            ),
        ],
    )
}

fn do_block(q: &Q, items: Vec<Syntax>) -> Syntax {
    q.node(
        &K_DO,
        vec![
            q.atom("do"),
            q.node(
                &K_DO_SEQ_INDENT,
                vec![q.null(items.into_iter().map(|i| do_seq_item(q, i)).collect())],
            ),
        ],
    )
}

fn to_string_app(q: &Q, arg: Syntax) -> Syntax {
    paren(
        q,
        app(
            q,
            qid(q, "toString", &N_TO_STRING, &N_TO_STRING_FN, false),
            vec![arg],
        ),
    )
}

/// `mkFromJsonBodyForStruct indName`: a `do` block reading each field with `getObjValAs?`.
pub fn mk_from_json_body_for_struct(m: &mut MetaM<'_>, ind_name: &Name) -> MetaResult<Syntax> {
    let fields: Vec<Name> =
        crate::env::structure::get_structure_fields_flattened(m.env(), ind_name.clone(), false)
            .iter()
            .cloned()
            .collect();
    let mut getters = Vec::with_capacity(fields.len());
    for field in &fields {
        let (_, key) = mk_json_field(m.inner_mut(), field)?;
        let q = mkq(m);
        let getter = app(
            &q,
            qid(
                &q,
                "getObjValAs?",
                &N_GET_OBJ_VAL_AS,
                &N_JSON_GET_OBJ_VAL_AS,
                false,
            ),
            vec![json_var(&q), q.node(&K_HOLE, vec![q.atom("_")]), key],
        );
        let q = mkq(m);
        let s = || q.ident("s", N_S.get(), vec![]);
        let append = |a: Syntax, b: Syntax| q.node(&K_APPEND, vec![a, q.atom("++"), b]);
        let msg = append(
            append(
                append(
                    append(
                        to_string_app(&q, quote_name(ind_name)),
                        q.node(&K_STR, vec![q.atom("\".\"")]),
                    ),
                    to_string_app(&q, quote_name(field)),
                ),
                q.node(&K_STR, vec![q.atom("\": \"")]),
            ),
            s(),
        );
        let lam = q.node(
            &K_FUN,
            vec![
                q.atom("fun"),
                q.node(
                    &K_BASIC_FUN,
                    vec![q.null(vec![s()]), q.null(vec![]), q.atom("=>"), msg],
                ),
            ],
        );
        let map_error = app(
            &q,
            qid(
                &q,
                "Except.mapError",
                &N_EXCEPT_MAP_ERROR,
                &N_EXCEPT_MAP_ERROR,
                false,
            ),
            vec![paren(&q, lam)],
        );
        getters.push(q.node(
            &K_DO_EXPR,
            vec![q.node(&K_PIPE, vec![map_error, q.atom("<|"), getter])],
        ));
    }
    let field_ids: Vec<Syntax> = fields.iter().map(mk_ident).collect();
    let q = mkq(m);
    let mut items: Vec<Syntax> = field_ids
        .iter()
        .zip(getters)
        .map(|(f, g)| do_let_arrow(&q, f, g))
        .collect();
    let inst_fields: Vec<Syntax> = field_ids
        .iter()
        .map(|f| {
            q.node(
                &K_STRUCT_INST_FIELD,
                vec![
                    q.node(&K_STRUCT_INST_LVAL, vec![f.clone(), q.null(vec![])]),
                    q.null(vec![
                        q.null(vec![]),
                        q.null(vec![]),
                        q.node(
                            &K_STRUCT_INST_FIELD_DEF,
                            vec![q.atom(":="), q.null(vec![]), f.clone()],
                        ),
                    ]),
                ],
            )
        })
        .collect();
    let inst = q.node(
        &K_STRUCT_INST,
        vec![
            q.atom("{"),
            q.null(vec![]),
            q.node(
                &K_STRUCT_INST_FIELDS,
                vec![q.null(sep_by(&q, inst_fields, ","))],
            ),
            q.node(&K_OPT_ELLIPSIS, vec![q.null(vec![])]),
            q.null(vec![]),
            q.atom("}"),
        ],
    );
    items.push(q.node(&K_DO_RETURN, vec![q.atom("return"), q.null(vec![inst])]));
    Ok(do_block(&q, items))
}

/// `jsons[$(quote idx)]!`.
fn jsons_at(q: &Q, idx: usize) -> Syntax {
    q.node(
        &K_GET_ELEM_BANG,
        vec![
            q.ident("jsons", N_JSONS.get(), vec![]),
            q.node(&K_GROUP, vec![]),
            q.atom("["),
            quote_nat(idx),
            q.atom("]"),
            q.node(&K_GROUP, vec![]),
            q.atom("!"),
        ],
    )
}

/// `mkFromJsonBodyForInduct.mkAlts`: per constructor, its tag and the parser of its fields,
/// sorted by field count.
fn mk_from_json_alts(
    m: &mut MetaM<'_>,
    ctx: &Context,
    ind_val: &InductiveVal,
) -> MetaResult<Vec<(String, Syntax)>> {
    let ind_val_name = ind_val.to_constant_val().name().clone();
    let num_params = nat(ind_val.num_params());
    let mut alts: Vec<((String, Syntax), usize)> = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ctor_str = erased_string(ctor_name);
        let ty = ci.to_constant_val().r#type().clone();
        let from_json_func_id =
            mk_ident(&ctx.aux_fun_names().get(0).cloned().unwrap_or_else(|| {
                crate::tactic::calls::lean_panic("index out of bounds");
                crate::tactic::names::anonymous()
            }));
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let (binders, user_names) = ctor_fields(m, xs, num_params, num_fields)?;
            let q = mkq(m);
            let ident_names: Vec<Syntax> = binders.iter().map(|(a, _)| a.clone()).collect();
            let from_jsons: Vec<Syntax> = binders
                .iter()
                .enumerate()
                .map(|(idx, (_, t))| {
                    let f = if is_app_of(t, &ind_val_name) {
                        from_json_func_id.clone()
                    } else {
                        qid(&q, "fromJson?", &N_FROM_JSON, &N_FROM_JSON_FN, false)
                    };
                    q.node(&K_DO_EXPR, vec![app(&q, f, vec![jsons_at(&q, idx)])])
                })
                .collect();
            let user_names_opt = if binders.len() == user_names.len() {
                let quoted: Vec<Syntax> = user_names.iter().map(quote_name).collect();
                app(
                    &q,
                    qid(&q, "some", &N_SOME, &N_OPTION_SOME, false),
                    vec![array(&q, quoted)],
                )
            } else {
                qid(&q, "none", &N_NONE, &N_OPTION_NONE, false)
            };
            let ret = |q: &Q| app(q, mk_ident(ctor_name), ident_names.clone());
            let stx = if num_fields == 0 {
                q.node(
                    &K_TERM_RETURN,
                    vec![q.atom("return"), q.null(vec![ret(&q)])],
                )
            } else {
                let parse = paren(
                    &q,
                    app(
                        &q,
                        qid(
                            &q,
                            "Json.parseCtorFields",
                            &N_PARSE_CTOR_FIELDS,
                            &N_JSON_PARSE_CTOR_FIELDS,
                            false,
                        ),
                        vec![
                            json_var(&q),
                            mk_str_lit(&ctor_str),
                            quote_nat(num_fields),
                            user_names_opt,
                        ],
                    ),
                );
                let bind = q.node(
                    &K_PROJ,
                    vec![
                        parse,
                        q.atom("."),
                        qid(&q, "bind", &N_BIND, &N_BIND_BIND, false),
                    ],
                );
                let mut items: Vec<Syntax> = ident_names
                    .iter()
                    .zip(from_jsons)
                    .map(|(x, v)| do_let_arrow(&q, x, v))
                    .collect();
                items.push(q.node(&K_DO_RETURN, vec![q.atom("return"), q.null(vec![ret(&q)])]));
                let body = do_block(&q, items);
                let lam = q.node(
                    &K_FUN,
                    vec![
                        q.atom("fun"),
                        q.node(
                            &K_BASIC_FUN,
                            vec![
                                q.null(vec![q.ident("jsons", N_JSONS.get(), vec![])]),
                                q.null(vec![]),
                                q.atom("=>"),
                                body,
                            ],
                        ),
                    ],
                );
                app(&q, bind, vec![paren(&q, lam)])
            };
            Ok(((ctor_str.clone(), stx), num_fields))
        })?;
        alts.push(alt);
    }
    let sorted = crate::tactic::calls::lean_qsort(alts, |a, b| a.1 < b.1);
    Ok(sorted.into_iter().map(|(a, _)| a).collect())
}

/// `mkFromJsonBodyForInduct ctx indName`: a `match` on the JSON tag.
pub fn mk_from_json_body_for_induct(
    m: &mut MetaM<'_>,
    ctx: &Context,
    ind_name: &Name,
) -> MetaResult<Syntax> {
    let ind_val = u::get_const_info_induct(m, ind_name)?;
    let alts = mk_from_json_alts(m, ctx, &ind_val)?;
    let q = mkq(m);
    let tag = || q.ident("tag", N_TAG.get(), vec![]);
    let except_error = |msg: &str| {
        app(
            &q,
            qid(&q, "Except.error", &N_EXCEPT_ERROR, &N_EXCEPT_ERROR, true),
            vec![q.node(&K_STR, vec![q.atom(msg)])],
        )
    };
    let alt = |pat: Syntax, rhs: Syntax| {
        q.node(
            &K_MATCH_ALT,
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![pat])]),
                q.atom("=>"),
                rhs,
            ],
        )
    };
    let mut inner_alts: Vec<Syntax> = alts
        .into_iter()
        .map(|(c, a)| alt(mk_str_lit(&c), a))
        .collect();
    inner_alts.push(alt(
        q.node(&K_HOLE, vec![q.atom("_")]),
        except_error("\"no inductive constructor matched\""),
    ));
    let match_on = |discr: Syntax, alts: Vec<Syntax>| {
        q.node(
            &K_MATCH,
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![q.node(&K_MATCH_DISCR, vec![q.null(vec![]), discr])]),
                q.atom("with"),
                q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
            ],
        )
    };
    let inner = match_on(tag(), inner_alts);
    let get_tag = app(
        &q,
        qid(&q, "Json.getTag?", &N_GET_TAG, &N_JSON_GET_TAG, true),
        vec![json_var(&q)],
    );
    let some_tag = app(
        &q,
        qid(&q, "some", &N_SOME, &N_OPTION_SOME, false),
        vec![tag()],
    );
    let outer_alts = vec![
        alt(some_tag, inner),
        alt(
            qid(&q, "none", &N_NONE, &N_OPTION_NONE, false),
            except_error("\"no inductive tag found\""),
        ),
    ];
    Ok(match_on(get_tag, outer_alts))
}

fn head_const(m: &MetaM<'_>, e: &Expr) -> Name {
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => {
            let _ = m;
            crate::tactic::calls::lean_panic("constName!");
            crate::tactic::names::anonymous()
        }
    }
}

/// `mkToJsonBody ctx header e`.
pub fn mk_to_json_body(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    e: &Expr,
) -> MetaResult<Syntax> {
    let ind_name = head_const(m, e);
    if crate::env::structure::is_structure(m.env(), ind_name.clone()) {
        mk_to_json_body_for_struct(m, header, &ind_name)
    } else {
        mk_to_json_body_for_induct(m, ctx, header, &ind_name)
    }
}

/// `mkFromJsonBody ctx e`.
pub fn mk_from_json_body(m: &mut MetaM<'_>, ctx: &Context, e: &Expr) -> MetaResult<Syntax> {
    let ind_name = head_const(m, e);
    if crate::env::structure::is_structure(m.env(), ind_name.clone()) {
        mk_from_json_body_for_struct(m, &ind_name)
    } else {
        mk_from_json_body_for_induct(m, ctx, &ind_name)
    }
}

fn aux_def(
    q: &Q,
    name: &Name,
    binders: Vec<Syntax>,
    ty: Syntax,
    body: Syntax,
    partial: bool,
) -> Syntax {
    let mut modifiers: Vec<Syntax> = (0..6).map(|_| q.null(vec![])).collect();
    modifiers.push(if partial {
        q.null(vec![q.node(&K_PARTIAL, vec![q.atom("partial")])])
    } else {
        q.null(vec![])
    });
    q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, modifiers),
            q.node(
                &K_DEFINITION,
                vec![
                    q.atom("def"),
                    q.node(&K_DECL_ID, vec![mk_ident(name), q.null(vec![])]),
                    q.node(
                        &K_OPT_DECL_SIG,
                        vec![
                            q.null(binders),
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])]),
                        ],
                    ),
                    q.node(
                        &K_DECL_VAL_SIMPLE,
                        vec![
                            q.atom(":="),
                            body,
                            q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                            q.null(vec![]),
                        ],
                    ),
                    q.null(vec![]),
                ],
            ),
        ],
    )
}

/// Runs `k` (a `TermElabM` step) after `Term.elabBinders binders`, on the target type the
/// header's `targetType` elaborates to there.
fn with_elab_target<R: Value>(
    t: &mut TermM<'_>,
    header: &Header,
    caps: Vec<lean_obj::Obj>,
    k: impl Fn(&mut TermM<'_>, &[lean_obj::Obj], Expr) -> MetaResult<R> + Send + Sync + 'static,
) -> MetaResult<R> {
    let binders: LArray<Syntax> = LArray::from_vec(
        header
            .binders()
            .iter()
            .map(|b| Syntax::from_obj(b.clone().into_obj()))
            .collect(),
    );
    let mut all = vec![header.target_type().clone().into_obj()];
    all.extend(caps);
    let cont = Closure::from_monadic_fn_with::<TermFamily>(all, 1, move |t, c, _| {
        let r = (|| -> MetaResult<R> {
            let ty = crate::elab::term::term_elab_m::elab_term(
                t,
                Syntax::from_obj(c[0].clone()),
                lean_types::Option::none(),
                true,
                true,
            )?;
            k(t, &c[1..], ty)
        })();
        r.map(|v| v.into_obj()).map_err(|e| e.into_obj())
    });
    crate::elab::binders::elab_binders(t, binders, cont.into_obj()).map(R::from_obj)
}

fn header_binders(header: &Header) -> Vec<Syntax> {
    header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect()
}

/// `mkToJsonAuxFunction ctx i`.
pub fn mk_to_json_aux_function(t: &mut TermM<'_>, ctx: &Context, i: usize) -> MetaResult<Syntax> {
    let aux_fun_name = ctx.aux_fun_names().get(i).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let ind_val = ctx
        .type_infos()
        .get(i)
        .cloned()
        .expect("a mutual type of the context");
    let header = mk_to_json_header(t.inner_mut(), &ind_val)?;
    let caps = vec![
        ctx.clone().into_obj(),
        header.clone().into_obj(),
        aux_fun_name.into_obj(),
    ];
    with_elab_target(t, &header, caps, |t, c, ty| {
        let (ctx2, header2) = (Context::cast_ref(&c[0]), Header::cast_ref(&c[1]));
        let aux_fun_name = Name::cast_ref(&c[2]);
        let m: &mut MetaM<'_> = t.inner_mut();
        let mut body = mk_to_json_body(m, &ctx2, &header2, &ty)?;
        let binders = header_binders(&header2);
        let q = mkq(m);
        let json = qid(&q, "Json", &N_JSON, &N_LEAN_JSON, true);
        if ctx2.use_partial() {
            let arg_names: Vec<Name> = header2.arg_names().iter().cloned().collect();
            let let_decls =
                u::mk_local_instance_let_decls(m, &ctx2, N_TO_JSON_CLASS.get(), &arg_names)?;
            body = u::mk_let(m, &let_decls, body);
            let q = mkq(m);
            Ok(aux_def(&q, &aux_fun_name, binders, json, body, true))
        } else {
            Ok(aux_def(&q, &aux_fun_name, binders, json, body, false))
        }
    })
}

/// `mkFromJsonAuxFunction ctx i`.
pub fn mk_from_json_aux_function(t: &mut TermM<'_>, ctx: &Context, i: usize) -> MetaResult<Syntax> {
    let aux_fun_name = ctx.aux_fun_names().get(i).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let ind_val = ctx
        .type_infos()
        .get(i)
        .cloned()
        .expect("a mutual type of the context");
    let header = mk_from_json_header(t.inner_mut(), &ind_val)?;
    let caps = vec![
        ctx.clone().into_obj(),
        header.clone().into_obj(),
        ind_val.clone().into_obj(),
        aux_fun_name.into_obj(),
    ];
    with_elab_target(t, &header, caps, |t, c, ty| {
        let (ctx2, header2) = (Context::cast_ref(&c[0]), Header::cast_ref(&c[1]));
        let ind_val2 = lean_types::lean::declaration::InductiveVal::cast_ref(&c[2]);
        let aux_fun_name = Name::cast_ref(&c[3]);
        let m: &mut MetaM<'_> = t.inner_mut();
        let mut body = mk_from_json_body(m, &ctx2, &ty)?;
        let binders = header_binders(&header2);
        let arg_names: Vec<Name> = header2.arg_names().iter().cloned().collect();
        let partial = ctx2.use_partial() || ind_val2.is_rec();
        if partial {
            let let_decls =
                u::mk_local_instance_let_decls(m, &ctx2, N_FROM_JSON_CLASS.get(), &arg_names)?;
            body = u::mk_let(m, &let_decls, body);
        }
        let ind_app = u::mk_inductive_app(m, &ind_val2, &arg_names);
        let q = mkq(m);
        let except = app(
            &q,
            q.ident(
                "Except",
                N_EXCEPT.get(),
                vec![
                    decl(N_EXCEPT.get()),
                    Preresolved::namespace(N_LEAN_EXCEPT.get().clone()),
                ],
            ),
            vec![
                q.ident(
                    "String",
                    N_STRING.get(),
                    vec![
                        decl(N_STRING.get()),
                        Preresolved::namespace(N_LEAN_STRING.get().clone()),
                    ],
                ),
                ind_app,
            ],
        );
        Ok(aux_def(&q, &aux_fun_name, binders, except, body, partial))
    })
}

/// `mutual $auxDefs:command* end`.
fn mutual(m: &MetaM<'_>, aux_defs: Vec<Syntax>) -> Syntax {
    let q = mkq(m);
    q.node(
        &K_MUTUAL,
        vec![q.atom("mutual"), q.null(aux_defs), q.atom("end")],
    )
}

/// `mkToJsonMutualBlock ctx`.
pub fn mk_to_json_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let n = ctx.type_infos().iter().count();
    let mut aux_defs = Vec::with_capacity(n);
    for i in 0..n {
        aux_defs.push(mk_to_json_aux_function(t, ctx, i)?);
    }
    Ok(mutual(t.inner(), aux_defs))
}

/// `mkFromJsonMutualBlock ctx`.
pub fn mk_from_json_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let n = ctx.type_infos().iter().count();
    let mut aux_defs = Vec::with_capacity(n);
    for i in 0..n {
        aux_defs.push(mk_from_json_aux_function(t, ctx, i)?);
    }
    Ok(mutual(t.inner(), aux_defs))
}

/// `mkToJsonInstance declName`.
pub fn mk_to_json_instance(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Vec<Syntax>> {
    let ctx = u::mk_context(t, N_TO_JSON_CLASS.get(), "toJson", decl_name, true)?;
    let mut cmds = vec![mk_to_json_mutual_block(t, &ctx)?];
    let m: &mut MetaM<'_> = t.inner_mut();
    cmds.extend(u::mk_instance_cmds(
        m,
        &ctx,
        N_TO_JSON_CLASS.get(),
        &[decl_name.clone()],
        true,
    )?);
    super::refl_beq::trace_cmds(m, N_TRACE_TO_JSON.get(), &cmds)?;
    Ok(cmds)
}

/// `mkFromJsonInstance declName`.
pub fn mk_from_json_instance(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Vec<Syntax>> {
    let ctx = u::mk_context(t, N_FROM_JSON_CLASS.get(), "fromJson", decl_name, true)?;
    let mut cmds = vec![mk_from_json_mutual_block(t, &ctx)?];
    let m: &mut MetaM<'_> = t.inner_mut();
    cmds.extend(u::mk_instance_cmds(
        m,
        &ctx,
        N_FROM_JSON_CLASS.get(),
        &[decl_name.clone()],
        true,
    )?);
    super::refl_beq::trace_cmds(m, N_TRACE_FROM_JSON.get(), &cmds)?;
    Ok(cmds)
}

fn json_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
    mk: fn(&mut TermM<'_>, &Name) -> MetaResult<Vec<Syntax>>,
) -> MetaResult<bool> {
    if !(super::util::cmd::all_inductive(c, decl_names) && !decl_names.is_empty()) {
        return Ok(false);
    }
    for n in decl_names {
        let cmds = super::util::cmd::lift_term(c, vec![n.clone().into_obj()], move |t, caps| {
            Ok(LArray::from_vec(mk(t, Name::cast_ref(&caps[0]))?))
        })?;
        super::util::cmd::elab_commands(c, &cmds)?;
    }
    Ok(true)
}

/// `mkToJsonInstanceHandler declNames`.
pub fn mk_to_json_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    json_handler(c, decl_names, mk_to_json_instance)
}

/// `mkFromJsonInstanceHandler declNames`.
pub fn mk_from_json_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    json_handler(c, decl_names, mk_from_json_instance)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonInstanceHandler", boxed)]
    pub fn mk_to_json_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_to_json_instance_handler(c, &names)
    }
    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonInstanceHandler", boxed)]
    pub fn mk_from_json_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_from_json_instance_handler(c, &names)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonHeader", boxed)]
    pub fn mk_to_json_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_to_json_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonHeader", boxed)]
    pub fn mk_from_json_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_from_json_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonBodyForStruct", boxed)]
    pub fn mk_to_json_body_for_struct(
        t: &mut TermM<'_>,
        header: &Header,
        ind_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_json_body_for_struct(
            meta(t),
            &header,
            &ind_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonBodyForInduct", boxed)]
    pub fn mk_to_json_body_for_induct(
        t: &mut TermM<'_>,
        ctx: &Context,
        header: Header,
        ind_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_json_body_for_induct(
            meta(t),
            &ctx,
            &header,
            &ind_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonBodyForStruct", boxed)]
    pub fn mk_from_json_body_for_struct(
        t: &mut TermM<'_>,
        ind_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_from_json_body_for_struct(
            meta(t),
            &ind_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonBodyForInduct", boxed)]
    pub fn mk_from_json_body_for_induct(
        t: &mut TermM<'_>,
        ctx: Context,
        ind_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_from_json_body_for_induct(
            meta(t),
            &ctx,
            &ind_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonBody", boxed)]
    pub fn mk_to_json_body(
        t: &mut TermM<'_>,
        ctx: &Context,
        header: Header,
        e: &Expr,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_json_body(meta(t), ctx, &header, e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonBody", boxed)]
    pub fn mk_from_json_body(
        t: &mut TermM<'_>,
        ctx: Context,
        e: &Expr,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_from_json_body(meta(t), &ctx, e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonAuxFunction", boxed)]
    pub fn mk_to_json_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_json_aux_function(t, &ctx, nat(i))?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonAuxFunction", boxed)]
    pub fn mk_from_json_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_from_json_aux_function(t, &ctx, nat(i))?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkToJsonMutualBlock", boxed)]
    pub fn mk_to_json_mutual_block(
        t: &mut TermM<'_>,
        ctx: Context,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_json_mutual_block(t, &ctx)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.FromToJson.mkFromJsonMutualBlock", boxed)]
    pub fn mk_from_json_mutual_block(
        t: &mut TermM<'_>,
        ctx: Context,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_from_json_mutual_block(t, &ctx)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.FromToJson.0.Lean.Elab.Deriving.FromToJson.mkToJsonInstance",
        boxed
    )]
    pub fn mk_to_json_instance(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(
            super::mk_to_json_instance(t, &decl_name)?
                .into_iter()
                .map(tstx)
                .collect(),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.FromToJson.0.Lean.Elab.Deriving.FromToJson.mkFromJsonInstance",
        boxed
    )]
    pub fn mk_from_json_instance(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(
            super::mk_from_json_instance(t, &decl_name)?
                .into_iter()
                .map(tstx)
                .collect(),
        ))
    }
}
