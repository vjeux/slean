//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm.lean` and `RawTerm/Roundtrip.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): `raw.check` option, `raw⟦ … ⟧`, `show_raw_term`
//! (term and tactic), `#print raw`, and `roundtrip`.

#![forbid(unsafe_code)]

pub mod case;
pub mod check;
pub mod delab;
pub mod lexer;
pub mod parser;
pub mod subst;

use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::names::name;
use crate::data::vocab::expr as ev;
use crate::data::vocab::message_format::string_to_message_data_port;
use crate::elab::raw_term::delab::{expr_to_raw, inline_new_consts};
use crate::elab::raw_term::parser::{ParseResult, TacHole, parse};
use crate::elab::raw_term::subst::strip_mdata;
use crate::meta::basic::MetaOps as _;
use crate::meta::imports::instantiate_mvars_core;
use crate::tactic::calls::{expr_eqv, head_beta};
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{
    Name, NameApi as _, PosRawApi as _, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _,
    SyntaxView,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::declaration::ConstantValApi as _;
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeApi as _};
use lean_types::lean::elab::term::term_elab_m::{TacticMVarKind, TacticMVarKindApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::lean::meta::hint::DiffGranularity;
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
};
use lean_types::monad::{CommandM, MetaM, TacticM, TermM};
use lean_types::{Option as LOption, OptionApi as _, ProdApi as _};

pub type TermR<T> = Result<T, Exception>;

fn private_name(parts: &[&str]) -> Name {
    let m = name(&["_private", "Lean", "Elab", "RawTerm"]);
    parts.iter().fold(Name::num(m, Nat::small(0)), |p, s| {
        Name::str(p, LString::new(s))
    })
}

/// `register_builtin_option raw.check : Bool`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.initFn._@.Lean.Elab.RawTerm.3593490224._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_raw_check() -> Result<lean_types::lean::data::options::Option<lean_obj::Obj>, IoError>
{
    crate::data::data::options::register_builtin_bool_option(
        name(&["raw", "check"]),
        false,
        "type check each raw term right away, reporting type errors at the ill-typed subterm",
        private_name(&["Lean", "Elab", "RawTerm", "raw", "check"]),
    )
}

/// Solve the `?(tac)` holes of a raw term by running their tactics (`runTacHoles`).
pub fn run_tac_holes(m: &mut TermM<'_>, holes: &[TacHole]) -> TermR<()> {
    for h in holes {
        let by_atom = Syntax::atom(SourceInfo::none(), LString::new("by"));
        let by_tac = Syntax::node(
            SourceInfo::none(),
            name(&["Lean", "Parser", "Term", "byTactic"]),
            LArray::from_vec(vec![by_atom, h.tac.clone()]),
        );
        crate::elab::info_tree::main::push_info_tree(m, InfoTree::hole(h.mvar_id.clone()));
        crate::elab::term::term_elab_m::with_ref(m, &h.tac, |m| {
            crate::elab::synthetic_m_vars::run_tactic(
                m,
                h.mvar_id.clone(),
                by_tac.clone(),
                TacticMVarKind::term(),
                true,
            )
        })?;
    }
    Ok(())
}

/// Extract `(body_text, src_offset, check_flag)` from a `Parser.Term.rawTerm` syntax node.
pub fn raw_stx_parts(m: &TermM<'_>, stx: &Syntax) -> TermR<(String, usize, bool)> {
    let body = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
    let Some(pos) = slean_init::core_data::init::prelude::syntax_get_pos_q(&body, false)
        .get()
        .cloned()
    else {
        return Err(Exception::error(
            m.inner().inner().ref_().clone(),
            string_to_message_data_port(LString::new("raw term without position")),
        ));
    };
    let val = match body.view() {
        SyntaxView::Atom { val, .. } => val.as_str().to_string(),
        _ => String::new(),
    };
    let opts = m.inner().inner().options();
    let check = crate::data::data::options::get_bool(&opts, &name(&["raw", "check"]), false);
    Ok((val, pos.byte_idx().to_u64().unwrap_or(0) as usize, check))
}

/// Parse the body of a `Parser.Term.rawTerm` node (`parseRawStx`).
pub fn parse_raw_stx(m: &mut TermM<'_>, stx: &Syntax) -> TermR<ParseResult> {
    let (val, pos, check) = raw_stx_parts(m, stx)?;
    let mut id_prep = |_mm: &mut MetaM<'_>, e: Expr| Ok(e);
    parse(m.inner_mut(), &val, pos, true, &mut id_prep, check)
}

/// `@[builtin_term_elab Parser.Term.rawTerm] def elabRawTerm`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.rawTerm",
    decl = "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabRawTerm",
    lean_src = "Lean/Elab/RawTerm.lean:55"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabRawTerm",
    boxed,
    red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void),
    red_arg_boxed
)]
pub fn elab_raw_term(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: &LOption<Expr>,
) -> TermR<Expr> {
    let r = parse_raw_stx(m, stx)?;
    run_tac_holes(m, &r.tac_holes)?;
    Ok(r.expr)
}

fn to_raw_term_text(m: &mut MetaM<'_>, old_env: &LeanEnvironment, e: &Expr) -> TermR<String> {
    let mc = m.mctx();
    let pair = instantiate_mvars_core(mc, e.clone());
    m.set_mctx(pair.snd().clone());
    let beta = head_beta(pair.fst().clone());
    let inlined = inline_new_consts(m.core_mut(), old_env, &beta)?;
    let raw = expr_to_raw(m, &inlined, true, 0, true)?;
    Ok(format!("raw⟦ {raw} ⟧"))
}

fn add_try_this_string(
    m: &mut MetaM<'_>,
    ref_stx: &Syntax,
    text: &str,
    orig_span: Syntax,
) -> TermR<()> {
    let sugg = Suggestion::mk(
        SuggestionText::string(LString::new(text)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::add_suggestion(
        m.core_mut(),
        ref_stx,
        sugg,
        LOption::some(orig_span),
        &LString::new("Try this:"),
        LOption::none(),
        DiffGranularity::None,
        string_to_message_data_port(LString::new("")),
    )
}

/// `@[builtin_term_elab Parser.Term.showRawTerm] def elabShowRawTerm`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.showRawTerm",
    decl = "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabShowRawTerm",
    lean_src = "Lean/Elab/RawTerm.lean:66"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabShowRawTerm",
    boxed
)]
pub fn elab_show_raw_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> TermR<Expr> {
    let old_env = m.inner().inner().env();
    let arg1 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(1));
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m,
        arg1,
        expected_type_q,
        true,
        true,
        LOption::none(),
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let raw_text = to_raw_term_text(m.inner_mut(), &old_env, &e)?;
    let ref0 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0));
    add_try_this_string(m.inner_mut(), &ref0, &raw_text, stx)?;
    Ok(e)
}

/// `@[builtin_tactic Parser.Tactic.showRawTerm] def evalShowRawTerm`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.showRawTerm",
    decl = "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.evalShowRawTerm",
    lean_src = "Lean/Elab/RawTerm.lean:73"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.evalShowRawTerm",
    boxed
)]
pub fn eval_show_raw_term(t: &mut TacticM<'_>, stx: Syntax) -> TermR<()> {
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let old_env = t.inner().inner().inner().env();
        let arg1 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(1));
        crate::tactic::elab::tactic::basic::eval_tactic(t, arg1)?;
        let mc = t.inner().inner().mctx();
        let pair = instantiate_mvars_core(mc, Expr::mvar(g));
        t.inner_mut().inner_mut().set_mctx(pair.snd().clone());
        let e = pair.fst().clone();
        let tac = if ev::has_expr_mvar(&e) {
            "refine"
        } else {
            "exact"
        };
        let raw_text = to_raw_term_text(t.inner_mut().inner_mut(), &old_env, &e)?;
        let ref0 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0));
        add_try_this_string(
            t.inner_mut().inner_mut(),
            &ref0,
            &format!("{tac} {raw_text}"),
            stx,
        )
    })
}

/// `@[builtin_command_elab Parser.Command.printRaw] def elabPrintRaw`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.printRaw",
    decl = "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabPrintRaw",
    lean_src = "Lean/Elab/RawTerm.lean:83"
)]
#[lean_obj::lean_export("_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.elabPrintRaw", boxed)]
pub fn elab_print_raw(c: &mut CommandM<'_>, stx: &Syntax) -> TermR<()> {
    let stx_c = stx.clone();
    crate::elab::command::lift_term_elab_m_with(c, |m| {
        let id_stx = slean_init::core_data::init::prelude::syntax_get_arg(&stx_c, &Nat::small(2));
        let n = crate::meta::reserved_name_action::realize_global_const_no_overload(
            m.inner_mut().core_mut(),
            id_stx,
        )?;
        let env = m.inner().inner().env();
        let Some(ci) = crate::env::environment::find_q(env, n.clone(), false)
            .get()
            .cloned()
        else {
            return Err(Exception::error(
                m.inner().inner().ref_().clone(),
                string_to_message_data_port(LString::new("unknown constant")),
            ));
        };
        let cv = crate::data::vocab::declaration::to_constant_val(&ci);
        let ty_raw = expr_to_raw(m.inner_mut(), cv.r#type(), true, 0, true)?;
        let mut msg = format!("type:\n{ty_raw}");
        if let Some(v) = crate::data::vocab::declaration::value_q(ci.clone(), true)
            .get()
            .cloned()
        {
            let v_raw = expr_to_raw(m.inner_mut(), &v, true, 0, true)?;
            msg.push_str("\nvalue:\n");
            msg.push_str(&v_raw);
        }
        crate::core::rt::log::log_info(
            m.inner_mut().inner_mut(),
            string_to_message_data_port(LString::new(&msg)),
        );
        Ok(())
    })
}

/// `Lean.Elab.RawTerm.roundtrip e maxBytes`: delab + parse + compare (modulo `mdata`).
pub fn roundtrip(m: &mut MetaM<'_>, e: &Expr, max_bytes: usize) -> TermR<Option<String>> {
    let s = match expr_to_raw(m, e, true, max_bytes, true) {
        Ok(s) => s,
        Err(ex) => return Ok(Some(format!("delab: {ex:?}"))),
    };
    let mut id_prep = |_mm: &mut MetaM<'_>, x: Expr| Ok(x);
    let r = match parse(m, &s, 0, false, &mut id_prep, false) {
        Ok(r) => r,
        Err(ex) => {
            let snip: String = s.chars().take(2000).collect();
            return Ok(Some(format!("parse: {ex:?}\n{snip}")));
        }
    };
    let stripped = strip_mdata(e);
    if expr_eqv(&r.expr, &stripped) {
        return Ok(None);
    }
    let snip: String = s.chars().take(2000).collect();
    Ok(Some(format!("mismatch\n{snip}")))
}

#[allow(dead_code)]
fn _keep_views() {
    let _: Option<ExprView> = None;
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_lean_mk_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_array";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.Delab.instInhabitedDoc.default", module = "Lean.Elab.RawTerm.Delab")] pub c_l_lean_elab_rawterm_delab_instinhabiteddoc_default "Lean.Elab.RawTerm.Delab.instInhabitedDoc.default" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.Delab.instInhabitedFrame.default", module = "Lean.Elab.RawTerm.Delab")] pub c_l_lean_elab_rawterm_delab_instinhabitedframe_default "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_0 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_1 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_2 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_2" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = boxed(0);
        let x_4 = ctor(0, [x_3.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedDoc", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instinhabiteddoc "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedDoc" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedFrame", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instinhabitedframe "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedFrame" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_34();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_0 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_0" = {
        let x_1 = s("fun");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_1" = {
        let x_1 = s("forall");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_10 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_10" = {
        let x_1 = s("as");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_11 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_11" = {
        let x_1 = s("with");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_12 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_12" = {
        let x_1 = s("return");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_13 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_13" = {
        let x_1 = s("then");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_14 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_14" = {
        let x_1 = s("else");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_15 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_15" = {
        let x_1 = s("_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_16 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_16" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_15();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_17 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_17" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_16();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_14();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_18 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_18" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_17();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_13();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_19 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_19" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_18();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_12();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_2 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_2" = {
        let x_1 = s("let");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_20 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_20" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_19();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_11();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_21 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_21" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_20();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_10();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_22 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_22" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_21();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_9();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_23 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_23" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_22();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_8();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_24 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_24" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_23();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_7();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_25 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_25" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_24();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_6();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_26 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_26" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_25();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_27 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_27" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_26();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_4();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_28 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_28" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_27();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_29 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_29" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_28();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_2();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_3 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_3" = {
        let x_1 = s("have");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_30 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_30" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_29();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_31 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_31" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_30();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_0();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_32 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_32" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_33 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_33" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_32();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_34 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_34" = {
        use lean_obj::{LString, Value as _};
        use lean_types::lean_std::data::hash_set::basic::HashSet;
        use slean_rt::containers::hash_set::HashSetExt as _;
        let mut set: HashSet<LString> = HashSet::empty();
        for kw in [
            "fun", "forall", "let", "have", "raw_let", "proj", "Sort", "Type", "Prop", "case",
            "as", "with", "return", "then", "else", "_",
        ] {
            set = set.insert(LString::new(kw));
        }
        set.into_obj()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_4 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_4" = {
        let x_1 = s("raw_let");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_5 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_5" = {
        let x_1 = s("proj");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_6 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_6" = {
        let x_1 = s("Sort");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_7 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_7" = {
        let x_1 = s("Type");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_8 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_8" = {
        let x_1 = s("Prop");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_9 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_9" = {
        let x_1 = s("case");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_0 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_0" = {
        let x_1 = s("_raw_lit");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_1" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_2 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_1();
        let x_3 = f_l_lean_expr_const_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedAppSeg.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedappseg_default "Lean.Elab.RawTerm.instInhabitedAppSeg.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_0 "Lean.Elab.RawTerm.instInhabitedAppSeg.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_1 "Lean.Elab.RawTerm.instInhabitedAppSeg.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_0();
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_3 = boxed(0);
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedBinder.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedbinder_default "Lean.Elab.RawTerm.instInhabitedBinder.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_3();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_0 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_0" = {
        let x_1 = s("_inhabitedExprDummy");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_1 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_1();
        let x_3 = f_l_lean_expr_const_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_3 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_3" = {
        let x_1 = 0u8;
        let x_2 = 0u8;
        let x_3 = boxed(0);
        let x_4 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_5 = boxed(0);
        let x_6 = ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_3.clone()], 2).u8(0, x_2).u8(1, x_1).finish();
        x_6
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedholeteleentry_default "Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedholeteleentry_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedholeteleentry_default_closed_0 "Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedAppSeg", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedappseg "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedAppSeg" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedBinder", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedbinder "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedBinder" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedHoleTeleEntry", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedholeteleentry "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedHoleTeleEntry" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedholeteleentry_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instanceOf._boxed_const_1", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instanceof_boxed_const_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instanceOf._boxed_const_1" = {
        use lean_obj::Value as _;
        use lean_types::BoxedApi as _;
        lean_types::Boxed::new(1usize).into_obj()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.Delab.instInhabitedLitPos.default", module = "Lean.Elab.RawTerm.Delab")] pub c_l_lean_elab_rawterm_delab_instinhabitedlitpos_default "Lean.Elab.RawTerm.Delab.instInhabitedLitPos.default" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedlitpos_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedlitpos_default_closed_0 "Lean.Elab.RawTerm.Delab.instInhabitedLitPos.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
}
