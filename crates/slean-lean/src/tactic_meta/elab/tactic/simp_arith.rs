//! Port of Lean v4.36.0's `Lean.Elab.Tactic.SimpArith` (Lean/Elab/Tactic/SimpArith.lean): the
//! deprecated `simp_arith` family, which suggest `simp +arith` (and `+decide`) and fail.

use crate::core::rt::core_m::CoreOps as _;
use crate::tactic::syntax;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
};
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    N_ARITH = "arith",
    N_DECIDE = "decide",
    TACTIC = "tactic",
    K_SIMP = "Lean.Parser.Tactic.simp",
    K_SIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAutoUnfold",
    K_SIMP_ALL = "Lean.Parser.Tactic.simpAll",
    K_SIMP_ALL_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAllAutoUnfold",
}

/// `addConfigItem stx item`: `item` put first in `stx`'s `optConfig`.
fn add_config_item(stx: &Syntax, item: Syntax) -> Syntax {
    let opt_config = syntax::arg(stx, 1);
    // `optConfig.modifyArg 0 fun arg => mkNullNode (#[item] ++ arg.getArgs)`
    let opt_config = if syntax::num_args(&opt_config) > 0 {
        let arg = syntax::arg(&opt_config, 0);
        let mut args = vec![item];
        args.extend(syntax::args(&arg).iter().cloned());
        syntax::set_arg(opt_config, 0, syntax::mk_null_node(args))
    } else {
        opt_config
    };
    syntax::set_arg(stx.clone(), 1, opt_config)
}

/// `(Lean.Parser.Tactic.configItem| +$name)`, hygiene off.
fn pos_config_item(c: &CoreM<'_>, name: &Name, text: &str) -> Syntax {
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&c.ref_(), false);
    let id = Syntax::ident(
        info.clone(),
        crate::tactic::quote::raw_substring(text),
        name.clone(),
        lean_types::List::nil(),
    );
    Syntax::node(
        info.clone(),
        CONFIG_ITEM.get().clone(),
        LArray::from_vec(vec![Syntax::node(
            info.clone(),
            POS_CONFIG_ITEM.get().clone(),
            LArray::from_vec(vec![Syntax::atom(info, LString::new("+")), id]),
        )]),
    )
}

/// `addArith stx`: `+arith` added to the configuration.
fn add_arith(c: &CoreM<'_>, stx: &Syntax) -> Syntax {
    add_config_item(stx, pos_config_item(c, N_ARITH.get(), "arith"))
}

/// `addDecide stx`: `+decide` added to the configuration.
fn add_decide(c: &CoreM<'_>, stx: &Syntax) -> Syntax {
    add_config_item(stx, pos_config_item(c, N_DECIDE.get(), "decide"))
}

/// `setKind stx str kind`: `stx` as a `kind` node whose first atom reads `str`.
fn set_kind(stx: &Syntax, s: &str, kind: &Name) -> Syntax {
    let stx = slean_init::core_data::init::prelude::syntax_set_kind(stx.clone(), kind.clone());
    syntax::set_arg(stx, 0, syntax::atom(s))
}

/// `addSuggestions stx tokenNew kindNew`: "Try these:" `tokenNew +arith ...` and
/// `tokenNew +arith +decide ...`.
fn add_suggestions(m: &mut MetaM<'_>, stx: &Syntax, token_new: &str, kind_new: &Name) -> Res<()> {
    let stx2 = set_kind(stx, token_new, kind_new);
    let stx2 = slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx2);
    let s1 = TSyntax::from_obj(add_arith(m.inner(), &stx2).into_obj());
    let s2 = TSyntax::from_obj(add_arith(m.inner(), &add_decide(m.inner(), &stx2)).into_obj());
    let sugg = |s: TSyntax| {
        Suggestion::mk(
            SuggestionText::tsyntax(TACTIC.get().clone(), s),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        )
    };
    let r#ref = m.inner().ref_();
    crate::tactic_meta::meta::tactic::try_this::add_suggestions(
        m.inner_mut(),
        &syntax::arg(stx, 0),
        &LArray::from_vec(vec![sugg(s1), sugg(s2)]),
        lean_types::Option::some(r#ref),
        &LString::new("Try these:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::None,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

fn deprecated(t: &mut TacticM<'_>, stx: &Syntax, token: &str, kind: &Name, msg: &str) -> Res<()> {
    add_suggestions(t.inner_mut().inner_mut(), stx, token, kind)?;
    crate::tactic_meta::helpers::throw_error_meta(
        t.inner_mut().inner_mut(),
        crate::core::rt::message::of_str(msg),
    )
}

/// `evalSimpArith`.
pub fn eval_simp_arith(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    deprecated(
        t,
        stx,
        "simp",
        K_SIMP.get(),
        "`simp_arith` has been deprecated. It was a shorthand for `simp +arith +decide`, but most of the time, `+decide` was redundant since simprocs have been implemented.",
    )
}

/// `evalSimpArithBang`.
pub fn eval_simp_arith_bang(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    deprecated(
        t,
        stx,
        "simp!",
        K_SIMP_AUTO_UNFOLD.get(),
        "`simp_arith!` has been deprecated. It was a shorthand for `simp! +arith +decide`, but most of the time, `+decide` was redundant since simprocs have been implemented.",
    )
}

/// `evalSimpAllArith`.
pub fn eval_simp_all_arith(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    deprecated(
        t,
        stx,
        "simp_all",
        K_SIMP_ALL.get(),
        "`simp_all_arith` has been deprecated. It was a shorthand for `simp_all +arith +decide`, but most of the time, `+decide` was redundant since simprocs have been implemented.",
    )
}

/// `evalSimpAllArithBang`.
pub fn eval_simp_all_arith_bang(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    deprecated(
        t,
        stx,
        "simp_all!",
        K_SIMP_ALL_AUTO_UNFOLD.get(),
        "`simp_all_arith!` has been deprecated. It was a shorthand for `simp_all! +arith +decide`, but most of the time, `+decide` was redundant since simprocs have been implemented.",
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpArith",
        decl = "Lean.Elab.Tactic.evalSimpArith",
        lean_src = "Lean/Elab/Tactic/SimpArith.lean:40"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpArith", boxed)]
    pub fn eval_simp_arith(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_simp_arith(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpArithBang",
        decl = "Lean.Elab.Tactic.evalSimpArithBang",
        lean_src = "Lean/Elab/Tactic/SimpArith.lean:44"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpArithBang", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_simp_arith_bang(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_simp_arith_bang(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpAllArith",
        decl = "Lean.Elab.Tactic.evalSimpAllArith",
        lean_src = "Lean/Elab/Tactic/SimpArith.lean:48"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpAllArith", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_simp_all_arith(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_simp_all_arith(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpAllArithBang",
        decl = "Lean.Elab.Tactic.evalSimpAllArithBang",
        lean_src = "Lean/Elab/Tactic/SimpArith.lean:52"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpAllArithBang", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_simp_all_arith_bang(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_simp_all_arith_bang(t, &stx)
    }

    #[allow(dead_code)]
    fn _unused(_: SourceInfo) {}
}
