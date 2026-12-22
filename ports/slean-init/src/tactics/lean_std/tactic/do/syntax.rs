//! Port of Lean v4.35.0's `src/Std/Tactic/Do/Syntax.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `MCasesPat.parse` and `MRefinePat.parse`, the proof mode's patterns read off their syntax
//! (`mcases`, `mintro`, `mrefine`, `mexists`).

use crate::core_data::init::meta::defs::{expand_macros_with, not_by_tactic, syntax_get_sep_args};
use crate::core_data::init::prelude::syntax_get_arg;
use lean_obj::{LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{
    Context as MacroContext, Exception as MacroException, ExceptionApi, Name, NameApi,
    Result as EStateResult, ResultApi, ResultView, State as MacroState, Syntax, SyntaxView,
    TSyntax, TSyntaxApi,
};
use lean_types::lean_std::tactic::r#do::syntax::{
    MCasesPat, MCasesPatApi, MRefinePat, MRefinePatApi,
};
use lean_types::{List, ListApi};

type MacroResult<T> = EStateResult<MacroException, MacroState, T>;

fn tactic_kind(s: &str) -> Name {
    ["Lean", "Parser", "Tactic", s]
        .iter()
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

macro_rules! kinds {
    ($($id:ident = $s:literal;)*) => {
        $(static $id: LeanLazy<Name> = LeanLazy::new(|| tactic_kind($s));)*
    };
}

static BINDER_IDENT: LeanLazy<Name> = LeanLazy::new(|| {
    let lean = Name::str(Name::anonymous(), LString::new("Lean"));
    Name::str(lean, LString::new("binderIdent"))
});

kinds! {
    CASES_ONE = "mcasesPat_";
    CASES_CLEAR = "mcasesPat-";
    CASES_TUPLE = "mcasesPat⟨_⟩";
    CASES_PURE = "mcasesPat⌜_⌝";
    CASES_STATEFUL = "mcasesPat□_";
    CASES_PAREN = "mcasesPat(_)";
    CASES_ALTS = "mcasesPatAlts";
    REFINE_ONE = "mrefinePat_";
    REFINE_HOLE = "mrefinePat?_";
    REFINE_TUPLE = "mrefinePat⟨_⟩";
    REFINE_PURE = "mrefinePat⌜_⌝";
    REFINE_STATEFUL = "mrefinePat□_";
    REFINE_PAREN = "mrefinePat(_)";
    REFINE_PATS = "mrefinePats";
}

/// Whether `stx` is a node of kind `k`: what a quotation pattern of that syntax checks. A partial
/// node the parser's error recovery leaves is one, its absent arguments `missing` (spec 023 FR93).
fn is_kind(stx: &Syntax, k: &'static LeanLazy<Name>) -> bool {
    matches!(stx.view(), SyntaxView::Node { kind, .. } if kind == k.get())
}

/// `stx[i]`, `missing` when absent.
fn arg(stx: &Syntax, i: usize) -> Syntax {
    syntax_get_arg(stx, &Nat::small(i))
}

/// `stx[i]` as the `TSyntax` a pattern binds.
fn tsyntax(stx: &Syntax, i: usize) -> TSyntax {
    TSyntax::mk(arg(stx, i))
}

/// `args.mapM f |>.map (·.toList)`: every element's pattern, or none if one has none.
fn map_all<T>(args: &lean_obj::LArray<Syntax>, f: impl Fn(&Syntax) -> Option<T>) -> Option<Vec<T>> {
    args.iter().map(f).collect()
}

/// `MCasesPat.parse.go`.
fn cases_go(stx: &Syntax) -> Option<MCasesPat> {
    if is_kind(stx, &CASES_ONE) && is_kind(&arg(stx, 0), &BINDER_IDENT) {
        Some(MCasesPat::one(tsyntax(stx, 0)))
    } else if is_kind(stx, &CASES_CLEAR) {
        Some(MCasesPat::clear())
    } else if is_kind(stx, &CASES_TUPLE) {
        let args = map_all(&syntax_get_sep_args(&arg(stx, 1)), cases_go_alts)?;
        Some(MCasesPat::tuple(List::from_vec(args)))
    } else if is_kind(stx, &CASES_PURE) {
        Some(MCasesPat::pure(tsyntax(stx, 1)))
    } else if is_kind(stx, &CASES_STATEFUL) {
        Some(MCasesPat::stateful(tsyntax(stx, 1)))
    } else if is_kind(stx, &CASES_PAREN) {
        cases_go_alts(&arg(stx, 1))
    } else {
        None
    }
}

/// `MCasesPat.parse.goAlts`: one alternative is that pattern, several are `.alts`.
fn cases_go_alts(stx: &Syntax) -> Option<MCasesPat> {
    if !is_kind(stx, &CASES_ALTS) {
        return None;
    }
    let args = syntax_get_sep_args(&arg(stx, 0));
    if let [only] = args.as_slice() {
        return cases_go(only);
    }
    Some(MCasesPat::alts(List::from_vec(map_all(&args, cases_go)?)))
}

/// `MRefinePat.parse.go`.
fn refine_go(stx: &Syntax) -> Option<MRefinePat> {
    if is_kind(stx, &REFINE_ONE) && is_kind(&arg(stx, 0), &BINDER_IDENT) {
        Some(MRefinePat::one(tsyntax(stx, 0)))
    } else if is_kind(stx, &REFINE_HOLE) {
        Some(MRefinePat::hole(tsyntax(stx, 1)))
    } else if is_kind(stx, &REFINE_TUPLE) && is_kind(&arg(stx, 1), &REFINE_PATS) {
        let args = map_all(&syntax_get_sep_args(&arg(&arg(stx, 1), 0)), refine_go)?;
        Some(MRefinePat::tuple(List::from_vec(args)))
    } else if is_kind(stx, &REFINE_PURE) {
        Some(MRefinePat::pure(tsyntax(stx, 1)))
    } else if is_kind(stx, &REFINE_STATEFUL) {
        Some(MRefinePat::stateful(tsyntax(stx, 1)))
    } else if is_kind(stx, &REFINE_PAREN) {
        refine_go(&arg(stx, 1))
    } else {
        None
    }
}

/// `match go ⟨← expandMacros pat⟩ with | none => Macro.throwUnsupported | some pat => return pat`.
fn parse_with<T: Value>(
    pat: TSyntax,
    go: impl Fn(&Syntax) -> Option<T>,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<T> {
    let r = expand_macros_with(pat.raw().clone(), &not_by_tactic, ctx, s);
    let (stx, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        _ => return MacroResult::from_obj(r.into_obj()),
    };
    match go(&stx) {
        Some(p) => MacroResult::ok(p, s),
        None => MacroResult::error(MacroException::unsupported_syntax(), s),
    }
}

/// `Lean.Parser.Tactic.MCasesPat.parse`.
#[lean_obj::lean_export("Lean.Parser.Tactic.MCasesPat.parse", boxed)]
pub fn m_cases_pat_parse(
    pat: TSyntax,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<MCasesPat> {
    parse_with(pat, cases_go, ctx, s)
}

/// `Lean.Parser.Tactic.MRefinePat.parse`.
#[lean_obj::lean_export("Lean.Parser.Tactic.MRefinePat.parse", boxed)]
pub fn m_refine_pat_parse(
    pat: TSyntax,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<MRefinePat> {
    parse_with(pat, refine_go, ctx, s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::LArray;
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    use lean_types::lean_std::tactic::r#do::syntax::{MCasesPatView, MRefinePatView};

    fn mk(k: &'static LeanLazy<Name>, args: Vec<Syntax>) -> Syntax {
        Syntax::node(SourceInfo::none(), k.get().clone(), LArray::from_vec(args))
    }

    fn atom(s: &str) -> Syntax {
        Syntax::atom(SourceInfo::none(), LString::new(s))
    }

    fn null(args: Vec<Syntax>) -> Syntax {
        let null = Name::str(Name::anonymous(), LString::new("null"));
        Syntax::node(SourceInfo::none(), null, LArray::from_vec(args))
    }

    /// A `binderIdent`.
    fn h() -> Syntax {
        mk(&BINDER_IDENT, vec![atom("h")])
    }

    fn shape(p: &MCasesPat) -> String {
        let list = |args: &List<MCasesPat>| args.iter().map(shape).collect::<Vec<_>>().join(" ");
        match p.view() {
            MCasesPatView::One { .. } => "one".into(),
            MCasesPatView::Clear => "clear".into(),
            MCasesPatView::Tuple { args } => format!("tuple[{}]", list(args)),
            MCasesPatView::Alts { args } => format!("alts[{}]", list(args)),
            MCasesPatView::Pure { .. } => "pure".into(),
            MCasesPatView::Stateful { .. } => "stateful".into(),
        }
    }

    fn rshape(p: &MRefinePat) -> String {
        match p.view() {
            MRefinePatView::One { .. } => "one".into(),
            MRefinePatView::Tuple { args } => {
                let parts: Vec<String> = args.iter().map(rshape).collect();
                format!("tuple[{}]", parts.join(" "))
            }
            MRefinePatView::Pure { .. } => "pure".into(),
            MRefinePatView::Stateful { .. } => "stateful".into(),
            MRefinePatView::Hole { .. } => "hole".into(),
        }
    }

    /// spec 002 FR29: `MCasesPat.parse.go` and `MRefinePat.parse.go` read the proof mode's
    /// patterns off their syntax as Std.Tactic.Do.Syntax's quotation patterns do: a one-element
    /// alternative is that element, several are `.alts`, and syntax of another kind is none.
    #[test]
    fn the_proof_mode_patterns_read_as_lean_reads_them() {
        let one = || mk(&CASES_ONE, vec![h()]);
        let clear = || mk(&CASES_CLEAR, vec![atom("-")]);
        let alts = |ps: Vec<Syntax>| {
            let mut args = Vec::new();
            for (i, p) in ps.into_iter().enumerate() {
                if i > 0 {
                    args.push(atom("|"));
                }
                args.push(p);
            }
            mk(&CASES_ALTS, vec![null(args)])
        };
        let tuple = mk(
            &CASES_TUPLE,
            vec![
                atom("⟨"),
                null(vec![alts(vec![one()]), atom(","), alts(vec![clear()])]),
                atom("⟩"),
            ],
        );
        assert_eq!(
            cases_go(&tuple).map(|p| shape(&p)).as_deref(),
            Some("tuple[one clear]")
        );
        let paren = mk(
            &CASES_PAREN,
            vec![atom("("), alts(vec![one(), clear()]), atom(")")],
        );
        assert_eq!(
            cases_go(&paren).map(|p| shape(&p)).as_deref(),
            Some("alts[one clear]")
        );
        let pure = mk(&CASES_PURE, vec![atom("⌜"), h(), atom("⌝")]);
        assert_eq!(cases_go(&pure).map(|p| shape(&p)).as_deref(), Some("pure"));
        let stateful = mk(&CASES_STATEFUL, vec![atom("□"), h()]);
        assert_eq!(
            cases_go(&stateful).map(|p| shape(&p)).as_deref(),
            Some("stateful")
        );
        assert!(cases_go(&h()).is_none());
        // spec 023 FR93: a partial node, as the parser leaves it, still has its kind.
        let partial = mk(&CASES_PURE, vec![atom("⌜"), h()]);
        assert_eq!(
            cases_go(&partial).map(|p| shape(&p)).as_deref(),
            Some("pure")
        );
        // An argument of another kind makes the whole tuple none.
        let bad = mk(&CASES_TUPLE, vec![atom("⟨"), null(vec![one()]), atom("⟩")]);
        assert!(cases_go(&bad).is_none());

        let rone = || mk(&REFINE_ONE, vec![h()]);
        let hole = mk(&REFINE_HOLE, vec![atom("?"), h()]);
        let rtuple = mk(
            &REFINE_TUPLE,
            vec![
                atom("⟨"),
                mk(&REFINE_PATS, vec![null(vec![rone(), atom(","), hole])]),
                atom("⟩"),
            ],
        );
        assert_eq!(
            refine_go(&rtuple).map(|p| rshape(&p)).as_deref(),
            Some("tuple[one hole]")
        );
        let rparen = mk(&REFINE_PAREN, vec![atom("("), rone(), atom(")")]);
        assert_eq!(
            refine_go(&rparen).map(|p| rshape(&p)).as_deref(),
            Some("one")
        );
        let rpure = mk(&REFINE_PURE, vec![atom("⌜"), h(), atom("⌝")]);
        assert_eq!(
            refine_go(&rpure).map(|p| rshape(&p)).as_deref(),
            Some("pure")
        );
        assert!(refine_go(&clear()).is_none());
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::global! {
        pub static G_L_LEAN_CDOTTK: lean_obj::Obj = "l_Lean_cdotTk";
        pub static G_L_LEAN_BINDERIDENT: lean_obj::Obj = "l_Lean_binderIdent";
        pub static G_L_LEAN_PARSER_TACTIC_CASEARG: lean_obj::Obj = "l_Lean_Parser_Tactic_caseArg";
        pub static G_L_LEAN_PARSER_TACTIC_INVARIANTALTS: lean_obj::Obj = "l_Lean_Parser_Tactic_invariantAlts";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPERASE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpErase";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPLEMMA: lean_obj::Obj = "l_Lean_Parser_Tactic_simpLemma";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPSTAR: lean_obj::Obj = "l_Lean_Parser_Tactic_simpStar";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.mcasesPat", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_category_mcasespat "Lean.Parser.Category.mcasesPat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.mintroPat", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_category_mintropat "Lean.Parser.Category.mintroPat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.mrefinePat", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_category_mrefinepat "Lean.Parser.Category.mrefinePat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.mrevertPat", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_category_mrevertpat "Lean.Parser.Category.mrevertPat" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.massumption", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_massumption "Lean.Parser.Tactic.massumption" = {
        let v3821_x_1 = 0u8;
        let v3821_x_2 = c_l_lean_parser_tactic_massumption_closed_3();
        let v3822_x_1 = ctor(6, [v3821_x_2.clone()], 1).u8(0, v3821_x_1).finish();
        let v3822_x_2 = nat(1024);
        let v3820_x_1 = c_l_lean_parser_tactic_massumption_closed_3();
        let v3820_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3820_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3820_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3822_x_3 = f_l_lean_name_mkstr4(v3820_x_4.clone(), v3820_x_3.clone(), v3820_x_2.clone(), v3820_x_1.clone());
        ctor(3, [v3822_x_3.clone(), v3822_x_2.clone(), v3822_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_massumption_closed_0 "Lean.Parser.Tactic.massumption._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_massumption_closed_1 "Lean.Parser.Tactic.massumption._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_massumption_closed_2 "Lean.Parser.Tactic.massumption._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_massumption_closed_3 "Lean.Parser.Tactic.massumption._closed_3" = { s("massumption") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcases", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcases "Lean.Parser.Tactic.mcases" = {
        let v3833_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_8();
        let v3831_x_1 = s(" with ");
        let v3832_x_1 = ctor(5, [v3831_x_1.clone()], 0).finish();
        let v3829_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v3829_x_2 = c_l_lean_parser_tactic_mcases_closed_2();
        let v3829_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3832_x_2 = ctor(2, [v3829_x_3.clone(), v3829_x_2.clone(), v3829_x_1.clone()], 0).finish();
        let v3832_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3833_x_2 = ctor(2, [v3832_x_3.clone(), v3832_x_2.clone(), v3832_x_1.clone()], 0).finish();
        let v3833_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3834_x_1 = ctor(2, [v3833_x_3.clone(), v3833_x_2.clone(), v3833_x_1.clone()], 0).finish();
        let v3834_x_2 = nat(1022);
        let v3828_x_1 = c_l_lean_parser_tactic_mcases_closed_0();
        let v3828_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3828_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3828_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3834_x_3 = f_l_lean_name_mkstr4(v3828_x_4.clone(), v3828_x_3.clone(), v3828_x_2.clone(), v3828_x_1.clone());
        ctor(3, [v3834_x_3.clone(), v3834_x_2.clone(), v3834_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcases_closed_0 "Lean.Parser.Tactic.mcases._closed_0" = { s("mcases") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcases_closed_2 "Lean.Parser.Tactic.mcases._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mcases_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcaseserror "Lean.Parser.Tactic.mcasesError" = {
        let v3837_x_1 = c_l_lean_parser_tactic_mcases_closed_2();
        let v3837_x_2 = nat(1024);
        let v3836_x_1 = s("mcasesError");
        let v3836_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3836_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3836_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3837_x_3 = f_l_lean_name_mkstr4(v3836_x_4.clone(), v3836_x_3.clone(), v3836_x_2.clone(), v3836_x_1.clone());
        ctor(3, [v3837_x_3.clone(), v3837_x_2.clone(), v3837_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat "Lean.Parser.Tactic.mcasesPat_" = {
        let v3845_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3845_x_2 = nat(1022);
        let v3844_x_1 = s("mcasesPat_");
        let v3844_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3844_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3844_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3845_x_3 = f_l_lean_name_mkstr4(v3844_x_4.clone(), v3844_x_3.clone(), v3844_x_2.clone(), v3844_x_1.clone());
        ctor(3, [v3845_x_3.clone(), v3845_x_2.clone(), v3845_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat.quot", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_quot "Lean.Parser.Tactic.mcasesPat.quot" = {
        let v3847_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_9();
        let v3847_x_2 = c_l_lean_parser_tactic_mcasespat_quot_closed_8();
        let v3847_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3848_x_1 = ctor(2, [v3847_x_3.clone(), v3847_x_2.clone(), v3847_x_1.clone()], 0).finish();
        let v3853_x_1 = s("`(mcasesPat| ");
        let v3848_x_2 = ctor(5, [v3853_x_1.clone()], 0).finish();
        let v3848_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3849_x_1 = ctor(2, [v3848_x_3.clone(), v3848_x_2.clone(), v3848_x_1.clone()], 0).finish();
        let v3849_x_2 = nat(1024);
        let v3851_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_1();
        let v3851_x_2 = c_l_lean_parser_tactic_mcasespat_quot_closed_3();
        let v3849_x_3 = f_l_lean_name_mkstr2(v3851_x_2.clone(), v3851_x_1.clone());
        let v3850_x_1 = ctor(3, [v3849_x_3.clone(), v3849_x_2.clone(), v3849_x_1.clone()], 0).finish();
        let v3850_x_2 = nat(1024);
        let v3850_x_3 = c_l_lean_parser_tactic_mcasespat_quot_closed_2();
        ctor(3, [v3850_x_3.clone(), v3850_x_2.clone(), v3850_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_quot_closed_1 "Lean.Parser.Tactic.mcasesPat.quot._closed_1" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_quot_closed_2 "Lean.Parser.Tactic.mcasesPat.quot._closed_2" = {
        let x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_1();
        let x_2 = s("Term");
        let x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_quot_closed_3 "Lean.Parser.Tactic.mcasesPat.quot._closed_3" = { s("mcasesPat") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_quot_closed_8 "Lean.Parser.Tactic.mcasesPat.quot._closed_8" = {
        let x_1 = nat(0);
        let v3854_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_3();
        let x_2 = f_l_lean_name_mkstr1(v3854_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_quot_closed_9 "Lean.Parser.Tactic.mcasesPat.quot._closed_9" = { let x_1 = s(")"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat⌜_⌝", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_u231c_u231d "Lean.Parser.Tactic.«mcasesPat⌜_⌝»" = {
        let v3861_x_1 = s("⌝");
        let v3862_x_1 = ctor(5, [v3861_x_1.clone()], 0).finish();
        let v3859_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3858_x_1 = s("⌜");
        let v3859_x_2 = ctor(5, [v3858_x_1.clone()], 0).finish();
        let v3859_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3862_x_2 = ctor(2, [v3859_x_3.clone(), v3859_x_2.clone(), v3859_x_1.clone()], 0).finish();
        let v3862_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3863_x_1 = ctor(2, [v3862_x_3.clone(), v3862_x_2.clone(), v3862_x_1.clone()], 0).finish();
        let v3863_x_2 = nat(1024);
        let v3856_x_1 = s("mcasesPat⌜_⌝");
        let v3856_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3856_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3856_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3863_x_3 = f_l_lean_name_mkstr4(v3856_x_4.clone(), v3856_x_3.clone(), v3856_x_2.clone(), v3856_x_1.clone());
        ctor(3, [v3863_x_3.clone(), v3863_x_2.clone(), v3863_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat□_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_u25a1 "Lean.Parser.Tactic.«mcasesPat□_»" = {
        let v3868_x_1 = c_l_lean_parser_tactic_mcasespat_u25a1_00_closed_4();
        let v3868_x_2 = nat(1022);
        let v3865_x_1 = s("mcasesPat□_");
        let v3865_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3865_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3865_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3868_x_3 = f_l_lean_name_mkstr4(v3865_x_4.clone(), v3865_x_3.clone(), v3865_x_2.clone(), v3865_x_1.clone());
        ctor(3, [v3868_x_3.clone(), v3868_x_2.clone(), v3868_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_u25a1_00_closed_4 "Lean.Parser.Tactic.«mcasesPat□_»._closed_4" = {
        let x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3867_x_1 = s("□");
        let x_2 = ctor(5, [v3867_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat#_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_x23 "Lean.Parser.Tactic.«mcasesPat#_»" = {
        let v3873_x_1 = c_l_lean_parser_tactic_mcasespat_x23_00_closed_4();
        let v3873_x_2 = nat(1022);
        let v3870_x_1 = s("mcasesPat#_");
        let v3870_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3870_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3870_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3873_x_3 = f_l_lean_name_mkstr4(v3870_x_4.clone(), v3870_x_3.clone(), v3870_x_2.clone(), v3870_x_1.clone());
        ctor(3, [v3873_x_3.clone(), v3873_x_2.clone(), v3873_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_x23_00_closed_4 "Lean.Parser.Tactic.«mcasesPat#_»._closed_4" = {
        let x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3872_x_1 = s("#");
        let x_2 = ctor(5, [v3872_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat%_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_x25 "Lean.Parser.Tactic.«mcasesPat%_»" = {
        let v3877_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3877_x_2 = c_l_lean_parser_tactic_mcasespat_x25_00_closed_3();
        let v3877_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3878_x_1 = ctor(2, [v3877_x_3.clone(), v3877_x_2.clone(), v3877_x_1.clone()], 0).finish();
        let v3878_x_2 = nat(1022);
        let v3875_x_1 = s("mcasesPat%_");
        let v3875_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3875_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3875_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3878_x_3 = f_l_lean_name_mkstr4(v3875_x_4.clone(), v3875_x_3.clone(), v3875_x_2.clone(), v3875_x_1.clone());
        ctor(3, [v3878_x_3.clone(), v3878_x_2.clone(), v3878_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespat_x25_00_closed_3 "Lean.Parser.Tactic.«mcasesPat%_»._closed_3" = { let x_1 = s("%"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPat-", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespat_x2d "Lean.Parser.Tactic.«mcasesPat-»" = {
        let v3882_x_1 = s("-");
        let v3883_x_1 = ctor(5, [v3882_x_1.clone()], 0).finish();
        let v3883_x_2 = nat(1024);
        let v3880_x_1 = s("mcasesPat-");
        let v3880_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3880_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3880_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3883_x_3 = f_l_lean_name_mkstr4(v3880_x_4.clone(), v3880_x_3.clone(), v3880_x_2.clone(), v3880_x_1.clone());
        ctor(3, [v3883_x_3.clone(), v3883_x_2.clone(), v3883_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesPatAlts", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mcasespatalts "Lean.Parser.Tactic.mcasesPatAlts" = {
        let v3885_x_1 = 0u8;
        let v3885_x_2 = c_l_lean_parser_tactic_mcasespatalts_closed_3();
        let v3885_x_3 = c_l_lean_parser_tactic_mcasespatalts_closed_2();
        let v3885_x_4 = c_l_lean_parser_tactic_mcasespat_quot_closed_8();
        let v3886_x_1 = ctor(11, [v3885_x_4.clone(), v3885_x_3.clone(), v3885_x_2.clone()], 1).u8(0, v3885_x_1).finish();
        let v3884_x_1 = c_l_lean_parser_tactic_mcasespatalts_closed_0();
        let v3884_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3884_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3884_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3886_x_2 = f_l_lean_name_mkstr4(v3884_x_4.clone(), v3884_x_3.clone(), v3884_x_2.clone(), v3884_x_1.clone());
        let v3886_x_3 = c_l_lean_parser_tactic_mcasespatalts_closed_0();
        ctor(9, [v3886_x_3.clone(), v3886_x_2.clone(), v3886_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespatalts_closed_0 "Lean.Parser.Tactic.mcasesPatAlts._closed_0" = { s("mcasesPatAlts") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespatalts_closed_2 "Lean.Parser.Tactic.mcasesPatAlts._closed_2" = { s(" | ") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mcasespatalts_closed_3 "Lean.Parser.Tactic.mcasesPatAlts._closed_3" = {
        let x_1 = c_l_lean_parser_tactic_mcasespatalts_closed_2();
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mclear", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mclear "Lean.Parser.Tactic.mclear" = {
        let v3889_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v3894_x_1 = c_l_lean_parser_tactic_mclear_closed_7();
        let v3894_x_2 = c_l_lean_parser_tactic_mclear_closed_4();
        let v3894_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3889_x_2 = ctor(2, [v3894_x_3.clone(), v3894_x_2.clone(), v3894_x_1.clone()], 0).finish();
        let v3889_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3890_x_1 = ctor(2, [v3889_x_3.clone(), v3889_x_2.clone(), v3889_x_1.clone()], 0).finish();
        let v3890_x_2 = nat(1022);
        let v3887_x_1 = c_l_lean_parser_tactic_mclear_closed_0();
        let v3887_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3887_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3887_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3890_x_3 = f_l_lean_name_mkstr4(v3887_x_4.clone(), v3887_x_3.clone(), v3887_x_2.clone(), v3887_x_1.clone());
        ctor(3, [v3890_x_3.clone(), v3890_x_2.clone(), v3890_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mclear_closed_0 "Lean.Parser.Tactic.mclear._closed_0" = { s("mclear") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mclear_closed_11 "Lean.Parser.Tactic.mclear._closed_11" = {
        let v3888_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v3888_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mclear_closed_3 "Lean.Parser.Tactic.mclear._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mclear_closed_4 "Lean.Parser.Tactic.mclear._closed_4" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mclear_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mclear_closed_7 "Lean.Parser.Tactic.mclear._closed_7" = {
        let v3893_x_1 = s("colGt");
        let x_1 = f_l_lean_name_mkstr1(v3893_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mclearError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mclearerror "Lean.Parser.Tactic.mclearError" = {
        let v3898_x_1 = c_l_lean_parser_tactic_mclear_closed_4();
        let v3898_x_2 = nat(1024);
        let v3897_x_1 = s("mclearError");
        let v3897_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3897_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3897_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3898_x_3 = f_l_lean_name_mkstr4(v3897_x_4.clone(), v3897_x_3.clone(), v3897_x_2.clone(), v3897_x_1.clone());
        ctor(3, [v3898_x_3.clone(), v3898_x_2.clone(), v3898_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mconstructor", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mconstructor "Lean.Parser.Tactic.mconstructor" = {
        let v3905_x_1 = 0u8;
        let v3905_x_2 = c_l_lean_parser_tactic_mconstructor_closed_0();
        let v3906_x_1 = ctor(6, [v3905_x_2.clone()], 1).u8(0, v3905_x_1).finish();
        let v3906_x_2 = nat(1024);
        let v3904_x_1 = c_l_lean_parser_tactic_mconstructor_closed_0();
        let v3904_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3904_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3904_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3906_x_3 = f_l_lean_name_mkstr4(v3904_x_4.clone(), v3904_x_3.clone(), v3904_x_2.clone(), v3904_x_1.clone());
        ctor(3, [v3906_x_3.clone(), v3906_x_2.clone(), v3906_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mconstructor_closed_0 "Lean.Parser.Tactic.mconstructor._closed_0" = { s("mconstructor") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mdup", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mdup "Lean.Parser.Tactic.mdup" = {
        let v3917_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v3916_x_1 = c_l_lean_parser_tactic_mdup_closed_5();
        let v3914_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v3913_x_1 = 0u8;
        let v3913_x_2 = c_l_lean_parser_tactic_mdup_closed_0();
        let v3914_x_2 = ctor(6, [v3913_x_2.clone()], 1).u8(0, v3913_x_1).finish();
        let v3914_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3916_x_2 = ctor(2, [v3914_x_3.clone(), v3914_x_2.clone(), v3914_x_1.clone()], 0).finish();
        let v3916_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3917_x_2 = ctor(2, [v3916_x_3.clone(), v3916_x_2.clone(), v3916_x_1.clone()], 0).finish();
        let v3917_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3918_x_1 = ctor(2, [v3917_x_3.clone(), v3917_x_2.clone(), v3917_x_1.clone()], 0).finish();
        let v3918_x_2 = nat(1022);
        let v3912_x_1 = c_l_lean_parser_tactic_mdup_closed_0();
        let v3912_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3912_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3912_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3918_x_3 = f_l_lean_name_mkstr4(v3912_x_4.clone(), v3912_x_3.clone(), v3912_x_2.clone(), v3912_x_1.clone());
        ctor(3, [v3918_x_3.clone(), v3918_x_2.clone(), v3918_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mdup_closed_0 "Lean.Parser.Tactic.mdup._closed_0" = { s("mdup") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mdup_closed_5 "Lean.Parser.Tactic.mdup._closed_5" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexact", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mexact "Lean.Parser.Tactic.mexact" = {
        let v3922_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v3920_x_1 = c_l_lean_parser_tactic_mclear_closed_7();
        let v3920_x_2 = c_l_lean_parser_tactic_mexact_closed_2();
        let v3920_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3922_x_2 = ctor(2, [v3920_x_3.clone(), v3920_x_2.clone(), v3920_x_1.clone()], 0).finish();
        let v3922_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3923_x_1 = ctor(2, [v3922_x_3.clone(), v3922_x_2.clone(), v3922_x_1.clone()], 0).finish();
        let v3923_x_2 = nat(1022);
        let v3919_x_1 = c_l_lean_parser_tactic_mexact_closed_0();
        let v3919_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3919_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3919_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3923_x_3 = f_l_lean_name_mkstr4(v3919_x_4.clone(), v3919_x_3.clone(), v3919_x_2.clone(), v3919_x_1.clone());
        ctor(3, [v3923_x_3.clone(), v3923_x_2.clone(), v3923_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexact_closed_0 "Lean.Parser.Tactic.mexact._closed_0" = { s("mexact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexact_closed_2 "Lean.Parser.Tactic.mexact._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mexact_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexact_closed_5 "Lean.Parser.Tactic.mexact._closed_5" = { let x_1 = s("term"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexact_closed_6 "Lean.Parser.Tactic.mexact._closed_6" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_parser_tactic_mexact_closed_5();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexactError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mexacterror "Lean.Parser.Tactic.mexactError" = {
        let v3926_x_1 = c_l_lean_parser_tactic_mexact_closed_2();
        let v3926_x_2 = nat(1024);
        let v3925_x_1 = s("mexactError");
        let v3925_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3925_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3925_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3926_x_3 = f_l_lean_name_mkstr4(v3925_x_4.clone(), v3925_x_3.clone(), v3925_x_2.clone(), v3925_x_1.clone());
        ctor(3, [v3926_x_3.clone(), v3926_x_2.clone(), v3926_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexfalso", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mexfalso "Lean.Parser.Tactic.mexfalso" = {
        let v3933_x_1 = 0u8;
        let v3933_x_2 = c_l_lean_parser_tactic_mexfalso_closed_0();
        let v3934_x_1 = ctor(6, [v3933_x_2.clone()], 1).u8(0, v3933_x_1).finish();
        let v3934_x_2 = nat(1024);
        let v3932_x_1 = c_l_lean_parser_tactic_mexfalso_closed_0();
        let v3932_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3932_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3932_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3934_x_3 = f_l_lean_name_mkstr4(v3932_x_4.clone(), v3932_x_3.clone(), v3932_x_2.clone(), v3932_x_1.clone());
        ctor(3, [v3934_x_3.clone(), v3934_x_2.clone(), v3934_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexfalso_closed_0 "Lean.Parser.Tactic.mexfalso._closed_0" = { s("mexfalso") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexists", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mexists "Lean.Parser.Tactic.mexists" = {
        let v3941_x_1 = 0u8;
        let v3941_x_2 = c_l_lean_parser_tactic_mexists_closed_5();
        let v3941_x_3 = c_l_lean_parser_tactic_mexists_closed_3();
        let v3941_x_4 = c_l_lean_parser_tactic_mexact_closed_6();
        let v3942_x_1 = ctor(11, [v3941_x_4.clone(), v3941_x_3.clone(), v3941_x_2.clone()], 1).u8(0, v3941_x_1).finish();
        let v3942_x_2 = c_l_lean_parser_tactic_mexists_closed_2();
        let v3942_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3943_x_1 = ctor(2, [v3942_x_3.clone(), v3942_x_2.clone(), v3942_x_1.clone()], 0).finish();
        let v3943_x_2 = nat(1022);
        let v3940_x_1 = c_l_lean_parser_tactic_mexists_closed_0();
        let v3940_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3940_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3940_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3943_x_3 = f_l_lean_name_mkstr4(v3940_x_4.clone(), v3940_x_3.clone(), v3940_x_2.clone(), v3940_x_1.clone());
        ctor(3, [v3943_x_3.clone(), v3943_x_2.clone(), v3943_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexists_closed_0 "Lean.Parser.Tactic.mexists._closed_0" = { s("mexists") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexists_closed_2 "Lean.Parser.Tactic.mexists._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mexists_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexists_closed_3 "Lean.Parser.Tactic.mexists._closed_3" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexists_closed_4 "Lean.Parser.Tactic.mexists._closed_4" = { s(", ") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mexists_closed_5 "Lean.Parser.Tactic.mexists._closed_5" = { let x_1 = c_l_lean_parser_tactic_mexists_closed_4(); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexistsError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mexistserror "Lean.Parser.Tactic.mexistsError" = {
        let v3946_x_1 = c_l_lean_parser_tactic_mexists_closed_2();
        let v3946_x_2 = nat(1024);
        let v3945_x_1 = s("mexistsError");
        let v3945_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3945_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3945_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3946_x_3 = f_l_lean_name_mkstr4(v3945_x_4.clone(), v3945_x_3.clone(), v3945_x_2.clone(), v3945_x_1.clone());
        ctor(3, [v3946_x_3.clone(), v3946_x_2.clone(), v3946_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mframe", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mframe "Lean.Parser.Tactic.mframe" = {
        let v3953_x_1 = 0u8;
        let v3953_x_2 = c_l_lean_parser_tactic_mframe_closed_0();
        let v3954_x_1 = ctor(6, [v3953_x_2.clone()], 1).u8(0, v3953_x_1).finish();
        let v3954_x_2 = nat(1024);
        let v3952_x_1 = c_l_lean_parser_tactic_mframe_closed_0();
        let v3952_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3952_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3952_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3954_x_3 = f_l_lean_name_mkstr4(v3952_x_4.clone(), v3952_x_3.clone(), v3952_x_2.clone(), v3952_x_1.clone());
        ctor(3, [v3954_x_3.clone(), v3954_x_2.clone(), v3954_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mframe_closed_0 "Lean.Parser.Tactic.mframe._closed_0" = { s("mframe") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mhave", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mhave "Lean.Parser.Tactic.mhave" = {
        let v3964_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v3963_x_1 = c_l_lean_parser_tactic_mhave_closed_12();
        let v3961_x_1 = c_l_lean_parser_tactic_mhave_closed_9();
        let v3966_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v3966_x_2 = c_l_lean_parser_tactic_mhave_closed_2();
        let v3966_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3961_x_2 = ctor(2, [v3966_x_3.clone(), v3966_x_2.clone(), v3966_x_1.clone()], 0).finish();
        let v3961_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3963_x_2 = ctor(2, [v3961_x_3.clone(), v3961_x_2.clone(), v3961_x_1.clone()], 0).finish();
        let v3963_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3964_x_2 = ctor(2, [v3963_x_3.clone(), v3963_x_2.clone(), v3963_x_1.clone()], 0).finish();
        let v3964_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3965_x_1 = ctor(2, [v3964_x_3.clone(), v3964_x_2.clone(), v3964_x_1.clone()], 0).finish();
        let v3965_x_2 = nat(1022);
        let v3960_x_1 = c_l_lean_parser_tactic_mhave_closed_0();
        let v3960_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3960_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3960_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3965_x_3 = f_l_lean_name_mkstr4(v3960_x_4.clone(), v3960_x_3.clone(), v3960_x_2.clone(), v3960_x_1.clone());
        ctor(3, [v3965_x_3.clone(), v3965_x_2.clone(), v3965_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mhave_closed_0 "Lean.Parser.Tactic.mhave._closed_0" = { s("mhave") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mhave_closed_12 "Lean.Parser.Tactic.mhave._closed_12" = { let x_1 = s(" := "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mhave_closed_2 "Lean.Parser.Tactic.mhave._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mhave_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mhave_closed_5 "Lean.Parser.Tactic.mhave._closed_5" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mhave_closed_9 "Lean.Parser.Tactic.mhave._closed_9" = {
        let v3970_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v3969_x_1 = s(":");
        let v3970_x_2 = ctor(5, [v3969_x_1.clone()], 0).finish();
        let v3970_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let x_1 = ctor(2, [v3970_x_3.clone(), v3970_x_2.clone(), v3970_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mhaveError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mhaveerror "Lean.Parser.Tactic.mhaveError" = {
        let v3973_x_1 = c_l_lean_parser_tactic_mhave_closed_2();
        let v3973_x_2 = nat(1024);
        let v3972_x_1 = s("mhaveError");
        let v3972_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3972_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3972_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3973_x_3 = f_l_lean_name_mkstr4(v3972_x_4.clone(), v3972_x_3.clone(), v3972_x_2.clone(), v3972_x_1.clone());
        ctor(3, [v3973_x_3.clone(), v3973_x_2.clone(), v3973_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintro", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mintro "Lean.Parser.Tactic.mintro" = {
        let v3980_x_1 = c_l_lean_parser_tactic_mintropat_quot_closed_5();
        let v3980_x_2 = c_l_lean_parser_tactic_mrenamei_closed_9();
        let v3980_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3981_x_1 = ctor(2, [v3980_x_3.clone(), v3980_x_2.clone(), v3980_x_1.clone()], 0).finish();
        let v3981_x_2 = c_l_lean_parser_tactic_mrenamei_closed_5();
        let v3982_x_1 = ctor(1, [v3981_x_2.clone(), v3981_x_1.clone()], 0).finish();
        let v3982_x_2 = c_l_lean_parser_tactic_mintro_closed_2();
        let v3982_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v3983_x_1 = ctor(2, [v3982_x_3.clone(), v3982_x_2.clone(), v3982_x_1.clone()], 0).finish();
        let v3983_x_2 = nat(1022);
        let v3979_x_1 = c_l_lean_parser_tactic_mintro_closed_0();
        let v3979_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3979_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3979_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3983_x_3 = f_l_lean_name_mkstr4(v3979_x_4.clone(), v3979_x_3.clone(), v3979_x_2.clone(), v3979_x_1.clone());
        ctor(3, [v3983_x_3.clone(), v3983_x_2.clone(), v3983_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mintro_closed_0 "Lean.Parser.Tactic.mintro._closed_0" = { s("mintro") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mintro_closed_2 "Lean.Parser.Tactic.mintro._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mintro_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintroError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mintroerror "Lean.Parser.Tactic.mintroError" = {
        let v3986_x_1 = c_l_lean_parser_tactic_mintro_closed_2();
        let v3986_x_2 = nat(1024);
        let v3985_x_1 = s("mintroError");
        let v3985_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3985_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3985_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3986_x_3 = f_l_lean_name_mkstr4(v3985_x_4.clone(), v3985_x_3.clone(), v3985_x_2.clone(), v3985_x_1.clone());
        ctor(3, [v3986_x_3.clone(), v3986_x_2.clone(), v3986_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintroPat_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mintropat "Lean.Parser.Tactic.mintroPat_" = {
        let v3994_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_8();
        let v3994_x_2 = nat(1022);
        let v3993_x_1 = s("mintroPat_");
        let v3993_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v3993_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v3993_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v3994_x_3 = f_l_lean_name_mkstr4(v3993_x_4.clone(), v3993_x_3.clone(), v3993_x_2.clone(), v3993_x_1.clone());
        ctor(3, [v3994_x_3.clone(), v3994_x_2.clone(), v3994_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintroPat.quot", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mintropat_quot "Lean.Parser.Tactic.mintroPat.quot" = {
        let v3999_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_9();
        let v3999_x_2 = c_l_lean_parser_tactic_mintropat_quot_closed_5();
        let v3999_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4000_x_1 = ctor(2, [v3999_x_3.clone(), v3999_x_2.clone(), v3999_x_1.clone()], 0).finish();
        let v3997_x_1 = s("`(mintroPat| ");
        let v4000_x_2 = ctor(5, [v3997_x_1.clone()], 0).finish();
        let v4000_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4001_x_1 = ctor(2, [v4000_x_3.clone(), v4000_x_2.clone(), v4000_x_1.clone()], 0).finish();
        let v4001_x_2 = nat(1024);
        let v3995_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_1();
        let v3995_x_2 = c_l_lean_parser_tactic_mintropat_quot_closed_0();
        let v4001_x_3 = f_l_lean_name_mkstr2(v3995_x_2.clone(), v3995_x_1.clone());
        let v4002_x_1 = ctor(3, [v4001_x_3.clone(), v4001_x_2.clone(), v4001_x_1.clone()], 0).finish();
        let v4002_x_2 = nat(1024);
        let v4002_x_3 = c_l_lean_parser_tactic_mcasespat_quot_closed_2();
        ctor(3, [v4002_x_3.clone(), v4002_x_2.clone(), v4002_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mintropat_quot_closed_0 "Lean.Parser.Tactic.mintroPat.quot._closed_0" = { s("mintroPat") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mintropat_quot_closed_5 "Lean.Parser.Tactic.mintroPat.quot._closed_5" = {
        let x_1 = nat(0);
        let v3998_x_1 = c_l_lean_parser_tactic_mintropat_quot_closed_0();
        let x_2 = f_l_lean_name_mkstr1(v3998_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintroPat∀_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mintropat_u2200 "Lean.Parser.Tactic.«mintroPat∀_»" = {
        let v4006_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4006_x_2 = c_l_lean_parser_tactic_mintropat_u2200_00_closed_3();
        let v4006_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4007_x_1 = ctor(2, [v4006_x_3.clone(), v4006_x_2.clone(), v4006_x_1.clone()], 0).finish();
        let v4007_x_2 = nat(1022);
        let v4004_x_1 = s("mintroPat∀_");
        let v4004_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4004_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4004_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4007_x_3 = f_l_lean_name_mkstr4(v4004_x_4.clone(), v4004_x_3.clone(), v4004_x_2.clone(), v4004_x_1.clone());
        ctor(3, [v4007_x_3.clone(), v4007_x_2.clone(), v4007_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mintropat_u2200_00_closed_3 "Lean.Parser.Tactic.«mintroPat∀_»._closed_3" = { let x_1 = s("∀"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mleave", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mleave "Lean.Parser.Tactic.mleave" = {
        let v4009_x_1 = 0u8;
        let v4009_x_2 = c_l_lean_parser_tactic_mleave_closed_0();
        let v4010_x_1 = ctor(6, [v4009_x_2.clone()], 1).u8(0, v4009_x_1).finish();
        let v4010_x_2 = nat(1024);
        let v4008_x_1 = c_l_lean_parser_tactic_mleave_closed_0();
        let v4008_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4008_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4008_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4010_x_3 = f_l_lean_name_mkstr4(v4008_x_4.clone(), v4008_x_3.clone(), v4008_x_2.clone(), v4008_x_1.clone());
        ctor(3, [v4010_x_3.clone(), v4010_x_2.clone(), v4010_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mleave_closed_0 "Lean.Parser.Tactic.mleave._closed_0" = { s("mleave") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mleft", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mleft "Lean.Parser.Tactic.mleft" = {
        let v4017_x_1 = 0u8;
        let v4017_x_2 = c_l_lean_parser_tactic_mleft_closed_0();
        let v4018_x_1 = ctor(6, [v4017_x_2.clone()], 1).u8(0, v4017_x_1).finish();
        let v4018_x_2 = nat(1024);
        let v4016_x_1 = c_l_lean_parser_tactic_mleft_closed_0();
        let v4016_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4016_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4016_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4018_x_3 = f_l_lean_name_mkstr4(v4016_x_4.clone(), v4016_x_3.clone(), v4016_x_2.clone(), v4016_x_1.clone());
        ctor(3, [v4018_x_3.clone(), v4018_x_2.clone(), v4018_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mleft_closed_0 "Lean.Parser.Tactic.mleft._closed_0" = { s("mleft") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mpure", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mpure "Lean.Parser.Tactic.mpure" = {
        let v4026_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v4025_x_1 = c_l_lean_parser_tactic_mclear_closed_7();
        let v4025_x_2 = c_l_lean_parser_tactic_mpure_closed_2();
        let v4025_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4026_x_2 = ctor(2, [v4025_x_3.clone(), v4025_x_2.clone(), v4025_x_1.clone()], 0).finish();
        let v4026_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4027_x_1 = ctor(2, [v4026_x_3.clone(), v4026_x_2.clone(), v4026_x_1.clone()], 0).finish();
        let v4027_x_2 = nat(1022);
        let v4024_x_1 = c_l_lean_parser_tactic_mpure_closed_0();
        let v4024_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4024_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4024_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4027_x_3 = f_l_lean_name_mkstr4(v4024_x_4.clone(), v4024_x_3.clone(), v4024_x_2.clone(), v4024_x_1.clone());
        ctor(3, [v4027_x_3.clone(), v4027_x_2.clone(), v4027_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mpure_closed_0 "Lean.Parser.Tactic.mpure._closed_0" = { s("mpure") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mpure_closed_2 "Lean.Parser.Tactic.mpure._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mpure_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mpureError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mpureerror "Lean.Parser.Tactic.mpureError" = {
        let v4030_x_1 = c_l_lean_parser_tactic_mpure_closed_2();
        let v4030_x_2 = nat(1024);
        let v4029_x_1 = s("mpureError");
        let v4029_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4029_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4029_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4030_x_3 = f_l_lean_name_mkstr4(v4029_x_4.clone(), v4029_x_3.clone(), v4029_x_2.clone(), v4029_x_1.clone());
        ctor(3, [v4030_x_3.clone(), v4030_x_2.clone(), v4030_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mpureIntro", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mpureintro "Lean.Parser.Tactic.mpureIntro" = {
        let v4034_x_1 = 0u8;
        let v4034_x_2 = s("mpure_intro");
        let v4035_x_1 = ctor(6, [v4034_x_2.clone()], 1).u8(0, v4034_x_1).finish();
        let v4035_x_2 = nat(1024);
        let v4032_x_1 = s("mpureIntro");
        let v4032_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4032_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4032_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4035_x_3 = f_l_lean_name_mkstr4(v4032_x_4.clone(), v4032_x_3.clone(), v4032_x_2.clone(), v4032_x_1.clone());
        ctor(3, [v4035_x_3.clone(), v4035_x_2.clone(), v4035_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefine", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefine "Lean.Parser.Tactic.mrefine" = {
        let v4047_x_1 = c_l_lean_parser_tactic_mrefinepat_quot_closed_5();
        let v4047_x_2 = c_l_lean_parser_tactic_mrefine_closed_2();
        let v4047_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4048_x_1 = ctor(2, [v4047_x_3.clone(), v4047_x_2.clone(), v4047_x_1.clone()], 0).finish();
        let v4048_x_2 = nat(1022);
        let v4046_x_1 = c_l_lean_parser_tactic_mrefine_closed_0();
        let v4046_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4046_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4046_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4048_x_3 = f_l_lean_name_mkstr4(v4046_x_4.clone(), v4046_x_3.clone(), v4046_x_2.clone(), v4046_x_1.clone());
        ctor(3, [v4048_x_3.clone(), v4048_x_2.clone(), v4048_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrefine_closed_0 "Lean.Parser.Tactic.mrefine._closed_0" = { s("mrefine") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrefine_closed_2 "Lean.Parser.Tactic.mrefine._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mrefine_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefineError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefineerror "Lean.Parser.Tactic.mrefineError" = {
        let v4051_x_1 = c_l_lean_parser_tactic_mrefine_closed_2();
        let v4051_x_2 = nat(1024);
        let v4050_x_1 = s("mrefineError");
        let v4050_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4050_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4050_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4051_x_3 = f_l_lean_name_mkstr4(v4050_x_4.clone(), v4050_x_3.clone(), v4050_x_2.clone(), v4050_x_1.clone());
        ctor(3, [v4051_x_3.clone(), v4051_x_2.clone(), v4051_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat "Lean.Parser.Tactic.mrefinePat_" = {
        let v4059_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4059_x_2 = nat(1022);
        let v4058_x_1 = s("mrefinePat_");
        let v4058_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4058_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4058_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4059_x_3 = f_l_lean_name_mkstr4(v4058_x_4.clone(), v4058_x_3.clone(), v4058_x_2.clone(), v4058_x_1.clone());
        ctor(3, [v4059_x_3.clone(), v4059_x_2.clone(), v4059_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat.quot", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat_quot "Lean.Parser.Tactic.mrefinePat.quot" = {
        let v4064_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_9();
        let v4064_x_2 = c_l_lean_parser_tactic_mrefinepat_quot_closed_5();
        let v4064_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4065_x_1 = ctor(2, [v4064_x_3.clone(), v4064_x_2.clone(), v4064_x_1.clone()], 0).finish();
        let v4062_x_1 = s("`(mrefinePat| ");
        let v4065_x_2 = ctor(5, [v4062_x_1.clone()], 0).finish();
        let v4065_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4066_x_1 = ctor(2, [v4065_x_3.clone(), v4065_x_2.clone(), v4065_x_1.clone()], 0).finish();
        let v4066_x_2 = nat(1024);
        let v4060_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_1();
        let v4060_x_2 = c_l_lean_parser_tactic_mrefinepat_quot_closed_0();
        let v4066_x_3 = f_l_lean_name_mkstr2(v4060_x_2.clone(), v4060_x_1.clone());
        let v4067_x_1 = ctor(3, [v4066_x_3.clone(), v4066_x_2.clone(), v4066_x_1.clone()], 0).finish();
        let v4067_x_2 = nat(1024);
        let v4067_x_3 = c_l_lean_parser_tactic_mcasespat_quot_closed_2();
        ctor(3, [v4067_x_3.clone(), v4067_x_2.clone(), v4067_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrefinepat_quot_closed_0 "Lean.Parser.Tactic.mrefinePat.quot._closed_0" = { s("mrefinePat") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrefinepat_quot_closed_5 "Lean.Parser.Tactic.mrefinePat.quot._closed_5" = {
        let x_1 = nat(0);
        let v4063_x_1 = c_l_lean_parser_tactic_mrefinepat_quot_closed_0();
        let x_2 = f_l_lean_name_mkstr1(v4063_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat□_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat_u25a1 "Lean.Parser.Tactic.«mrefinePat□_»" = {
        let v4070_x_1 = c_l_lean_parser_tactic_mcasespat_u25a1_00_closed_4();
        let v4070_x_2 = nat(1022);
        let v4069_x_1 = s("mrefinePat□_");
        let v4069_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4069_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4069_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4070_x_3 = f_l_lean_name_mkstr4(v4069_x_4.clone(), v4069_x_3.clone(), v4069_x_2.clone(), v4069_x_1.clone());
        ctor(3, [v4070_x_3.clone(), v4070_x_2.clone(), v4070_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat#_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat_x23 "Lean.Parser.Tactic.«mrefinePat#_»" = {
        let v4073_x_1 = c_l_lean_parser_tactic_mcasespat_x23_00_closed_4();
        let v4073_x_2 = nat(1022);
        let v4072_x_1 = s("mrefinePat#_");
        let v4072_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4072_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4072_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4073_x_3 = f_l_lean_name_mkstr4(v4072_x_4.clone(), v4072_x_3.clone(), v4072_x_2.clone(), v4072_x_1.clone());
        ctor(3, [v4073_x_3.clone(), v4073_x_2.clone(), v4073_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat%_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat_x25 "Lean.Parser.Tactic.«mrefinePat%_»" = {
        let v4076_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v4076_x_2 = c_l_lean_parser_tactic_mcasespat_x25_00_closed_3();
        let v4076_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4077_x_1 = ctor(2, [v4076_x_3.clone(), v4076_x_2.clone(), v4076_x_1.clone()], 0).finish();
        let v4077_x_2 = nat(1022);
        let v4075_x_1 = s("mrefinePat%_");
        let v4075_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4075_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4075_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4077_x_3 = f_l_lean_name_mkstr4(v4075_x_4.clone(), v4075_x_3.clone(), v4075_x_2.clone(), v4075_x_1.clone());
        ctor(3, [v4077_x_3.clone(), v4077_x_2.clone(), v4077_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePat?_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepat_x3f "Lean.Parser.Tactic.mrefinePat?_" = {
        let v4082_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4081_x_1 = s("?");
        let v4082_x_2 = ctor(5, [v4081_x_1.clone()], 0).finish();
        let v4082_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4083_x_1 = ctor(2, [v4082_x_3.clone(), v4082_x_2.clone(), v4082_x_1.clone()], 0).finish();
        let v4083_x_2 = nat(1022);
        let v4079_x_1 = s("mrefinePat?_");
        let v4079_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4079_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4079_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4083_x_3 = f_l_lean_name_mkstr4(v4079_x_4.clone(), v4079_x_3.clone(), v4079_x_2.clone(), v4079_x_1.clone());
        ctor(3, [v4083_x_3.clone(), v4083_x_2.clone(), v4083_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefinePats", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrefinepats "Lean.Parser.Tactic.mrefinePats" = {
        let v4085_x_1 = 0u8;
        let v4085_x_2 = c_l_lean_parser_tactic_mexists_closed_5();
        let v4085_x_3 = c_l_lean_parser_tactic_mexists_closed_4();
        let v4085_x_4 = c_l_lean_parser_tactic_mrefinepat_quot_closed_5();
        let v4086_x_1 = ctor(11, [v4085_x_4.clone(), v4085_x_3.clone(), v4085_x_2.clone()], 1).u8(0, v4085_x_1).finish();
        let v4084_x_1 = c_l_lean_parser_tactic_mrefinepats_closed_0();
        let v4084_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4084_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4084_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4086_x_2 = f_l_lean_name_mkstr4(v4084_x_4.clone(), v4084_x_3.clone(), v4084_x_2.clone(), v4084_x_1.clone());
        let v4086_x_3 = c_l_lean_parser_tactic_mrefinepats_closed_0();
        ctor(9, [v4086_x_3.clone(), v4086_x_2.clone(), v4086_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrefinepats_closed_0 "Lean.Parser.Tactic.mrefinePats._closed_0" = { s("mrefinePats") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrenameI", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrenamei "Lean.Parser.Tactic.mrenameI" = {
        let v4089_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4089_x_2 = c_l_lean_parser_tactic_mrenamei_closed_9();
        let v4089_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4090_x_1 = ctor(2, [v4089_x_3.clone(), v4089_x_2.clone(), v4089_x_1.clone()], 0).finish();
        let v4090_x_2 = c_l_lean_parser_tactic_mrenamei_closed_5();
        let v4091_x_1 = ctor(1, [v4090_x_2.clone(), v4090_x_1.clone()], 0).finish();
        let v4091_x_2 = c_l_lean_parser_tactic_mrenamei_closed_3();
        let v4091_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4092_x_1 = ctor(2, [v4091_x_3.clone(), v4091_x_2.clone(), v4091_x_1.clone()], 0).finish();
        let v4092_x_2 = nat(1022);
        let v4088_x_1 = s("mrenameI");
        let v4088_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4088_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4088_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4092_x_3 = f_l_lean_name_mkstr4(v4088_x_4.clone(), v4088_x_3.clone(), v4088_x_2.clone(), v4088_x_1.clone());
        ctor(3, [v4092_x_3.clone(), v4092_x_2.clone(), v4092_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrenamei_closed_3 "Lean.Parser.Tactic.mrenameI._closed_3" = { let x_1 = 0u8; let x_2 = s("mrename_i"); ctor(6, [x_2.clone()], 1).u8(0, x_1).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrenamei_closed_5 "Lean.Parser.Tactic.mrenameI._closed_5" = { let x_1 = s("many1"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrenamei_closed_9 "Lean.Parser.Tactic.mrenameI._closed_9" = {
        let x_1 = c_l_lean_parser_tactic_mclear_closed_7();
        let v4096_x_1 = s("ppSpace");
        let v4097_x_1 = f_l_lean_name_mkstr1(v4096_x_1.clone());
        let x_2 = ctor(0, [v4097_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrenameIError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrenameierror "Lean.Parser.Tactic.mrenameIError" = {
        let v4100_x_1 = c_l_lean_parser_tactic_mrenamei_closed_3();
        let v4100_x_2 = nat(1024);
        let v4099_x_1 = s("mrenameIError");
        let v4099_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4099_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4099_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4100_x_3 = f_l_lean_name_mkstr4(v4099_x_4.clone(), v4099_x_3.clone(), v4099_x_2.clone(), v4099_x_1.clone());
        ctor(3, [v4100_x_3.clone(), v4100_x_2.clone(), v4100_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mreplace", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mreplace "Lean.Parser.Tactic.mreplace" = {
        let v4110_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v4109_x_1 = c_l_lean_parser_tactic_mhave_closed_12();
        let v4108_x_1 = c_l_lean_parser_tactic_mhave_closed_9();
        let v4107_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v4107_x_2 = c_l_lean_parser_tactic_mreplace_closed_2();
        let v4107_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4108_x_2 = ctor(2, [v4107_x_3.clone(), v4107_x_2.clone(), v4107_x_1.clone()], 0).finish();
        let v4108_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4109_x_2 = ctor(2, [v4108_x_3.clone(), v4108_x_2.clone(), v4108_x_1.clone()], 0).finish();
        let v4109_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4110_x_2 = ctor(2, [v4109_x_3.clone(), v4109_x_2.clone(), v4109_x_1.clone()], 0).finish();
        let v4110_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4111_x_1 = ctor(2, [v4110_x_3.clone(), v4110_x_2.clone(), v4110_x_1.clone()], 0).finish();
        let v4111_x_2 = nat(1022);
        let v4106_x_1 = c_l_lean_parser_tactic_mreplace_closed_0();
        let v4106_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4106_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4106_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4111_x_3 = f_l_lean_name_mkstr4(v4106_x_4.clone(), v4106_x_3.clone(), v4106_x_2.clone(), v4106_x_1.clone());
        ctor(3, [v4111_x_3.clone(), v4111_x_2.clone(), v4111_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mreplace_closed_0 "Lean.Parser.Tactic.mreplace._closed_0" = { s("mreplace") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mreplace_closed_2 "Lean.Parser.Tactic.mreplace._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mreplace_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mreplaceError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mreplaceerror "Lean.Parser.Tactic.mreplaceError" = {
        let v4114_x_1 = c_l_lean_parser_tactic_mreplace_closed_2();
        let v4114_x_2 = nat(1024);
        let v4113_x_1 = s("mreplaceError");
        let v4113_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4113_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4113_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4114_x_3 = f_l_lean_name_mkstr4(v4113_x_4.clone(), v4113_x_3.clone(), v4113_x_2.clone(), v4113_x_1.clone());
        ctor(3, [v4114_x_3.clone(), v4114_x_2.clone(), v4114_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevert", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrevert "Lean.Parser.Tactic.mrevert" = {
        let v4121_x_1 = c_l_lean_parser_tactic_mrevertpat_quot_closed_5();
        let v4121_x_2 = c_l_lean_parser_tactic_mrenamei_closed_9();
        let v4121_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4122_x_1 = ctor(2, [v4121_x_3.clone(), v4121_x_2.clone(), v4121_x_1.clone()], 0).finish();
        let v4122_x_2 = c_l_lean_parser_tactic_mspecialize_closed_5();
        let v4123_x_1 = ctor(1, [v4122_x_2.clone(), v4122_x_1.clone()], 0).finish();
        let v4123_x_2 = c_l_lean_parser_tactic_mrevert_closed_2();
        let v4123_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4124_x_1 = ctor(2, [v4123_x_3.clone(), v4123_x_2.clone(), v4123_x_1.clone()], 0).finish();
        let v4124_x_2 = nat(1022);
        let v4120_x_1 = c_l_lean_parser_tactic_mrevert_closed_0();
        let v4120_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4120_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4120_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4124_x_3 = f_l_lean_name_mkstr4(v4120_x_4.clone(), v4120_x_3.clone(), v4120_x_2.clone(), v4120_x_1.clone());
        ctor(3, [v4124_x_3.clone(), v4124_x_2.clone(), v4124_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrevert_closed_0 "Lean.Parser.Tactic.mrevert._closed_0" = { s("mrevert") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrevert_closed_2 "Lean.Parser.Tactic.mrevert._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mrevert_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevertError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mreverterror "Lean.Parser.Tactic.mrevertError" = {
        let v4127_x_1 = c_l_lean_parser_tactic_mrevert_closed_2();
        let v4127_x_2 = nat(1024);
        let v4126_x_1 = s("mrevertError");
        let v4126_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4126_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4126_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4127_x_3 = f_l_lean_name_mkstr4(v4126_x_4.clone(), v4126_x_3.clone(), v4126_x_2.clone(), v4126_x_1.clone());
        ctor(3, [v4127_x_3.clone(), v4127_x_2.clone(), v4127_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevertPat_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrevertpat "Lean.Parser.Tactic.mrevertPat_" = {
        let v4135_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v4135_x_2 = nat(1022);
        let v4134_x_1 = s("mrevertPat_");
        let v4134_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4134_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4134_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4135_x_3 = f_l_lean_name_mkstr4(v4134_x_4.clone(), v4134_x_3.clone(), v4134_x_2.clone(), v4134_x_1.clone());
        ctor(3, [v4135_x_3.clone(), v4135_x_2.clone(), v4135_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevertPat.quot", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrevertpat_quot "Lean.Parser.Tactic.mrevertPat.quot" = {
        let v4140_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_9();
        let v4140_x_2 = c_l_lean_parser_tactic_mrevertpat_quot_closed_5();
        let v4140_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4141_x_1 = ctor(2, [v4140_x_3.clone(), v4140_x_2.clone(), v4140_x_1.clone()], 0).finish();
        let v4138_x_1 = s("`(mrevertPat| ");
        let v4141_x_2 = ctor(5, [v4138_x_1.clone()], 0).finish();
        let v4141_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4142_x_1 = ctor(2, [v4141_x_3.clone(), v4141_x_2.clone(), v4141_x_1.clone()], 0).finish();
        let v4142_x_2 = nat(1024);
        let v4136_x_1 = c_l_lean_parser_tactic_mcasespat_quot_closed_1();
        let v4136_x_2 = c_l_lean_parser_tactic_mrevertpat_quot_closed_0();
        let v4142_x_3 = f_l_lean_name_mkstr2(v4136_x_2.clone(), v4136_x_1.clone());
        let v4143_x_1 = ctor(3, [v4142_x_3.clone(), v4142_x_2.clone(), v4142_x_1.clone()], 0).finish();
        let v4143_x_2 = nat(1024);
        let v4143_x_3 = c_l_lean_parser_tactic_mcasespat_quot_closed_2();
        ctor(3, [v4143_x_3.clone(), v4143_x_2.clone(), v4143_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrevertpat_quot_closed_0 "Lean.Parser.Tactic.mrevertPat.quot._closed_0" = { s("mrevertPat") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mrevertpat_quot_closed_5 "Lean.Parser.Tactic.mrevertPat.quot._closed_5" = {
        let x_1 = nat(0);
        let v4139_x_1 = c_l_lean_parser_tactic_mrevertpat_quot_closed_0();
        let x_2 = f_l_lean_name_mkstr1(v4139_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevertPat∀_", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mrevertpat_u2200 "Lean.Parser.Tactic.«mrevertPat∀_»" = {
        let v4147_x_1 = s("num");
        let v4148_x_1 = f_l_lean_name_mkstr1(v4147_x_1.clone());
        let v4149_x_1 = ctor(0, [v4148_x_1.clone()], 0).finish();
        let v4149_x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        let v4150_x_1 = ctor(1, [v4149_x_2.clone(), v4149_x_1.clone()], 0).finish();
        let v4150_x_2 = c_l_lean_parser_tactic_mintropat_u2200_00_closed_3();
        let v4150_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4151_x_1 = ctor(2, [v4150_x_3.clone(), v4150_x_2.clone(), v4150_x_1.clone()], 0).finish();
        let v4151_x_2 = nat(1022);
        let v4145_x_1 = s("mrevertPat∀_");
        let v4145_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4145_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4145_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4151_x_3 = f_l_lean_name_mkstr4(v4145_x_4.clone(), v4145_x_3.clone(), v4145_x_2.clone(), v4145_x_1.clone());
        ctor(3, [v4151_x_3.clone(), v4151_x_2.clone(), v4151_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mright", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mright "Lean.Parser.Tactic.mright" = {
        let v4153_x_1 = 0u8;
        let v4153_x_2 = c_l_lean_parser_tactic_mright_closed_0();
        let v4154_x_1 = ctor(6, [v4153_x_2.clone()], 1).u8(0, v4153_x_1).finish();
        let v4154_x_2 = nat(1024);
        let v4152_x_1 = c_l_lean_parser_tactic_mright_closed_0();
        let v4152_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4152_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4152_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4154_x_3 = f_l_lean_name_mkstr4(v4152_x_4.clone(), v4152_x_3.clone(), v4152_x_2.clone(), v4152_x_1.clone());
        ctor(3, [v4154_x_3.clone(), v4154_x_2.clone(), v4154_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mright_closed_0 "Lean.Parser.Tactic.mright._closed_0" = { s("mright") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspec", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspec "Lean.Parser.Tactic.mspec" = {
        let v4162_x_1 = c_l_lean_parser_tactic_mspecnobind_closed_5();
        let v4161_x_1 = 0u8;
        let v4161_x_2 = c_l_lean_parser_tactic_mspec_closed_0();
        let v4162_x_2 = ctor(6, [v4161_x_2.clone()], 1).u8(0, v4161_x_1).finish();
        let v4162_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4163_x_1 = ctor(2, [v4162_x_3.clone(), v4162_x_2.clone(), v4162_x_1.clone()], 0).finish();
        let v4163_x_2 = nat(1022);
        let v4160_x_1 = c_l_lean_parser_tactic_mspec_closed_0();
        let v4160_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4160_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4160_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4163_x_3 = f_l_lean_name_mkstr4(v4160_x_4.clone(), v4160_x_3.clone(), v4160_x_2.clone(), v4160_x_1.clone());
        ctor(3, [v4163_x_3.clone(), v4163_x_2.clone(), v4163_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspec_closed_0 "Lean.Parser.Tactic.mspec._closed_0" = { s("mspec") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecialize", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecialize "Lean.Parser.Tactic.mspecialize" = {
        let v4170_x_1 = c_l_lean_parser_tactic_mspecialize_closed_8();
        let v4166_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v4166_x_2 = c_l_lean_parser_tactic_mspecialize_closed_2();
        let v4166_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4170_x_2 = ctor(2, [v4166_x_3.clone(), v4166_x_2.clone(), v4166_x_1.clone()], 0).finish();
        let v4170_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4165_x_1 = ctor(2, [v4170_x_3.clone(), v4170_x_2.clone(), v4170_x_1.clone()], 0).finish();
        let v4165_x_2 = nat(1022);
        let v4164_x_1 = c_l_lean_parser_tactic_mspecialize_closed_0();
        let v4164_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4164_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4164_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4165_x_3 = f_l_lean_name_mkstr4(v4164_x_4.clone(), v4164_x_3.clone(), v4164_x_2.clone(), v4164_x_1.clone());
        ctor(3, [v4165_x_3.clone(), v4165_x_2.clone(), v4165_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecialize_closed_0 "Lean.Parser.Tactic.mspecialize._closed_0" = { s("mspecialize") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecialize_closed_2 "Lean.Parser.Tactic.mspecialize._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_mspecialize_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecialize_closed_5 "Lean.Parser.Tactic.mspecialize._closed_5" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecialize_closed_8 "Lean.Parser.Tactic.mspecialize._closed_8" = {
        let v4168_x_1 = nat(1024);
        let v4168_x_2 = c_l_lean_parser_tactic_mexact_closed_5();
        let v4169_x_1 = ctor(7, [v4168_x_2.clone(), v4168_x_1.clone()], 0).finish();
        let v4169_x_2 = c_l_lean_parser_tactic_mclear_closed_7();
        let v4169_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let x_1 = ctor(2, [v4169_x_3.clone(), v4169_x_2.clone(), v4169_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_mspecialize_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecializeError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecializeerror "Lean.Parser.Tactic.mspecializeError" = {
        let v4173_x_1 = c_l_lean_parser_tactic_mspecialize_closed_2();
        let v4173_x_2 = nat(1024);
        let v4172_x_1 = s("mspecializeError");
        let v4172_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4172_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4172_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4173_x_3 = f_l_lean_name_mkstr4(v4172_x_4.clone(), v4172_x_3.clone(), v4172_x_2.clone(), v4172_x_1.clone());
        ctor(3, [v4173_x_3.clone(), v4173_x_2.clone(), v4173_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecializePure", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecializepure "Lean.Parser.Tactic.mspecializePure" = {
        let v4185_x_1 = c_l_lean_parser_tactic_mclear_closed_11();
        let v4184_x_1 = c_l_lean_parser_tactic_mdup_closed_5();
        let v4183_x_1 = c_l_lean_parser_tactic_mspecialize_closed_8();
        let v4182_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v4182_x_2 = c_l_lean_parser_tactic_mspecializepure_closed_3();
        let v4182_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4183_x_2 = ctor(2, [v4182_x_3.clone(), v4182_x_2.clone(), v4182_x_1.clone()], 0).finish();
        let v4183_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4184_x_2 = ctor(2, [v4183_x_3.clone(), v4183_x_2.clone(), v4183_x_1.clone()], 0).finish();
        let v4184_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4185_x_2 = ctor(2, [v4184_x_3.clone(), v4184_x_2.clone(), v4184_x_1.clone()], 0).finish();
        let v4185_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4186_x_1 = ctor(2, [v4185_x_3.clone(), v4185_x_2.clone(), v4185_x_1.clone()], 0).finish();
        let v4186_x_2 = nat(1022);
        let v4180_x_1 = s("mspecializePure");
        let v4180_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4180_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4180_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4186_x_3 = f_l_lean_name_mkstr4(v4180_x_4.clone(), v4180_x_3.clone(), v4180_x_2.clone(), v4180_x_1.clone());
        ctor(3, [v4186_x_3.clone(), v4186_x_2.clone(), v4186_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecializepure_closed_3 "Lean.Parser.Tactic.mspecializePure._closed_3" = {
        let x_1 = 0u8;
        let x_2 = s("mspecialize_pure");
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecializePureError", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecializepureerror "Lean.Parser.Tactic.mspecializePureError" = {
        let v4189_x_1 = c_l_lean_parser_tactic_mspecializepure_closed_3();
        let v4189_x_2 = nat(1024);
        let v4188_x_1 = s("mspecializePureError");
        let v4188_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4188_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4188_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4189_x_3 = f_l_lean_name_mkstr4(v4188_x_4.clone(), v4188_x_3.clone(), v4188_x_2.clone(), v4188_x_1.clone());
        ctor(3, [v4189_x_3.clone(), v4189_x_2.clone(), v4189_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecNoBind", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecnobind "Lean.Parser.Tactic.mspecNoBind" = {
        let v4205_x_1 = c_l_lean_parser_tactic_mspecnobind_closed_5();
        let v4203_x_1 = 0u8;
        let v4203_x_2 = s("mspec_no_bind");
        let v4205_x_2 = ctor(6, [v4203_x_2.clone()], 1).u8(0, v4203_x_1).finish();
        let v4205_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4206_x_1 = ctor(2, [v4205_x_3.clone(), v4205_x_2.clone(), v4205_x_1.clone()], 0).finish();
        let v4206_x_2 = nat(1022);
        let v4201_x_1 = s("mspecNoBind");
        let v4201_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4201_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4201_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4206_x_3 = f_l_lean_name_mkstr4(v4201_x_4.clone(), v4201_x_3.clone(), v4201_x_2.clone(), v4201_x_1.clone());
        ctor(3, [v4206_x_3.clone(), v4206_x_2.clone(), v4206_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mspecnobind_closed_5 "Lean.Parser.Tactic.mspecNoBind._closed_5" = {
        let v4204_x_1 = c_l_lean_parser_tactic_mexact_closed_6();
        let v4204_x_2 = c_l_lean_parser_tactic_mrenamei_closed_9();
        let v4204_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let x_1 = ctor(2, [v4204_x_3.clone(), v4204_x_2.clone(), v4204_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecNoSimp", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mspecnosimp "Lean.Parser.Tactic.mspecNoSimp" = {
        let v4211_x_1 = c_l_lean_parser_tactic_mspecnobind_closed_5();
        let v4210_x_1 = 0u8;
        let v4210_x_2 = s("mspec_no_simp");
        let v4211_x_2 = ctor(6, [v4210_x_2.clone()], 1).u8(0, v4210_x_1).finish();
        let v4211_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4212_x_1 = ctor(2, [v4211_x_3.clone(), v4211_x_2.clone(), v4211_x_1.clone()], 0).finish();
        let v4212_x_2 = nat(1022);
        let v4208_x_1 = s("mspecNoSimp");
        let v4208_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4208_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4208_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4212_x_3 = f_l_lean_name_mkstr4(v4208_x_4.clone(), v4208_x_3.clone(), v4208_x_2.clone(), v4208_x_1.clone());
        ctor(3, [v4212_x_3.clone(), v4212_x_2.clone(), v4212_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mstart", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mstart "Lean.Parser.Tactic.mstart" = {
        let v4214_x_1 = 0u8;
        let v4214_x_2 = c_l_lean_parser_tactic_mstart_closed_0();
        let v4215_x_1 = ctor(6, [v4214_x_2.clone()], 1).u8(0, v4214_x_1).finish();
        let v4215_x_2 = nat(1024);
        let v4213_x_1 = c_l_lean_parser_tactic_mstart_closed_0();
        let v4213_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4213_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4213_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4215_x_3 = f_l_lean_name_mkstr4(v4213_x_4.clone(), v4213_x_3.clone(), v4213_x_2.clone(), v4213_x_1.clone());
        ctor(3, [v4215_x_3.clone(), v4215_x_2.clone(), v4215_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mstart_closed_0 "Lean.Parser.Tactic.mstart._closed_0" = { s("mstart") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mstop", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mstop "Lean.Parser.Tactic.mstop" = {
        let v4222_x_1 = 0u8;
        let v4222_x_2 = c_l_lean_parser_tactic_mstop_closed_0();
        let v4223_x_1 = ctor(6, [v4222_x_2.clone()], 1).u8(0, v4222_x_1).finish();
        let v4223_x_2 = nat(1024);
        let v4221_x_1 = c_l_lean_parser_tactic_mstop_closed_0();
        let v4221_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4221_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4221_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4223_x_3 = f_l_lean_name_mkstr4(v4221_x_4.clone(), v4221_x_3.clone(), v4221_x_2.clone(), v4221_x_1.clone());
        ctor(3, [v4223_x_3.clone(), v4223_x_2.clone(), v4223_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mstop_closed_0 "Lean.Parser.Tactic.mstop._closed_0" = { s("mstop") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mvcgen", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mvcgen "Lean.Parser.Tactic.mvcgen" = {
        let v4242_x_1 = c_l_lean_parser_tactic_vcalts();
        let v4242_x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        let v4243_x_1 = ctor(1, [v4242_x_2.clone(), v4242_x_1.clone()], 0).finish();
        let v4240_x_1 = G_L_LEAN_PARSER_TACTIC_INVARIANTALTS.get().clone();
        let v4240_x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        let v4241_x_1 = ctor(1, [v4240_x_2.clone(), v4240_x_1.clone()], 0).finish();
        let v4238_x_1 = c_l_lean_parser_tactic_mvcgen_closed_18();
        let v4245_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v4239_x_1 = 0u8;
        let v4239_x_2 = c_l_lean_parser_tactic_mvcgen_closed_0();
        let v4245_x_2 = ctor(6, [v4239_x_2.clone()], 1).u8(0, v4239_x_1).finish();
        let v4245_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4238_x_2 = ctor(2, [v4245_x_3.clone(), v4245_x_2.clone(), v4245_x_1.clone()], 0).finish();
        let v4238_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4241_x_2 = ctor(2, [v4238_x_3.clone(), v4238_x_2.clone(), v4238_x_1.clone()], 0).finish();
        let v4241_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4243_x_2 = ctor(2, [v4241_x_3.clone(), v4241_x_2.clone(), v4241_x_1.clone()], 0).finish();
        let v4243_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4244_x_1 = ctor(2, [v4243_x_3.clone(), v4243_x_2.clone(), v4243_x_1.clone()], 0).finish();
        let v4244_x_2 = nat(1022);
        let v4229_x_1 = c_l_lean_parser_tactic_mvcgen_closed_0();
        let v4229_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4229_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4229_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4244_x_3 = f_l_lean_name_mkstr4(v4229_x_4.clone(), v4229_x_3.clone(), v4229_x_2.clone(), v4229_x_1.clone());
        ctor(3, [v4244_x_3.clone(), v4244_x_2.clone(), v4244_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mvcgen_closed_0 "Lean.Parser.Tactic.mvcgen._closed_0" = { s("mvcgen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mvcgen_closed_18 "Lean.Parser.Tactic.mvcgen._closed_18" = {
        let v4236_x_1 = s("] ");
        let v4237_x_1 = ctor(5, [v4236_x_1.clone()], 0).finish();
        let v4232_x_1 = 1u8;
        let v4232_x_2 = c_l_lean_parser_tactic_mexists_closed_5();
        let v4232_x_3 = c_l_lean_parser_tactic_mexists_closed_3();
        let v4230_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPLEMMA.get().clone();
        let v4230_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPERASE.get().clone();
        let v4230_x_3 = c_l_lean_parser_tactic_mvcgen_closed_9();
        let v4231_x_1 = ctor(2, [v4230_x_3.clone(), v4230_x_2.clone(), v4230_x_1.clone()], 0).finish();
        let v4231_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPSTAR.get().clone();
        let v4231_x_3 = c_l_lean_parser_tactic_mvcgen_closed_9();
        let v4232_x_4 = ctor(2, [v4231_x_3.clone(), v4231_x_2.clone(), v4231_x_1.clone()], 0).finish();
        let v4233_x_1 = ctor(10, [v4232_x_4.clone(), v4232_x_3.clone(), v4232_x_2.clone()], 1).u8(0, v4232_x_1).finish();
        let v4249_x_1 = s("withoutPosition");
        let v4233_x_2 = f_l_lean_name_mkstr1(v4249_x_1.clone());
        let v4234_x_1 = ctor(1, [v4233_x_2.clone(), v4233_x_1.clone()], 0).finish();
        let v4247_x_1 = s(" [");
        let v4234_x_2 = ctor(5, [v4247_x_1.clone()], 0).finish();
        let v4234_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4237_x_2 = ctor(2, [v4234_x_3.clone(), v4234_x_2.clone(), v4234_x_1.clone()], 0).finish();
        let v4237_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let x_1 = ctor(2, [v4237_x_3.clone(), v4237_x_2.clone(), v4237_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_mvcgen_closed_9 "Lean.Parser.Tactic.mvcgen._closed_9" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mvcgenHint", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_mvcgenhint "Lean.Parser.Tactic.mvcgenHint" = {
        let v4256_x_1 = c_l_lean_parser_tactic_mvcgen_closed_18();
        let v4255_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v4254_x_1 = 0u8;
        let v4254_x_2 = s("mvcgen?");
        let v4255_x_2 = ctor(6, [v4254_x_2.clone()], 1).u8(0, v4254_x_1).finish();
        let v4255_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4256_x_2 = ctor(2, [v4255_x_3.clone(), v4255_x_2.clone(), v4255_x_1.clone()], 0).finish();
        let v4256_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4257_x_1 = ctor(2, [v4256_x_3.clone(), v4256_x_2.clone(), v4256_x_1.clone()], 0).finish();
        let v4257_x_2 = nat(1022);
        let v4252_x_1 = s("mvcgenHint");
        let v4252_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4252_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4252_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4257_x_3 = f_l_lean_name_mkstr4(v4252_x_4.clone(), v4252_x_3.clone(), v4252_x_2.clone(), v4252_x_1.clone());
        ctor(3, [v4257_x_3.clone(), v4257_x_2.clone(), v4257_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticMvcgen_trivial", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_tacticmvcgen_trivial "Lean.Parser.Tactic.tacticMvcgen_trivial" = {
        let v4778_x_1 = 0u8;
        let v4778_x_2 = s("mvcgen_trivial");
        let v4779_x_1 = ctor(6, [v4778_x_2.clone()], 1).u8(0, v4778_x_1).finish();
        let v4779_x_2 = nat(1024);
        let v4776_x_1 = s("tacticMvcgen_trivial");
        let v4776_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4776_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4776_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4779_x_3 = f_l_lean_name_mkstr4(v4776_x_4.clone(), v4776_x_3.clone(), v4776_x_2.clone(), v4776_x_1.clone());
        ctor(3, [v4779_x_3.clone(), v4779_x_2.clone(), v4779_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticMvcgen_trivial_extensible", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_tacticmvcgen_trivial_extensible "Lean.Parser.Tactic.tacticMvcgen_trivial_extensible" = {
        let v4783_x_1 = 0u8;
        let v4783_x_2 = s("mvcgen_trivial_extensible");
        let v4784_x_1 = ctor(6, [v4783_x_2.clone()], 1).u8(0, v4783_x_1).finish();
        let v4784_x_2 = nat(1024);
        let v4781_x_1 = s("tacticMvcgen_trivial_extensible");
        let v4781_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4781_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4781_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4784_x_3 = f_l_lean_name_mkstr4(v4781_x_4.clone(), v4781_x_3.clone(), v4781_x_2.clone(), v4781_x_1.clone());
        ctor(3, [v4784_x_3.clone(), v4784_x_2.clone(), v4784_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcAlt", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcalt "Lean.Parser.Tactic.vcAlt" = {
        let v4980_x_1 = s("tacticSeq");
        let v4981_x_1 = f_l_lean_name_mkstr1(v4980_x_1.clone());
        let v4982_x_1 = ctor(0, [v4981_x_1.clone()], 0).finish();
        let v4979_x_1 = c_l_lean_parser_tactic_mdup_closed_5();
        let v4977_x_1 = 0u8;
        let v4977_x_2 = c_l_lean_parser_tactic_mcasespatalts_closed_3();
        let v4977_x_3 = c_l_lean_parser_tactic_mcasespatalts_closed_2();
        let v4977_x_4 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        let v4978_x_1 = ctor(11, [v4977_x_4.clone(), v4977_x_3.clone(), v4977_x_2.clone()], 1).u8(0, v4977_x_1).finish();
        let v4976_x_1 = s("| ");
        let v4978_x_2 = ctor(5, [v4976_x_1.clone()], 0).finish();
        let v4978_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4979_x_2 = ctor(2, [v4978_x_3.clone(), v4978_x_2.clone(), v4978_x_1.clone()], 0).finish();
        let v4979_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4982_x_2 = ctor(2, [v4979_x_3.clone(), v4979_x_2.clone(), v4979_x_1.clone()], 0).finish();
        let v4982_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4974_x_1 = ctor(2, [v4982_x_3.clone(), v4982_x_2.clone(), v4982_x_1.clone()], 0).finish();
        let v4973_x_1 = c_l_lean_parser_tactic_vcalt_closed_0();
        let v4973_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4973_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4973_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4974_x_2 = f_l_lean_name_mkstr4(v4973_x_4.clone(), v4973_x_3.clone(), v4973_x_2.clone(), v4973_x_1.clone());
        let v4974_x_3 = c_l_lean_parser_tactic_vcalt_closed_0();
        ctor(9, [v4974_x_3.clone(), v4974_x_2.clone(), v4974_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcalt_closed_0 "Lean.Parser.Tactic.vcAlt._closed_0" = { s("vcAlt") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcAlts", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcalts "Lean.Parser.Tactic.vcAlts" = {
        let v4989_x_1 = c_l_lean_parser_tactic_vcalt();
        let v4987_x_1 = s("colGe");
        let v4988_x_1 = f_l_lean_name_mkstr1(v4987_x_1.clone());
        let v4989_x_2 = ctor(0, [v4988_x_1.clone()], 0).finish();
        let v4989_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4990_x_1 = ctor(2, [v4989_x_3.clone(), v4989_x_2.clone(), v4989_x_1.clone()], 0).finish();
        let v4990_x_2 = c_l_lean_parser_tactic_mspecialize_closed_5();
        let v4991_x_1 = ctor(1, [v4990_x_2.clone(), v4990_x_1.clone()], 0).finish();
        let v4985_x_1 = s("withPosition");
        let v4991_x_2 = f_l_lean_name_mkstr1(v4985_x_1.clone());
        let v4992_x_1 = ctor(1, [v4991_x_2.clone(), v4991_x_1.clone()], 0).finish();
        let v4998_x_1 = nat(0);
        let v4997_x_1 = s("tactic");
        let v4998_x_2 = f_l_lean_name_mkstr1(v4997_x_1.clone());
        let v4999_x_1 = ctor(7, [v4998_x_2.clone(), v4998_x_1.clone()], 0).finish();
        let v4999_x_2 = c_l_lean_parser_tactic_mrenamei_closed_9();
        let v4999_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v5000_x_1 = ctor(2, [v4999_x_3.clone(), v4999_x_2.clone(), v4999_x_1.clone()], 0).finish();
        let v5000_x_2 = c_l_lean_parser_tactic_mhave_closed_5();
        let v5001_x_1 = ctor(1, [v5000_x_2.clone(), v5000_x_1.clone()], 0).finish();
        let v4995_x_1 = s("with ");
        let v5001_x_2 = ctor(5, [v4995_x_1.clone()], 0).finish();
        let v5001_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4992_x_2 = ctor(2, [v5001_x_3.clone(), v5001_x_2.clone(), v5001_x_1.clone()], 0).finish();
        let v4992_x_3 = c_l_lean_parser_tactic_mclear_closed_3();
        let v4993_x_1 = ctor(2, [v4992_x_3.clone(), v4992_x_2.clone(), v4992_x_1.clone()], 0).finish();
        let v4983_x_1 = c_l_lean_parser_tactic_vcalts_closed_0();
        let v4983_x_2 = c_l_lean_parser_tactic_massumption_closed_2();
        let v4983_x_3 = c_l_lean_parser_tactic_massumption_closed_1();
        let v4983_x_4 = c_l_lean_parser_tactic_massumption_closed_0();
        let v4993_x_2 = f_l_lean_name_mkstr4(v4983_x_4.clone(), v4983_x_3.clone(), v4983_x_2.clone(), v4983_x_1.clone());
        let v4993_x_3 = c_l_lean_parser_tactic_vcalts_closed_0();
        ctor(9, [v4993_x_3.clone(), v4993_x_2.clone(), v4993_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcalts_closed_0 "Lean.Parser.Tactic.vcAlts._closed_0" = { s("vcAlts") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.spec", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_attr_spec "Lean.Parser.Attr.spec" = {
        let v1645_x_1 = nat(0);
        let v1644_x_1 = s("prio");
        let v1645_x_2 = f_l_lean_name_mkstr1(v1644_x_1.clone());
        let v1646_x_1 = ctor(7, [v1645_x_2.clone(), v1645_x_1.clone()], 0).finish();
        let v1646_x_2 = c_l_lean_parser_attr_spec_closed_12();
        let v1646_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v1647_x_1 = ctor(2, [v1646_x_3.clone(), v1646_x_2.clone(), v1646_x_1.clone()], 0).finish();
        let v1647_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v1648_x_1 = ctor(1, [v1647_x_2.clone(), v1647_x_1.clone()], 0).finish();
        let v1653_x_1 = 0u8;
        let v1653_x_2 = c_l_lean_parser_attr_spec_closed_3();
        let v1648_x_2 = ctor(6, [v1653_x_2.clone()], 1).u8(0, v1653_x_1).finish();
        let v1648_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v1649_x_1 = ctor(2, [v1648_x_3.clone(), v1648_x_2.clone(), v1648_x_1.clone()], 0).finish();
        let v1649_x_2 = nat(1022);
        let v1651_x_1 = c_l_lean_parser_attr_spec_closed_3();
        let v1651_x_2 = s("Attr");
        let v1651_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v1651_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v1649_x_3 = f_l_lean_name_mkstr4(v1651_x_4.clone(), v1651_x_3.clone(), v1651_x_2.clone(), v1651_x_1.clone());
        ctor(3, [v1649_x_3.clone(), v1649_x_2.clone(), v1649_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_0 "Lean.Parser.Attr.spec._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_1 "Lean.Parser.Attr.spec._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_12 "Lean.Parser.Attr.spec._closed_12" = {
        let v1642_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v1642_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_3 "Lean.Parser.Attr.spec._closed_3" = { s("spec") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_6 "Lean.Parser.Attr.spec._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_9 "Lean.Parser.Attr.spec._closed_9" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.vcgenDischarge", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_category_vcgendischarge "Lean.Parser.Category.vcgenDischarge" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.frameAlt", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_framealt "Lean.Parser.Tactic.frameAlt" = {
        let v2860_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v2859_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_7();
        let v2856_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2856_x_2 = c_l_lean_parser_tactic_framealt_closed_9();
        let v2856_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2857_x_1 = ctor(2, [v2856_x_3.clone(), v2856_x_2.clone(), v2856_x_1.clone()], 0).finish();
        let v2857_x_2 = c_l_lean_parser_tactic_invariantalts_closed_5();
        let v2858_x_1 = ctor(1, [v2857_x_2.clone(), v2857_x_1.clone()], 0).finish();
        let v2864_x_1 = c_l_lean_parser_tactic_framealt_closed_4();
        let v2864_x_2 = c_l_lean_parser_tactic_invariantcasealt_closed_4();
        let v2864_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2858_x_2 = ctor(2, [v2864_x_3.clone(), v2864_x_2.clone(), v2864_x_1.clone()], 0).finish();
        let v2858_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2859_x_2 = ctor(2, [v2858_x_3.clone(), v2858_x_2.clone(), v2858_x_1.clone()], 0).finish();
        let v2859_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2860_x_2 = ctor(2, [v2859_x_3.clone(), v2859_x_2.clone(), v2859_x_1.clone()], 0).finish();
        let v2860_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2861_x_1 = ctor(2, [v2860_x_3.clone(), v2860_x_2.clone(), v2860_x_1.clone()], 0).finish();
        let v2855_x_1 = c_l_lean_parser_tactic_framealt_closed_0();
        let v2855_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v2855_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v2855_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v2861_x_2 = f_l_lean_name_mkstr4(v2855_x_4.clone(), v2855_x_3.clone(), v2855_x_2.clone(), v2855_x_1.clone());
        let v2861_x_3 = c_l_lean_parser_tactic_framealt_closed_0();
        ctor(9, [v2861_x_3.clone(), v2861_x_2.clone(), v2861_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_0 "Lean.Parser.Tactic.frameAlt._closed_0" = { s("frameAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_4 "Lean.Parser.Tactic.frameAlt._closed_4" = {
        let v2863_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v2863_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_9 "Lean.Parser.Tactic.frameAlt._closed_9" = {
        let v2866_x_1 = s("colGt");
        let v2867_x_1 = f_l_lean_name_mkstr1(v2866_x_1.clone());
        let x_1 = ctor(0, [v2867_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_attr_spec_closed_12();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.vcgen", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_grind_vcgen "Lean.Parser.Tactic.Grind.vcgen" = {
        let v3556_x_1 = c_l_lean_parser_tactic_vcgen_closed_51();
        let v3556_x_2 = nat(1022);
        let v3555_x_1 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v3555_x_2 = s("Grind");
        let v3555_x_3 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3555_x_4 = c_l_lean_parser_attr_spec_closed_1();
        let v3555_x_5 = c_l_lean_parser_attr_spec_closed_0();
        let v3556_x_3 = f_l_lean_name_mkstr5(v3555_x_5.clone(), v3555_x_4.clone(), v3555_x_3.clone(), v3555_x_2.clone(), v3555_x_1.clone());
        ctor(3, [v3556_x_3.clone(), v3556_x_2.clone(), v3556_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantAlts", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_invariantalts "Lean.Parser.Tactic.invariantAlts" = {
        let v3719_x_1 = c_l_lean_parser_tactic_invariantcasealt();
        let v3719_x_2 = c_l_lean_parser_tactic_invariantdotalt();
        let v3719_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v3720_x_1 = ctor(2, [v3719_x_3.clone(), v3719_x_2.clone(), v3719_x_1.clone()], 0).finish();
        let v3720_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let v3720_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3721_x_1 = ctor(2, [v3720_x_3.clone(), v3720_x_2.clone(), v3720_x_1.clone()], 0).finish();
        let v3721_x_2 = c_l_lean_parser_tactic_invariantalts_closed_5();
        let v3722_x_1 = ctor(1, [v3721_x_2.clone(), v3721_x_1.clone()], 0).finish();
        let v3722_x_2 = c_l_lean_parser_tactic_invariantalts_closed_3();
        let v3715_x_1 = ctor(1, [v3722_x_2.clone(), v3722_x_1.clone()], 0).finish();
        let v3715_x_2 = c_l_lean_parser_tactic_invariantskw();
        let v3715_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3716_x_1 = ctor(2, [v3715_x_3.clone(), v3715_x_2.clone(), v3715_x_1.clone()], 0).finish();
        let v3714_x_1 = c_l_lean_parser_tactic_invariantalts_closed_0();
        let v3714_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3714_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3714_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3716_x_2 = f_l_lean_name_mkstr4(v3714_x_4.clone(), v3714_x_3.clone(), v3714_x_2.clone(), v3714_x_1.clone());
        let v3716_x_3 = c_l_lean_parser_tactic_invariantalts_closed_0();
        ctor(9, [v3716_x_3.clone(), v3716_x_2.clone(), v3716_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_0 "Lean.Parser.Tactic.invariantAlts._closed_0" = { s("invariantAlts") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_3 "Lean.Parser.Tactic.invariantAlts._closed_3" = { let x_1 = s("withPosition"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_5 "Lean.Parser.Tactic.invariantAlts._closed_5" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantCaseAlt", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_invariantcasealt "Lean.Parser.Tactic.invariantCaseAlt" = {
        let v3730_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v3729_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_7();
        let v3727_x_1 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        let v3727_x_2 = c_l_lean_parser_tactic_invariantcasealt_closed_4();
        let v3727_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3729_x_2 = ctor(2, [v3727_x_3.clone(), v3727_x_2.clone(), v3727_x_1.clone()], 0).finish();
        let v3729_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3730_x_2 = ctor(2, [v3729_x_3.clone(), v3729_x_2.clone(), v3729_x_1.clone()], 0).finish();
        let v3730_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3724_x_1 = ctor(2, [v3730_x_3.clone(), v3730_x_2.clone(), v3730_x_1.clone()], 0).finish();
        let v3723_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_0();
        let v3723_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3723_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3723_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3724_x_2 = f_l_lean_name_mkstr4(v3723_x_4.clone(), v3723_x_3.clone(), v3723_x_2.clone(), v3723_x_1.clone());
        let v3724_x_3 = c_l_lean_parser_tactic_invariantcasealt_closed_0();
        ctor(9, [v3724_x_3.clone(), v3724_x_2.clone(), v3724_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_0 "Lean.Parser.Tactic.invariantCaseAlt._closed_0" = { s("invariantCaseAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_4 "Lean.Parser.Tactic.invariantCaseAlt._closed_4" = {
        let v3726_x_1 = s("| ");
        let x_1 = ctor(5, [v3726_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_8();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_7 "Lean.Parser.Tactic.invariantCaseAlt._closed_7" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantDotAlt", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_invariantdotalt "Lean.Parser.Tactic.invariantDotAlt" = {
        let v3735_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v3743_x_1 = G_L_LEAN_CDOTTK.get().clone();
        let v3743_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_8();
        let v3743_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3735_x_2 = ctor(2, [v3743_x_3.clone(), v3743_x_2.clone(), v3743_x_1.clone()], 0).finish();
        let v3735_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3736_x_1 = ctor(2, [v3735_x_3.clone(), v3735_x_2.clone(), v3735_x_1.clone()], 0).finish();
        let v3737_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_0();
        let v3737_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3737_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3737_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3736_x_2 = f_l_lean_name_mkstr4(v3737_x_4.clone(), v3737_x_3.clone(), v3737_x_2.clone(), v3737_x_1.clone());
        let v3736_x_3 = c_l_lean_parser_tactic_invariantdotalt_closed_0();
        ctor(9, [v3736_x_3.clone(), v3736_x_2.clone(), v3736_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_0 "Lean.Parser.Tactic.invariantDotAlt._closed_0" = { s("invariantDotAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_1 "Lean.Parser.Tactic.invariantDotAlt._closed_1" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_12 "Lean.Parser.Tactic.invariantDotAlt._closed_12" = {
        let v3732_x_1 = s("colGe");
        let x_1 = f_l_lean_name_mkstr1(v3732_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_15 "Lean.Parser.Tactic.invariantDotAlt._closed_15" = {
        let x_1 = nat(0);
        let v3734_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v3734_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_16 "Lean.Parser.Tactic.invariantDotAlt._closed_16" = {
        let x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_15();
        let x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_8 "Lean.Parser.Tactic.invariantDotAlt._closed_8" = {
        let v3741_x_1 = s("ppLine");
        let v3742_x_1 = f_l_lean_name_mkstr1(v3741_x_1.clone());
        let x_1 = ctor(0, [v3742_x_1.clone()], 0).finish();
        let v3739_x_1 = s("ppDedent");
        let x_2 = f_l_lean_name_mkstr1(v3739_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantsKW", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_invariantskw "Lean.Parser.Tactic.invariantsKW" = {
        let v3746_x_1 = 0u8;
        let v3746_x_2 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3747_x_1 = ctor(6, [v3746_x_2.clone()], 1).u8(0, v3746_x_1).finish();
        let v3745_x_1 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3745_x_2 = c_l_lean_parser_tactic_invariantskw_closed_5();
        let v3747_x_2 = f_l_lean_name_mkstr2(v3745_x_2.clone(), v3745_x_1.clone());
        let v3747_x_3 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3748_x_1 = ctor(9, [v3747_x_3.clone(), v3747_x_2.clone(), v3747_x_1.clone()], 0).finish();
        let v3752_x_1 = 0u8;
        let v3752_x_2 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3753_x_1 = ctor(6, [v3752_x_2.clone()], 1).u8(0, v3752_x_1).finish();
        let v3751_x_1 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3751_x_2 = c_l_lean_parser_tactic_invariantskw_closed_5();
        let v3753_x_2 = f_l_lean_name_mkstr2(v3751_x_2.clone(), v3751_x_1.clone());
        let v3753_x_3 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3748_x_2 = ctor(9, [v3753_x_3.clone(), v3753_x_2.clone(), v3753_x_1.clone()], 0).finish();
        let v3748_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v3749_x_1 = ctor(2, [v3748_x_3.clone(), v3748_x_2.clone(), v3748_x_1.clone()], 0).finish();
        let v3744_x_1 = c_l_lean_parser_tactic_invariantskw_closed_0();
        let v3744_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3744_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3744_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3749_x_2 = f_l_lean_name_mkstr4(v3744_x_4.clone(), v3744_x_3.clone(), v3744_x_2.clone(), v3744_x_1.clone());
        let v3749_x_3 = c_l_lean_parser_tactic_invariantskw_closed_0();
        ctor(9, [v3749_x_3.clone(), v3749_x_2.clone(), v3749_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_0 "Lean.Parser.Tactic.invariantsKW._closed_0" = { s("invariantsKW") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_3 "Lean.Parser.Tactic.invariantsKW._closed_3" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_4 "Lean.Parser.Tactic.invariantsKW._closed_4" = { s("invariants ") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_5 "Lean.Parser.Tactic.invariantsKW._closed_5" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_9 "Lean.Parser.Tactic.invariantsKW._closed_9" = { s("invariants? ") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgen", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcgen "Lean.Parser.Tactic.vcgen" = {
        let v5047_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_8();
        let v5046_x_1 = 0u8;
        let v5046_x_2 = s(" with ");
        let v5047_x_2 = ctor(6, [v5046_x_2.clone()], 1).u8(0, v5046_x_1).finish();
        let v5047_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5048_x_1 = ctor(2, [v5047_x_3.clone(), v5047_x_2.clone(), v5047_x_1.clone()], 0).finish();
        let v5048_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5049_x_1 = ctor(1, [v5048_x_2.clone(), v5048_x_1.clone()], 0).finish();
        let v5049_x_2 = c_l_lean_parser_tactic_vcgen_closed_51();
        let v5049_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5050_x_1 = ctor(2, [v5049_x_3.clone(), v5049_x_2.clone(), v5049_x_1.clone()], 0).finish();
        let v5050_x_2 = nat(1022);
        let v5002_x_1 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v5002_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5002_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5002_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5050_x_3 = f_l_lean_name_mkstr4(v5002_x_4.clone(), v5002_x_3.clone(), v5002_x_2.clone(), v5002_x_1.clone());
        ctor(3, [v5050_x_3.clone(), v5050_x_2.clone(), v5050_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_0 "Lean.Parser.Tactic.vcgen._closed_0" = { s("vcgen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_10 "Lean.Parser.Tactic.vcgen._closed_10" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_12 "Lean.Parser.Tactic.vcgen._closed_12" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_5 "Lean.Parser.Tactic.vcgen._closed_5" = { let x_1 = s(" ["); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_51 "Lean.Parser.Tactic.vcgen._closed_51" = {
        let v5040_x_1 = s("]");
        let v5041_x_1 = ctor(5, [v5040_x_1.clone()], 0).finish();
        let v5037_x_1 = 0u8;
        let v5037_x_2 = c_l_lean_parser_tactic_vcgen_closed_12();
        let v5037_x_3 = c_l_lean_parser_tactic_vcgen_closed_10();
        let v5037_x_4 = c_l_lean_parser_tactic_framealt_closed_4();
        let v5038_x_1 = ctor(10, [v5037_x_4.clone(), v5037_x_3.clone(), v5037_x_2.clone()], 1).u8(0, v5037_x_1).finish();
        let v5038_x_2 = c_l_lean_parser_tactic_vcgen_closed_5();
        let v5038_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5041_x_2 = ctor(2, [v5038_x_3.clone(), v5038_x_2.clone(), v5038_x_1.clone()], 0).finish();
        let v5041_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5042_x_1 = ctor(2, [v5041_x_3.clone(), v5041_x_2.clone(), v5041_x_1.clone()], 0).finish();
        let v5042_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5043_x_1 = ctor(1, [v5042_x_2.clone(), v5042_x_1.clone()], 0).finish();
        let v5034_x_1 = c_l_lean_parser_tactic_framealt_closed_4();
        let v5034_x_2 = c_l_lean_parser_tactic_framealt_closed_9();
        let v5034_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5035_x_1 = ctor(2, [v5034_x_3.clone(), v5034_x_2.clone(), v5034_x_1.clone()], 0).finish();
        let v5035_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5036_x_1 = ctor(1, [v5035_x_2.clone(), v5035_x_1.clone()], 0).finish();
        let v5032_x_1 = 0u8;
        let v5032_x_2 = s(" simplifying_assumptions");
        let v5036_x_2 = ctor(6, [v5032_x_2.clone()], 1).u8(0, v5032_x_1).finish();
        let v5036_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5043_x_2 = ctor(2, [v5036_x_3.clone(), v5036_x_2.clone(), v5036_x_1.clone()], 0).finish();
        let v5043_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5044_x_1 = ctor(2, [v5043_x_3.clone(), v5043_x_2.clone(), v5043_x_1.clone()], 0).finish();
        let v5044_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let x_1 = ctor(1, [v5044_x_2.clone(), v5044_x_1.clone()], 0).finish();
        let v5029_x_1 = c_l_lean_parser_tactic_invariantalts();
        let v5029_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5030_x_1 = ctor(1, [v5029_x_2.clone(), v5029_x_1.clone()], 0).finish();
        let v5023_x_1 = c_l_lean_parser_tactic_framealt();
        let v5023_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let v5023_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5024_x_1 = ctor(2, [v5023_x_3.clone(), v5023_x_2.clone(), v5023_x_1.clone()], 0).finish();
        let v5021_x_1 = s("many1");
        let v5024_x_2 = f_l_lean_name_mkstr1(v5021_x_1.clone());
        let v5025_x_1 = ctor(1, [v5024_x_2.clone(), v5024_x_1.clone()], 0).finish();
        let v5025_x_2 = c_l_lean_parser_tactic_invariantalts_closed_3();
        let v5026_x_1 = ctor(1, [v5025_x_2.clone(), v5025_x_1.clone()], 0).finish();
        let v5019_x_1 = 0u8;
        let v5019_x_2 = s(" frames ");
        let v5026_x_2 = ctor(6, [v5019_x_2.clone()], 1).u8(0, v5019_x_1).finish();
        let v5026_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5027_x_1 = ctor(2, [v5026_x_3.clone(), v5026_x_2.clone(), v5026_x_1.clone()], 0).finish();
        let v5027_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5028_x_1 = ctor(1, [v5027_x_2.clone(), v5027_x_1.clone()], 0).finish();
        let v5015_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_15();
        let v5014_x_1 = 0u8;
        let v5014_x_2 = s(" until ");
        let v5015_x_2 = ctor(6, [v5014_x_2.clone()], 1).u8(0, v5014_x_1).finish();
        let v5015_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5016_x_1 = ctor(2, [v5015_x_3.clone(), v5015_x_2.clone(), v5015_x_1.clone()], 0).finish();
        let v5016_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5017_x_1 = ctor(1, [v5016_x_2.clone(), v5016_x_1.clone()], 0).finish();
        let v5008_x_1 = s("] ");
        let v5009_x_1 = ctor(5, [v5008_x_1.clone()], 0).finish();
        let v5004_x_1 = 1u8;
        let v5004_x_2 = c_l_lean_parser_tactic_vcgen_closed_12();
        let v5004_x_3 = c_l_lean_parser_tactic_vcgen_closed_10();
        let v5053_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPLEMMA.get().clone();
        let v5053_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPERASE.get().clone();
        let v5053_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v5054_x_1 = ctor(2, [v5053_x_3.clone(), v5053_x_2.clone(), v5053_x_1.clone()], 0).finish();
        let v5054_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPSTAR.get().clone();
        let v5054_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v5004_x_4 = ctor(2, [v5054_x_3.clone(), v5054_x_2.clone(), v5054_x_1.clone()], 0).finish();
        let v5005_x_1 = ctor(10, [v5004_x_4.clone(), v5004_x_3.clone(), v5004_x_2.clone()], 1).u8(0, v5004_x_1).finish();
        let v5052_x_1 = s("withoutPosition");
        let v5005_x_2 = f_l_lean_name_mkstr1(v5052_x_1.clone());
        let v5006_x_1 = ctor(1, [v5005_x_2.clone(), v5005_x_1.clone()], 0).finish();
        let v5006_x_2 = c_l_lean_parser_tactic_vcgen_closed_5();
        let v5006_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5009_x_2 = ctor(2, [v5006_x_3.clone(), v5006_x_2.clone(), v5006_x_1.clone()], 0).finish();
        let v5009_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5010_x_1 = ctor(2, [v5009_x_3.clone(), v5009_x_2.clone(), v5009_x_1.clone()], 0).finish();
        let v5010_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5012_x_1 = ctor(1, [v5010_x_2.clone(), v5010_x_1.clone()], 0).finish();
        let v5022_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v5011_x_1 = 0u8;
        let v5011_x_2 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v5022_x_2 = ctor(6, [v5011_x_2.clone()], 1).u8(0, v5011_x_1).finish();
        let v5022_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5012_x_2 = ctor(2, [v5022_x_3.clone(), v5022_x_2.clone(), v5022_x_1.clone()], 0).finish();
        let v5012_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5017_x_2 = ctor(2, [v5012_x_3.clone(), v5012_x_2.clone(), v5012_x_1.clone()], 0).finish();
        let v5017_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5028_x_2 = ctor(2, [v5017_x_3.clone(), v5017_x_2.clone(), v5017_x_1.clone()], 0).finish();
        let v5028_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5030_x_2 = ctor(2, [v5028_x_3.clone(), v5028_x_2.clone(), v5028_x_1.clone()], 0).finish();
        let v5030_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let x_2 = ctor(2, [v5030_x_3.clone(), v5030_x_2.clone(), v5030_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischarge.quot", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcgendischarge_quot "Lean.Parser.Tactic.vcgenDischarge.quot" = {
        let v5056_x_1 = s(")");
        let v5057_x_1 = ctor(5, [v5056_x_1.clone()], 0).finish();
        let v5057_x_2 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_8();
        let v5057_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5058_x_1 = ctor(2, [v5057_x_3.clone(), v5057_x_2.clone(), v5057_x_1.clone()], 0).finish();
        let v5064_x_1 = s("`(vcgenDischarge| ");
        let v5058_x_2 = ctor(5, [v5064_x_1.clone()], 0).finish();
        let v5058_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5059_x_1 = ctor(2, [v5058_x_3.clone(), v5058_x_2.clone(), v5058_x_1.clone()], 0).finish();
        let v5059_x_2 = nat(1024);
        let v5062_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_1();
        let v5062_x_2 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_3();
        let v5059_x_3 = f_l_lean_name_mkstr2(v5062_x_2.clone(), v5062_x_1.clone());
        let v5060_x_1 = ctor(3, [v5059_x_3.clone(), v5059_x_2.clone(), v5059_x_1.clone()], 0).finish();
        let v5060_x_2 = nat(1024);
        let v5061_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_1();
        let v5061_x_2 = s("Term");
        let v5061_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5061_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5060_x_3 = f_l_lean_name_mkstr4(v5061_x_4.clone(), v5061_x_3.clone(), v5061_x_2.clone(), v5061_x_1.clone());
        ctor(3, [v5060_x_3.clone(), v5060_x_2.clone(), v5060_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_1 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_1" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_3 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_3" = { s("vcgenDischarge") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_8 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_8" = {
        let x_1 = nat(0);
        let v5065_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_3();
        let x_2 = f_l_lean_name_mkstr1(v5065_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischargeGrind", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcgendischargegrind "Lean.Parser.Tactic.vcgenDischargeGrind" = {
        let v5071_x_1 = nat(0);
        let v5070_x_1 = s("grind");
        let v5071_x_2 = f_l_lean_name_mkstr1(v5070_x_1.clone());
        let v5072_x_1 = ctor(7, [v5071_x_2.clone(), v5071_x_1.clone()], 0).finish();
        let v5072_x_2 = nat(1022);
        let v5068_x_1 = s("vcgenDischargeGrind");
        let v5068_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5068_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5068_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5072_x_3 = f_l_lean_name_mkstr4(v5068_x_4.clone(), v5068_x_3.clone(), v5068_x_2.clone(), v5068_x_1.clone());
        ctor(3, [v5072_x_3.clone(), v5072_x_2.clone(), v5072_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischargeTactic", module = "Std.Tactic.Do.Syntax")] pub c_l_lean_parser_tactic_vcgendischargetactic "Lean.Parser.Tactic.vcgenDischargeTactic" = {
        let v5077_x_1 = nat(0);
        let v5076_x_1 = s("tactic");
        let v5077_x_2 = f_l_lean_name_mkstr1(v5076_x_1.clone());
        let v5078_x_1 = ctor(7, [v5077_x_2.clone(), v5077_x_1.clone()], 0).finish();
        let v5078_x_2 = nat(1022);
        let v5074_x_1 = s("vcgenDischargeTactic");
        let v5074_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5074_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5074_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5078_x_3 = f_l_lean_name_mkstr4(v5074_x_4.clone(), v5074_x_3.clone(), v5074_x_2.clone(), v5074_x_1.clone());
        ctor(3, [v5078_x_3.clone(), v5078_x_2.clone(), v5078_x_1.clone()], 0).finish()
    } }
}
