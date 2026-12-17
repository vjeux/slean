//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `Char` literals (case conversion, classification,
//! `toNat`, `toString`, `val`, comparisons), `Char.ofNatAux`, `default`, and the `Nat.digitChar`
//! disequalities.

use super::util::eval_prop_step;
use super::*;
use lean_obj::closure::Closure;
use lean_types::lean::to_expr::ToExprApi as _;

crate::static_name! {
    N_TO_LOWER = "Char.toLower";
    N_TO_UPPER = "Char.toUpper";
    N_TO_NAT = "Char.toNat";
    N_IS_WHITESPACE = "Char.isWhitespace";
    N_IS_UPPER = "Char.isUpper";
    N_IS_LOWER = "Char.isLower";
    N_IS_ALPHA = "Char.isAlpha";
    N_IS_DIGIT = "Char.isDigit";
    N_IS_ALPHANUM = "Char.isAlphanum";
    N_TO_STRING = "ToString.toString";
    N_VAL = "Char.val";
    N_OF_NAT_AUX = "Char.ofNatAux";
    N_DEFAULT = "Inhabited.default";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_DIGIT_CHAR = "Nat.digitChar";
    N_DIGIT_CHAR_NE = "Nat.digitChar_ne";
    N_EQ_FALSE = "eq_false";
    N_NE_SYMM = "Ne.symm";
    N_CHAR = "Char";
}

/// `Char.fromExpr? e` (`getCharValue?`).
pub(super) fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<u32>> {
    crate::meta::lit_values::get_char_value_q(m.meta_m(), e)
}

/// `toExpr c` through the compiled `ToExpr Char`.
pub(super) fn to_expr(c: u32) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_CHAR
        .get()
        .to_expr()
        .clone();
    Expr::from_obj(Closure::from_obj(inst).apply1(lean_types::Boxed::new(c).into_obj()))
}

/// `toExpr s` through the compiled `ToExpr String`.
pub(super) fn string_to_expr(s: &str) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_STRING
        .get()
        .to_expr()
        .clone();
    Expr::from_obj(Closure::from_obj(inst).apply1(lean_obj::LString::new(s).into_obj()))
}

fn to_expr_u32(v: u32) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT32
        .get()
        .to_expr()
        .clone();
    Expr::from_obj(Closure::from_obj(inst).apply1(lean_types::Boxed::new(v).into_obj()))
}

fn is_upper(c: u32) -> bool {
    (65..=90).contains(&c)
}
fn is_lower(c: u32) -> bool {
    (97..=122).contains(&c)
}
fn is_digit(c: u32) -> bool {
    (48..=57).contains(&c)
}
fn as_char(c: u32) -> char {
    char::from_u32(c).unwrap_or('\0')
}

/// `reduceUnary declName op arity e`.
fn reduce_unary(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(u32) -> Expr,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(c) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(op(c)))
}

fn bin_args(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(u32, u32)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(a) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(b) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((a, b)))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(u32, u32) -> bool,
) -> R<Step> {
    match bin_args(m, e, decl, arity)? {
        Some((a, b)) => eval_prop_step(m, e, op(a, b)),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    op: impl Fn(u32, u32) -> bool,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, 4)? {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(a, b))),
        None => dcontinue(),
    })
}

const DIGIT_CHARS: [u32; 17] = [
    b'0' as u32,
    b'1' as u32,
    b'2' as u32,
    b'3' as u32,
    b'4' as u32,
    b'5' as u32,
    b'6' as u32,
    b'7' as u32,
    b'8' as u32,
    b'9' as u32,
    b'a' as u32,
    b'b' as u32,
    b'c' as u32,
    b'd' as u32,
    b'e' as u32,
    b'f' as u32,
    b'*' as u32,
];

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Char.fromExpr? e`: `getCharValue? e`.
    #[lean_obj::lean_export("Lean.Char.fromExpr?", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn from_expr_q(
        m: &mut SimpM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u32>>> {
        use lean_types::containers::OptionApi as _;
        Ok(lean_types::Option::from_option(
            super::from_expr(m, &e)?.map(lean_types::Boxed::new),
        ))
    }

    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceToLower",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:43",
        keys = "c:Char.toLower:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceToLower", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_lower(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_TO_LOWER.get(), 1, |c| {
            to_expr(if is_upper(c) { c + 32 } else { c })
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceToUpper",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:45",
        keys = "c:Char.toUpper:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceToUpper", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_upper(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_TO_UPPER.get(), 1, |c| {
            to_expr(if is_lower(c) { c - 32 } else { c })
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceToNat",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:47",
        keys = "c:Char.toNat:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceToNat", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_nat(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_TO_NAT.get(), 1, |c| {
            crate::data::vocab::expr::mk_nat_lit(Nat::from_u64(u64::from(c)))
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsWhitespace",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:49",
        keys = "c:Char.isWhitespace:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsWhitespace", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_whitespace(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_WHITESPACE.get(), 1, |c| {
            to_expr_bool(c == 32 || c == 9 || c == 13 || c == 10)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsUpper",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:51",
        keys = "c:Char.isUpper:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsUpper", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_upper(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_UPPER.get(), 1, |c| to_expr_bool(is_upper(c)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsLower",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:53",
        keys = "c:Char.isLower:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsLower", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_lower(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_LOWER.get(), 1, |c| to_expr_bool(is_lower(c)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsAlpha",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:55",
        keys = "c:Char.isAlpha:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsAlpha", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_alpha(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_ALPHA.get(), 1, |c| {
            to_expr_bool(is_upper(c) || is_lower(c))
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsDigit",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:57",
        keys = "c:Char.isDigit:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsDigit", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_digit(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_DIGIT.get(), 1, |c| to_expr_bool(is_digit(c)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceIsAlphaNum",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:59",
        keys = "c:Char.isAlphanum:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceIsAlphaNum", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_is_alpha_num(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_IS_ALPHANUM.get(), 1, |c| {
            to_expr_bool(is_upper(c) || is_lower(c) || is_digit(c))
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceToString",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:61",
        keys = "c:ToString.toString:3 c:Char:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceToString", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_string(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_TO_STRING.get(), 3, |c| {
            string_to_expr(&as_char(c).to_string())
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceVal",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:63",
        keys = "p:Char:0:0 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceVal", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_val(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_VAL.get(), 1) else {
            return Ok(dcontinue());
        };
        let Some(c) = from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(to_expr_u32(c)))
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:69",
        keys = "c:LT.lt:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:71",
        keys = "c:LE.le:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:73",
        keys = "c:LT.lt:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:75",
        keys = "c:LE.le:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:77",
        keys = "c:Eq:3 c:Char:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_EQ.get(), 3, |a, b| a == b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Char.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:79",
        keys = "c:Not:1 c:Eq:3 c:Char:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceNe", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_NE.get(), 3, |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:81",
        keys = "c:BEq.beq:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BEQ.get(), |a, b| a == b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:83",
        keys = "c:bne:4 c:Char:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, e, N_BNE.get(), |a, b| a != b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:95",
        keys = "c:Char.ofNat:1 *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("Char.isValue", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if from_expr(m, &e)?.is_none() {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(e))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceOfNatAux",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:100",
        keys = "c:Char.ofNatAux:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceOfNatAux", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_nat_aux(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_OF_NAT_AUX.get(), 2) else {
            return Ok(dcontinue());
        };
        let Some(n) = super::super::nat::from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let c = match n.to_u64() {
            Some(v) if v < 0xd800 || (0xdfff < v && v < 0x110000) => v as u32,
            _ => 0,
        };
        Ok(TransformStep::done(to_expr(c)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Char.reduceDefault",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:106",
        keys = "c:Inhabited.default:2 c:Char:0 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.reduceDefault", monad = MetaSimpM, boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn reduce_default(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if let_expr_m(m, &e, N_DEFAULT.get(), 2).is_none() {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(to_expr(u32::from(b'A'))))
    }
    /// `Nat.reduceDigitCharEq`.
    #[lean_obj::builtin_simproc(
        decl = "Char.Nat.reduceDigitCharEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:113",
        keys = "c:Eq:3 c:Char:0 c:Nat.digitChar:1 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn nat_reduce_digit_char_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let lhs = app_fn_arg(&e);
        let rhs = crate::data::vocab::expr::app_arg_bang(&e);
        if !is_app_of_arity(&lhs, N_DIGIT_CHAR.get(), 1) {
            return Ok(scontinue());
        }
        let Some(c) = from_expr(m, &rhs)? else {
            return Ok(scontinue());
        };
        if DIGIT_CHARS.contains(&c) {
            return Ok(scontinue());
        }
        let n = crate::data::vocab::expr::app_arg_bang(&lhs);
        let ne = Expr::app(
            Expr::app(Expr::app(mk_const(N_DIGIT_CHAR_NE.get()), n), rhs),
            crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
                .get()
                .clone(),
        );
        let proof = Expr::app(Expr::app(mk_const(N_EQ_FALSE.get()), e.clone()), ne);
        Ok(Step::done(mk_result(
            mk_const(N_FALSE.get()),
            Some(proof),
            true,
        )))
    }
    /// `Nat.reduceEqDigitChar`.
    #[lean_obj::builtin_simproc(
        decl = "Char.Nat.reduceEqDigitChar",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Char.lean:130",
        keys = "c:Eq:3 c:Char:0 * c:Nat.digitChar:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Char.Nat.reduceEqDigitChar", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn nat_reduce_eq_digit_char(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let char_expr = app_fn_arg(&e);
        let digit_char_expr = crate::data::vocab::expr::app_arg_bang(&e);
        if !is_app_of_arity(&digit_char_expr, N_DIGIT_CHAR.get(), 1) {
            return Ok(scontinue());
        }
        let Some(c) = from_expr(m, &char_expr)? else {
            return Ok(scontinue());
        };
        if DIGIT_CHARS.contains(&c) {
            return Ok(scontinue());
        }
        let n = crate::data::vocab::expr::app_arg_bang(&digit_char_expr);
        let ne = Expr::app(
            Expr::app(
                Expr::app(mk_const(N_DIGIT_CHAR_NE.get()), n),
                char_expr.clone(),
            ),
            crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
                .get()
                .clone(),
        );
        let one = Level::succ(Level::zero());
        let ne_symm = [mk_const(N_CHAR.get()), digit_char_expr, char_expr, ne]
            .into_iter()
            .fold(
                Expr::r#const(N_NE_SYMM.get().clone(), List::cons(one, List::nil())),
                Expr::app,
            );
        let proof = Expr::app(Expr::app(mk_const(N_EQ_FALSE.get()), e.clone()), ne_symm);
        Ok(Step::done(mk_result(
            mk_const(N_FALSE.get()),
            Some(proof),
            true,
        )))
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_1", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_1 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_1" = { let x_1 = 42u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_10", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_10 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_10" = { let x_1 = 55u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_11", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_11 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_11" = { let x_1 = 54u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_12", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_12 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_12" = { let x_1 = 53u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_13", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_13 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_13" = { let x_1 = 52u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_14", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_14 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_14" = { let x_1 = 51u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_15", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_15 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_15" = { let x_1 = 50u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_16", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_16 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_16" = { let x_1 = 49u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_17", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_17 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_17" = { let x_1 = 48u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_2", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_2 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_2" = { let x_1 = 102u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_3", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_3 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_3" = { let x_1 = 101u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_4", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_4 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_4" = { let x_1 = 100u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_5", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_5 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_5" = { let x_1 = 99u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_6", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_6 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_6" = { let x_1 = 98u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_7", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_7 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_7" = { let x_1 = 97u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_8", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_8 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_8" = { let x_1 = 57u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_9", module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char")] pub c_l_char_nat_reducedigitchareq_redarg_closed_3_boxed_const_9 "Char.Nat.reduceDigitCharEq._redArg._closed_3._boxed_const_9" = { let x_1 = 56u32; boxed(x_1 as usize) } }
}
