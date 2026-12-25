//! More of Lean v4.37.0's `src/Lean/Level.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on lean-obj's safe API: the level pretty printer's `PP.toResult`, `Result.succ`/`max`/`imax`
//! and `Result.quote`, and `Level.quote`.

use crate::data::names::name;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::lean::level::{Level, LevelView, Result as PResult, ResultApi as _, ResultView};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `Result.succ`.
pub fn result_succ(r: PResult) -> PResult {
    match r.view() {
        ResultView::Offset { a0, a1 } => PResult::offset(a0.clone(), a1.add(&Nat::from_u64(1))),
        ResultView::Num { a0 } => PResult::num(a0.add(&Nat::from_u64(1))),
        _ => PResult::offset(r.clone(), Nat::from_u64(1)),
    }
}

/// `Result.max`.
pub fn result_max(f: PResult, g: PResult) -> PResult {
    match g.view() {
        ResultView::MaxNode { a0 } => PResult::max_node(List::cons(f, a0.clone())),
        _ => PResult::max_node(List::from_vec(vec![f, g.clone()])),
    }
}

/// `Result.imax`.
pub fn result_imax(f: PResult, g: PResult) -> PResult {
    match g.view() {
        ResultView::ImaxNode { a0 } => PResult::imax_node(List::cons(f, a0.clone())),
        _ => PResult::imax_node(List::from_vec(vec![f, g.clone()])),
    }
}

/// `PP.toResult l` under the context `{ mvars, lIndex? }`.
pub fn to_result(l: &Level, mvars: bool, l_index: &Obj) -> PResult {
    match l.view() {
        LevelView::Zero { .. } => PResult::num(Nat::from_u64(0)),
        LevelView::Succ { a0, .. } => result_succ(to_result(a0, mvars, l_index)),
        LevelView::Max { a0, a1, .. } => {
            let a = to_result(a0, mvars, l_index);
            let b = to_result(a1, mvars, l_index);
            result_max(a, b)
        }
        LevelView::Imax { a0, a1, .. } => {
            let a = to_result(a0, mvars, l_index);
            let b = to_result(a1, mvars, l_index);
            result_imax(a, b)
        }
        LevelView::Param { a0, .. } => PResult::leaf(a0.clone()),
        LevelView::Mvar { a0, .. } => {
            if !mvars {
                return PResult::leaf(name(&["_"]));
            }
            let r = lean_obj::closure::Closure::from_obj(l_index.clone())
                .into_apply1(a0.clone().into_obj());
            match LOption::<Nat>::from_obj(r).get() {
                // `Name.num (Name.mkSimple "?u") (i + 1)`
                Some(i) => PResult::leaf(Name::num(name(&["?u"]), i.add(&Nat::from_u64(1)))),
                // `n.name.replacePrefix `_uniq (Name.mkSimple "?_mvar")`
                None => {
                    use lean_types::lean::level::LevelMVarIdApi as _;
                    let n = slean_init::core_data::init::meta::defs::name_replace_prefix(
                        a0.name().clone(),
                        &name(&["_uniq"]),
                        &name(&["?_mvar"]),
                    );
                    PResult::leaf(n)
                }
            }
        }
    }
}

/// `Syntax.node info kind args`.
fn node(kind: Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), kind, LArray::from_vec(args))
}

/// `Syntax.atom info val`.
fn atom(val: &str) -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(val))
}

/// `Syntax.mkNumLit (toString n)` (`quote n`).
fn num_lit(n: &Nat) -> Syntax {
    let digits = slean_init::core_data::init::data::repr::nat_repr_fast(n.clone());
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(digits, SourceInfo::none())
            .into_obj(),
    )
}

/// `Result.quote r prec`: the level's syntax (`Unhygienic.run` quotations: every info is
/// `none`), parenthesized when `prec > 0` and it is an offset, `max` or `imax`.
pub fn result_quote(r: &PResult, prec: &Nat) -> Syntax {
    let s = match r.view() {
        ResultView::Leaf { a0 } => {
            return Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident(a0.clone()).into_obj(),
            );
        }
        ResultView::Num { a0 } => return num_lit(a0),
        ResultView::Offset { a0, a1 } if a1.to_u64() == Some(0) => return result_quote(a0, prec),
        ResultView::Offset { a0, a1 } => node(
            name(&["Lean", "Parser", "Level", "addLit"]),
            vec![result_quote(a0, &Nat::from_u64(65)), atom("+"), num_lit(a1)],
        ),
        ResultView::MaxNode { a0 } => {
            let args: Vec<Syntax> = a0
                .iter()
                .map(|x| result_quote(x, &Nat::from_u64(1024)))
                .collect();
            node(
                name(&["Lean", "Parser", "Level", "max"]),
                vec![atom("max"), node(name(&["null"]), args)],
            )
        }
        ResultView::ImaxNode { a0 } => {
            let args: Vec<Syntax> = a0
                .iter()
                .map(|x| result_quote(x, &Nat::from_u64(1024)))
                .collect();
            node(
                name(&["Lean", "Parser", "Level", "imax"]),
                vec![atom("imax"), node(name(&["null"]), args)],
            )
        }
    };
    if prec.to_u64() != Some(0) {
        node(
            name(&["Lean", "Parser", "Level", "paren"]),
            vec![atom("("), s, atom(")")],
        )
    } else {
        s
    }
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.Level.PP.Result.succ`.
    #[lean_obj::lean_export("Lean.Level.PP.Result.succ")]
    pub fn result_succ(r: PResult) -> PResult {
        super::result_succ(r)
    }
    /// `Lean.Level.PP.Result.max`.
    #[lean_obj::lean_export("Lean.Level.PP.Result.max")]
    pub fn result_max(f: PResult, g: PResult) -> PResult {
        super::result_max(f, g)
    }
    /// `Lean.Level.PP.Result.imax`.
    #[lean_obj::lean_export("Lean.Level.PP.Result.imax")]
    pub fn result_imax(f: PResult, g: PResult) -> PResult {
        super::result_imax(f, g)
    }
    /// `Lean.Level.PP.toResult` (`ReaderM Context`: the context `{ mvars, lIndex? }`, its closure
    /// in object field 0 and `mvars` in scalar byte 0).
    #[lean_obj::lean_export("Lean.Level.PP.toResult", boxed)]
    pub fn to_result(l: Level, ctx: &lean_types::lean::level::Context) -> PResult {
        let c = ctx.as_obj().ctor().expect("a PP.Context");
        let l_index = c.field(0).clone();
        let mvars = c.u8(0) != 0;
        super::to_result(&l, mvars, &l_index)
    }
    /// `Lean.Level.PP.Result.quote`.
    #[lean_obj::lean_export("Lean.Level.PP.Result.quote", boxed)]
    pub fn result_quote(r: PResult, prec: &Nat) -> Syntax {
        super::result_quote(&r, prec)
    }
    /// `Lean.Level.quote u prec mvars lIndex?`.
    #[lean_obj::lean_export("Lean.Level.quote", boxed)]
    pub fn level_quote(u: Level, prec: &Nat, mvars: bool, l_index: Obj) -> Syntax {
        super::result_quote(&super::to_result(&u, mvars, &l_index), prec)
    }
}

/// `Format.paren f`: `group (nest 1 ("(" ++ f ++ ")"))` (Init/Data/Format/Basic.lean).
fn fmt_paren(
    f: lean_types::init::data::format::basic::Format,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
    let t = |s: &str| Format::text(LString::new(s));
    let inner = Format::append(Format::append(t("("), f), t(")"));
    Format::group(
        Format::nest(lean_obj::Int::from_i64(1), inner),
        FlattenBehavior::AllOrNone,
    )
}

/// `Result.format r top` (src/Lean/Level.lean): a leaf's name, a number, `f + k`, `max fs` and
/// `imax fs` (their arguments each after a line break, the whole grouped), parenthesized unless
/// `top`.
pub fn result_format(r: &PResult, top: bool) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
    let t = |s: &str| Format::text(LString::new(s));
    let paren_if_false = |f: Format, b: bool| if b { f } else { fmt_paren(f) };
    // `formatLst`: from the last one on, `Format.line ++ format r false ++ formatLst rs`
    let lst = |fs: &List<PResult>| {
        let mut each: Vec<Format> = (fs.iter())
            .map(|x| Format::append(Format::line(), result_format(x, false)))
            .collect();
        let mut out = Format::nil();
        while let Some(f) = each.pop() {
            out = Format::append(f, out);
        }
        out
    };
    match r.view() {
        ResultView::Leaf { a0 } => Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(a0.clone(), true),
        ),
        ResultView::Num { a0 } => t(&a0.to_string()),
        ResultView::Offset { a0, a1 } if a1.to_u64() == Some(0) => result_format(a0, top),
        ResultView::Offset { a0, a1 } => {
            let f = Format::append(
                Format::append(result_format(a0, false), t(" + ")),
                t(&a1.to_string()),
            );
            paren_if_false(f, top)
        }
        ResultView::MaxNode { a0 } => paren_if_false(
            Format::group(
                Format::append(t("max"), lst(a0)),
                FlattenBehavior::AllOrNone,
            ),
            top,
        ),
        ResultView::ImaxNode { a0 } => paren_if_false(
            Format::group(
                Format::append(t("imax"), lst(a0)),
                FlattenBehavior::AllOrNone,
            ),
            top,
        ),
        _ => unreachable!("a level PP result"),
    }
}

/// Port entries of the level formatter.
pub mod format_entries {
    use super::*;

    /// `Lean.Level.PP.Result.format`.
    #[lean_obj::lean_export("Lean.Level.PP.Result.format", boxed)]
    pub fn result_format(r: PResult, top: bool) -> lean_types::init::data::format::basic::Format {
        super::result_format(&r, top)
    }
    /// `Lean.Level.format u mvars lIndex?`: `PP.toResult u |>.format true`.
    #[lean_obj::lean_export("Lean.Level.format", boxed)]
    pub fn level_format(
        u: Level,
        mvars: bool,
        l_index: Obj,
    ) -> lean_types::init::data::format::basic::Format {
        super::result_format(&super::to_result(&u, mvars, &l_index), true)
    }
}

/// The compiled lambdas of Level.lean's hand-written instances. Their instance objects are FR46
/// generated constants (paps of these lambdas), so the all-Rust link needs the lambdas
/// themselves (spec 016).
pub mod instance_lambdas {
    use super::*;
    use lean_types::init::data::format::basic::Format;

    /// `instToFormat._lam_0`, the `lIndex? := fun _ => none` of ToFormat Level, Quote Level and
    /// ToString Level (Level.lean:505).
    #[lean_obj::lean_export("Lean.Level.instToFormat._lam_0", boxed)]
    pub fn inst_to_format_lam_0(_u: &Obj) -> Obj {
        lean_types::Option::<Nat>::none().into_obj()
    }

    /// `instToFormat._lam_1 lIndex? u`: `Level.format u (mvars := true) lIndex?` (Level.lean:505).
    #[lean_obj::lean_export("Lean.Level.instToFormat._lam_1")]
    pub fn inst_to_format_lam_1(l_index: Obj, u: Obj) -> Obj {
        super::format_entries::level_format(Level::from_obj(u), true, l_index).into_obj()
    }

    /// `instToString._lam_1 lIndex? u`: `Format.pretty (format u)` at the default width, indent
    /// 0 and column 0 (Level.lean:508).
    #[lean_obj::lean_export("Lean.Level.instToString._lam_1")]
    pub fn inst_to_string_lam_1(l_index: Obj, u: Obj) -> Obj {
        slean_init::core_data::init::data::format::basic::pretty(
            super::format_entries::level_format(Level::from_obj(u), true, l_index),
            slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
            Nat::small(0),
            Nat::small(0),
        )
        .into_obj()
    }

    /// `instQuoteMkStr1._lam_1 lIndex? u`: `Level.quote u (prec := 0) (mvars := true) lIndex?`
    /// (Level.lean:514).
    #[lean_obj::lean_export("Lean.Level.instQuoteMkStr1._lam_1")]
    pub fn inst_quote_mk_str1_lam_1(l_index: Obj, u: Obj) -> Obj {
        super::entries::level_quote(Level::from_obj(u), &Nat::small(0), true, l_index).into_obj()
    }

    /// `instReprData._lam_0 v prec` (Level.lean:52): `Level.mkData <hash>`, with `(depth := d)`
    /// when the depth is not 0, then `(hasMVar := true)` and `(hasParam := true)` when set, in
    /// application parentheses at `prec`.
    #[lean_obj::lean_export("Lean.instReprData._lam_0", boxed)]
    pub fn inst_repr_data_lam_0(v: u64, prec: &Obj) -> Obj {
        use crate::data::vocab::level::{data_depth, data_has_mvar, data_has_param, data_hash};
        use lean_types::init::data::format::basic::FormatApi as _;
        let mut r = format!("Level.mkData {}", data_hash(v));
        let depth = data_depth(v);
        if depth != 0 {
            r.push_str(&format!(" (depth := {depth})"));
        }
        if data_has_mvar(v) {
            r.push_str(" (hasMVar := true)");
        }
        if data_has_param(v) {
            r.push_str(" (hasParam := true)");
        }
        slean_init::core_data::init::data::repr::repr_add_app_paren(
            Format::text(LString::new(&r)),
            Nat::cast_ref(prec),
        )
        .into_obj()
    }
}
