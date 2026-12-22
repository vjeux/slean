//! Compact, unambiguous renderings of `slean-term` names, levels and expressions, for the
//! olean tools and error messages (de Bruijn indices are shown as `#i`).

use slean_term::{BinderInfo, DataValue, ExprId, ExprView, LevelId, LevelView, NatValue, Terms};
use std::fmt::Write as _;

pub fn level_string<T: Terms + ?Sized>(t: &T, l: LevelId) -> String {
    let mut s = String::new();
    fmt_level(t, l, &mut s);
    s
}

fn fmt_level<T: Terms + ?Sized>(t: &T, l: LevelId, out: &mut String) {
    let mut k = 0;
    let mut cur = l;
    while let LevelView::Succ(x) = t.level_view(cur) {
        k += 1;
        cur = x;
    }
    match t.level_view(cur) {
        LevelView::Zero => {
            let _ = write!(out, "{k}");
            return;
        }
        LevelView::Param(n) => out.push_str(&t.name_to_string(n)),
        LevelView::MVar(n) => {
            let _ = write!(out, "?{}", t.name_to_string(n));
        }
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let kw = if matches!(t.level_view(cur), LevelView::Max(..)) {
                "max"
            } else {
                "imax"
            };
            let _ = write!(out, "({kw} ");
            fmt_level(t, a, out);
            out.push(' ');
            fmt_level(t, b, out);
            out.push(')');
        }
        LevelView::Succ(_) => unreachable!(),
    }
    if k > 0 {
        let _ = write!(out, "+{k}");
    }
}

/// `e` rendered with at most `budget` nodes (the rest elided as `…`).
pub fn expr_string<T: Terms + ?Sized>(t: &T, e: ExprId, budget: usize) -> String {
    let mut out = String::new();
    let mut left = budget;
    fmt_expr(t, e, &mut out, &mut left);
    out
}

fn fmt_expr<T: Terms + ?Sized>(t: &T, e: ExprId, out: &mut String, left: &mut usize) {
    if *left == 0 {
        out.push('…');
        return;
    }
    *left -= 1;
    match t.expr_view(e) {
        ExprView::BVar(i) => {
            let _ = write!(out, "#{i}");
        }
        ExprView::FVar(f) => {
            let _ = write!(out, "(fvar {})", f.0);
        }
        ExprView::MVar(n) => {
            let _ = write!(out, "?{}", t.name_to_string(n));
        }
        ExprView::Sort(l) => {
            let _ = write!(out, "Sort {}", level_string(t, l));
        }
        ExprView::Const(n, ls) => {
            out.push_str(&t.name_to_string(n));
            let ls = t.levels(ls);
            if !ls.is_empty() {
                out.push_str(".{");
                for (i, l) in ls.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    fmt_level(t, *l, out);
                }
                out.push('}');
            }
        }
        ExprView::App(f, a) => {
            out.push('(');
            fmt_expr(t, f, out, left);
            out.push(' ');
            fmt_expr(t, a, out, left);
            out.push(')');
        }
        ExprView::Lam(n, ty, b, bi) | ExprView::Pi(n, ty, b, bi) => {
            let kw = if matches!(t.expr_view(e), ExprView::Lam(..)) {
                "fun"
            } else {
                "∀"
            };
            let (l, r) = match bi {
                BinderInfo::Default => ("(", ")"),
                BinderInfo::Implicit => ("{", "}"),
                BinderInfo::StrictImplicit => ("⦃", "⦄"),
                BinderInfo::InstImplicit => ("[", "]"),
            };
            let _ = write!(out, "({kw} {l}{} : ", t.name_to_string(n));
            fmt_expr(t, ty, out, left);
            let _ = write!(out, "{r}, ");
            fmt_expr(t, b, out, left);
            out.push(')');
        }
        ExprView::Let(n, ty, v, b, nd) => {
            let _ = write!(
                out,
                "(let{} {} : ",
                if nd { "_nondep" } else { "" },
                t.name_to_string(n)
            );
            fmt_expr(t, ty, out, left);
            out.push_str(" := ");
            fmt_expr(t, v, out, left);
            out.push_str("; ");
            fmt_expr(t, b, out, left);
            out.push(')');
        }
        ExprView::NatSmall(v) => {
            let _ = write!(out, "{v}");
        }
        ExprView::NatBig(n) => {
            let _ = write!(out, "{}", t.nat(n));
        }
        ExprView::Str(s) => {
            let _ = write!(out, "{:?}", t.str(s));
        }
        ExprView::MData(m, x) => {
            out.push_str("(mdata [");
            for (i, (k, v)) in t.mdata(m).0.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{} := ", t.name_to_string(*k));
                match v {
                    DataValue::String(s) => {
                        let _ = write!(out, "{:?}", t.str(*s));
                    }
                    DataValue::Bool(b) => {
                        let _ = write!(out, "{b}");
                    }
                    DataValue::Name(n) => {
                        let _ = write!(out, "`{}", t.name_to_string(*n));
                    }
                    DataValue::Nat(n) => out.push_str(&nat_value_string(t, *n)),
                    DataValue::Int { neg, mag } => {
                        let _ = write!(
                            out,
                            "{}{}",
                            if *neg { "-" } else { "" },
                            nat_value_string(t, *mag)
                        );
                    }
                    DataValue::Syntax(_) => out.push_str("<syntax>"),
                    DataValue::Kept(_, n) => {
                        let _ = write!(out, "<object {n}>");
                    }
                }
            }
            out.push_str("] ");
            fmt_expr(t, x, out, left);
            out.push(')');
        }
        ExprView::Proj(n, i, x) => {
            out.push('(');
            fmt_expr(t, x, out, left);
            let _ = write!(out, ").{}.{i}", t.name_to_string(n));
        }
    }
}

fn nat_value_string<T: Terms + ?Sized>(t: &T, n: NatValue) -> String {
    match n {
        NatValue::Small(v) => v.to_string(),
        NatValue::Big(id) => t.nat(id).to_string(),
    }
}
