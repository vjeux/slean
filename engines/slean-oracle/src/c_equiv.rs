//! spec 001 DEC-9: a module's C compared with the reference's where the two modules' IR is the same up to the numbers of free variables
//! ([`crate::ir_equiv`]). Those decide a variable's number in the C, the order in which a function declares its variables, gives a join
//! point its parameters and counts references. So only a function whose IR isn't the reference's word for word may differ, and only in that.

use slean_ir::load::ModuleIr;
use std::collections::{HashMap, HashSet};

/// The C's top-level items (a function, a constant, a declaration), each from the line that begins it, with its symbol. The first is
/// what stands before them all.
fn items(c: &str) -> Vec<(&str, &str)> {
    let begins = |l: &str| l.starts_with("LEAN_EXPORT ") || l.starts_with("static ");
    let (mut out, mut from, mut at, mut symbol) = (Vec::new(), 0, 0, "");
    for l in c.split_inclusive('\n') {
        if begins(l) {
            out.push((symbol, &c[from..at]));
            let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
            let end = l.find(['(', '=', ';', '[']).unwrap_or(l.len());
            let head = l[..end].trim_end();
            let first = head.bytes().rposition(|b| !is_word(b)).map_or(0, |i| i + 1);
            (from, symbol) = (at, &head[first..]);
        }
        at += l.len();
    }
    out.push((symbol, &c[from..]));
    out
}

/// `line` with each variable (`v_x_12_`) under one name.
fn without_variables(line: &str) -> String {
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(c) = rest.chars().next() {
        let len = if is_word(c) {
            rest.find(|c| !is_word(c)).unwrap_or(rest.len())
        } else {
            c.len_utf8()
        };
        let (word, after) = rest.split_at(len);
        let number = word.strip_suffix('_').and_then(|w| w.rsplit_once('_'));
        let is_variable = word.starts_with("v_")
            && number.is_some_and(|(_, n)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        out.push_str(if is_variable { "v" } else { word });
        rest = after;
    }
    out
}

/// How often each line of `item` is there, its variables under one name. A line that declares variables counts as one for each.
fn lines(item: &str) -> HashMap<String, usize> {
    let mut all = HashMap::new();
    for l in item.lines() {
        let l = without_variables(l);
        let parts: Vec<&str> = l.split_terminator("; ").collect();
        let declares = l.ends_with("; ") && parts.iter().all(|p| p.ends_with(" v"));
        for part in if declares { parts } else { vec![l.as_str()] } {
            *all.entry(part.to_owned()).or_default() += 1;
        }
    }
    all
}

/// `Ok` if `slean`'s C, made of the IR `y`, is `reference`'s, made of `x`, but for what the numbers of free variables decide. The two IRs
/// are the same up to those ([`crate::ir_equiv::equivalent`]). Else the first item that differs otherwise.
///
/// In a function whose IR has other numbers this doesn't see one variable in another's place, nor lines in another order: what those say, the
/// comparison of the IR sees, and how slean writes C goes by the IR.
pub fn equivalent(reference: &str, slean: &str, x: &ModuleIr, y: &ModuleIr) -> Result<(), String> {
    let (xs, ys) = (items(reference), items(slean));
    if xs.len() != ys.len() || xs.iter().zip(&ys).any(|(x, y)| x.0 != y.0) {
        return Err("it has other functions or constants, or in another order".into());
    }
    let prefix = slean_base::symbol::package_prefix(x.package.as_deref());
    let both = || x.decls.iter().zip(&y.decls);
    let of = |renumbered: bool| {
        both()
            .filter(move |(a, b)| (a != b) == renumbered)
            .map(|(a, _)| a.name().mangle(&prefix))
    };
    let (renumbered, others): (HashSet<String>, HashSet<String>) =
        (of(true).collect(), of(false).collect());
    for ((symbol, x), (_, y)) in xs.iter().zip(&ys) {
        if x == y {
            continue;
        }
        // (a constant's code is a function of its own. The symbol of an exported function is no declaration's: the IR doesn't have it)
        let of = symbol.strip_prefix("_init_").unwrap_or(symbol);
        if renumbered.is_empty() || (others.contains(of) && !renumbered.contains(of)) {
            return Err(format!(
                "{symbol} is another, though its IR is the reference's"
            ));
        }
        // (data has no variables: what looks like one is a text's)
        if x.starts_with("static const ") || lines(x) != lines(y) {
            return Err(format!(
                "{symbol} differs in more than its variables and the order of its lines"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const C: &str = "\
// Lean compiler output
#include <lean/lean.h>
static const lean_string_object l_A_f___closed__0_value = {\"v_x_1_\"};
LEAN_EXPORT lean_object* l_A_f(lean_object* v_a_1_, uint8_t v_b_2_){
_start:
{
lean_object* v___y_4_; lean_object* v_c_5_; uint8_t v_d_6_; 
v___y_4_ = v_a_1_;
v_c_5_ = l_A_g(v___y_4_, v_b_2_);
lean_inc_ref(v_a_1_);
lean_dec(v_c_5_);
return v_c_5_;
}
}
LEAN_EXPORT lean_object* l_A_g(lean_object* v_x_7_){
_start:
{
return v_x_7_;
}
}
";

    /// A module whose function `A.f` has the variable `x`, and `A.g`.
    fn ir(x: slean_ir::types::VarId) -> ModuleIr {
        use slean_ir::name::Name;
        use slean_ir::types::{Arg, Decl, DeclInfo, FnBody, IrType, Param, Terminal};
        let f = |name: &str, x| Decl::Fdecl {
            name: Name::from_dotted(name),
            params: vec![Param {
                x,
                borrow: false,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(x)),
            },
            info: DeclInfo::default(),
        };
        ModuleIr {
            decls: vec![f("A.f", x), f("A.g", 1)],
            ..ModuleIr::default()
        }
    }

    /// spec 001 DEC-9, spec 023 FR69: the C of a function whose IR has other numbers may have other variables, declared in another order,
    /// and its lines in another order. Nothing else may differ, nor another function, nor the function if its IR is the same.
    #[test]
    fn c_differs_only_where_its_ir_does_and_only_by_its_variables() {
        let of = |change: &dyn Fn(&str) -> String, x| {
            let changed = change(C);
            assert_ne!(changed, C);
            equivalent(C, &changed, &ir(1), &ir(x))
        };
        let swap = |a: &'static str, b: &'static str| {
            move |c: &str| c.replace(a, "?").replace(b, a).replace('?', b)
        };
        assert_eq!(equivalent(C, C, &ir(1), &ir(1)), Ok(()));
        // what the numbers decide
        for change in [
            swap("v_a_1_", "v_c_5_"),
            swap("lean_inc_ref(v_a_1_);\n", "lean_dec(v_c_5_);\n"),
            swap("lean_object* v_c_5_; ", "uint8_t v_d_6_; "),
        ] {
            assert_eq!(of(&change, 2), Ok(()));
            assert!(of(&change, 1).unwrap_err().contains("its IR is"));
        }
        // and what they don't
        let to = |a: &'static str, b: &'static str| move |c: &str| c.replacen(a, b, 1);
        for change in [
            to("lean_dec(v_c_5_);\n", ""),
            to("lean_inc_ref", "lean_inc"),
            to("uint8_t v_d_6_; ", ""),
            to("uint8_t v_d_6_; ", "lean_object* v_d_6_; "),
            to("return v_c_5_;", "return lean_box(0);"),
            to("l_A_g(v___y_4_, v_b_2_)", "l_A_h(v___y_4_, v_b_2_)"),
            to("\"v_x_1_\"", "\"v_x_2_\""),
            to("lean/lean.h", "lean.h"),
        ] {
            assert!(of(&change, 2).unwrap_err().contains("in more than"));
        }
        assert!(
            of(&to("return v_x_7_", "return v_x_8_"), 2)
                .unwrap_err()
                .contains("its IR is")
        );
        for change in [
            to("l_A_g(lean_object", "l_A_h(lean_object"),
            to("static const", "const"),
        ] {
            assert!(of(&change, 2).unwrap_err().contains("other functions"));
        }
    }
}
