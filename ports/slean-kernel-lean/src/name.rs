//! Names as the C++ kernel prints them in its messages (`util/name.cpp` of Lean v4.36.0).

use lean_types::init::prelude::{Name, NameView};

/// The C++ `operator<<` rendering of a name (`display_name`).
pub(crate) fn name_to_string(n: &Name) -> String {
    if matches!(n.view(), NameView::Anonymous) {
        return "[anonymous]".into();
    }
    let mut out = String::new();
    display_name_core(&mut out, n);
    out
}

fn display_name_core(out: &mut String, n: &Name) {
    let (pre, last) = match n.view() {
        NameView::Str { pre, str } => (pre, Ok(str.as_str())),
        NameView::Num { pre, i } => (pre, Err(i)),
        _ => return,
    };
    if !matches!(pre.view(), NameView::Anonymous) {
        display_name_core(out, pre);
        out.push('.');
    }
    match last {
        Ok("") => out.push_str("«»"),
        Ok(s) => out.push_str(s),
        Err(i) => out.push_str(&i.to_string()),
    }
}
