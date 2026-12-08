//! Port of `Lean.Compiler.LCNF.Basic` (`src/Lean/Compiler/LCNF/Basic.lean`): code size measures.

use lean_obj::Nat;
use lean_types::lean::compiler::lcnf::basic::{Alt, AltView, Code, CodeView, LitValue, Purity};
use lean_types::prelude::*;

/// `Lean.Compiler.LCNF.instInhabitedLitValue.default`: `deriving Inhabited` takes the first
/// constructor with default arguments, `.nat 0`.
pub fn inst_inhabited_lit_value_default() -> LitValue {
    LitValue::nat(Nat::from_u64(0))
}

/// `Alt.getCode`.
fn alt_code(alt: &Alt) -> &Code {
    match alt.view() {
        AltView::Alt { code, .. } | AltView::CtorAlt { code, .. } | AltView::Default { code } => {
            code
        }
    }
}

/// `Code.size.go`: `n` plus the size of `c`. Lean's `go k (n + 1)` is a tail call, so the
/// continuation spine is a loop here; only declaration values and alternatives recurse.
fn size_go(mut c: &Code, mut n: u64) -> u64 {
    loop {
        match c.view() {
            CodeView::Let { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Del { k, .. } => {
                n += 1;
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                n = size_go(decl.value(), n);
                c = k;
            }
            CodeView::Cases { cases } => {
                return cases
                    .alts()
                    .iter()
                    .fold(n + 1, |n, alt| size_go(alt_code(alt), n + 1));
            }
            CodeView::Jmp { .. } => return n + 1,
            // `return` and `unreach` weigh zero.
            CodeView::Return { .. } | CodeView::Unreach { .. } => return n,
        }
    }
}

/// `Lean.Compiler.LCNF.Code.size`.
pub fn code_size(_pu: Purity, c: &Code) -> Nat {
    Nat::from_u64(size_go(c, 0))
}

/// `Code.sizeLe.go`: counts `c`'s instructions into `count`, failing as soon as the count exceeds
/// `limit` (`inc` in Lean, which throws at the first increment past `n`).
fn size_le_go(mut c: &Code, count: &mut u64, limit: u64) -> Result<(), ()> {
    let inc = |count: &mut u64| {
        *count += 1;
        if *count <= limit { Ok(()) } else { Err(()) }
    };
    loop {
        match c.view() {
            CodeView::Let { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Del { k, .. } => {
                inc(count)?;
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                inc(count)?;
                size_le_go(decl.value(), count, limit)?;
                c = k;
            }
            CodeView::Cases { cases } => {
                inc(count)?;
                for alt in cases.alts().iter() {
                    size_le_go(alt_code(alt), count, limit)?;
                }
                return Ok(());
            }
            CodeView::Jmp { .. } => return inc(count),
            CodeView::Return { .. } | CodeView::Unreach { .. } => return Ok(()),
        }
    }
}

/// `Lean.Compiler.LCNF.Code.sizeLe`: whether `c.size ≤ n`.
pub fn size_le(_pu: Purity, c: &Code, n: &Nat) -> bool {
    // A big `n` exceeds any count.
    let limit = n.to_u64().unwrap_or(u64::MAX);
    let mut count = 0;
    size_le_go(c, &mut count, limit).is_ok()
}
