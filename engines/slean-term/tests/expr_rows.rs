//! spec 003 FR14, spec 017 FR55: a store whose expressions are built from a pack's rows
//! (`Store::freeze_over_expr_rows`, a pack's EXPR section) checks every row's kind and every id
//! it holds before it is handed out: a corrupt or crafted row is refused, never read.

use slean_term::*;
use std::sync::Arc;

/// The names, levels and level list every store here holds, interned in the same order (so with
/// the same ids), and, with `exprs`, expressions over them.
fn intern(b: &mut Builder<'_>, exprs: bool) {
    let nat = b.mk_name_from_dotted("Nat");
    let x = b.mk_name_from_dotted("x");
    let u = b.mk_name_from_dotted("u");
    let lu = b.mk_param(u);
    let l1 = b.mk_succ(lu);
    let ls = b.intern_levels(&[l1, lu]);
    if exprs {
        let c = b.mk_const(nat, ls);
        let v = b.mk_bvar(0);
        let app = b.mk_app(c, v);
        let lam = b.mk_lam(x, c, app, BinderInfo::Implicit);
        b.mk_app(lam, c);
    }
}

/// The expression rows of a store holding the expressions (spec 017 DEC-11's section with `v3`,
/// else the 24-byte rows of packs written before it), their count and their views (none for an
/// unused id).
fn rows(v3: bool) -> (Vec<u8>, u32, Vec<Option<ExprView>>) {
    let store = Store::new();
    intern(&mut store.builder(), true);
    let f = store.freeze();
    let n = f.counts().exprs;
    let rows = if v3 {
        slean_term::rows::expr_section(&f, n)
    } else {
        rows_v2::expr_rows(&f, n).concat()
    };
    let views = (0..n)
        .map(|i| (!f.expr(ExprId(i)).is_hole()).then(|| f.expr_view(ExprId(i))))
        .collect();
    (rows, n, views)
}

/// The length of one row.
fn row_len(v3: bool) -> usize {
    if v3 { 16 } else { 24 }
}

/// `rows` in 8-byte-aligned bytes (as a mapped pack's section is), and where they are.
fn aligned(rows: &[u8]) -> (Backing, std::ops::Range<usize>) {
    let mut v = vec![0u8; rows.len() + 8];
    let at = (8 - v.as_ptr() as usize % 8) % 8;
    v[at..at + rows.len()].copy_from_slice(rows);
    (Arc::new(v), at..at + rows.len())
}

/// The store without expressions frozen over `rows`.
fn freeze_over(rows: &[u8], n: u32) -> Result<Frozen, String> {
    let store = Store::new();
    intern(&mut store.builder(), false);
    let (backing, range) = aligned(rows);
    store.freeze_over_expr_rows(backing, range, n, 2)
}

/// The offset of the first row of kind `kind`.
fn first_row(rows: &[u8], n: u32, v3: bool, kind: ExprKind) -> usize {
    (0..n as usize * row_len(v3))
        .step_by(row_len(v3))
        .find(|&o| rows[o] == kind as u8)
        .expect("a row of that kind")
}

/// spec 003 FR14: well-formed rows give back the store's expressions, row for row, in either
/// layout.
#[test]
fn expression_rows_give_back_the_stores_expressions() {
    for v3 in [true, false] {
        let (rows, n, views) = rows(v3);
        let f = freeze_over(&rows, n).expect("well-formed rows");
        assert_eq!(f.counts().exprs, n);
        for i in 0..n {
            let got = (!f.expr(ExprId(i)).is_hole()).then(|| f.expr_view(ExprId(i)));
            assert_eq!(got, views[i as usize], "expression {i}");
        }
    }
}

/// spec 003 FR14: an expression row whose kind byte is outside its enum is refused before any
/// row is read as a node.
#[test]
fn an_expression_row_of_no_kind_is_refused() {
    for v3 in [true, false] {
        let (mut rows, n, _) = rows(v3);
        let o = first_row(&rows, n, v3, ExprKind::App);
        rows[o] = 200;
        let err = freeze_over(&rows, n).err().expect("refused");
        assert!(err.contains("a row no expression has"), "{err}");
    }
}

/// spec 003 FR14: an expression row whose child is past the rows is refused, and so is one
/// whose name is past the store's names.
#[test]
fn an_expression_row_naming_a_missing_object_is_refused() {
    for v3 in [true, false] {
        let (good, n, _) = rows(v3);
        let mut rows = good.clone();
        let o = first_row(&rows, n, v3, ExprKind::App);
        rows[o + 4..o + 8].copy_from_slice(&(n + 5).to_le_bytes());
        let err = freeze_over(&rows, n).err().expect("refused");
        assert!(err.contains("refers to a missing object"), "{err}");
        let mut rows = good;
        let o = first_row(&rows, n, v3, ExprKind::Const);
        rows[o + 4..o + 8].copy_from_slice(&1000u32.to_le_bytes());
        let err = freeze_over(&rows, n).err().expect("refused");
        assert!(err.contains("refers to a missing object"), "{err}");
    }
}

/// spec 003 FR14: rows not as many as the expressions they claim are refused, and so is a cold
/// table whose count is not its entries' (spec 017 DEC-11).
#[test]
fn expression_rows_of_the_wrong_size_are_refused() {
    for v3 in [true, false] {
        let (rows, n, _) = rows(v3);
        assert!(freeze_over(&rows[..rows.len() - row_len(v3)], n).is_err());
    }
    let (mut rows, n, _) = rows(true);
    rows[16 * n as usize] += 1;
    let err = freeze_over(&rows, n).err().expect("refused");
    assert!(err.contains("cold table"), "{err}");
}
