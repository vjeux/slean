//! The kernel-only `slean check`: the export reader and the kernel, without Lean's frontend
//! (see the `slean-kcheck` binary), and `slean check --olean`, which re-verifies the
//! declarations of .olean files with the same kernel ([`olean_check`]; `slean` runs it too).

#![forbid(unsafe_code)]

pub mod olean_check;

/// A digest of every expression node of a store (fields and cached data, in id order), to
/// compare stores built differently (`--digest`, spec 014 FR5). Names, levels and literals
/// enter through the nodes' content hashes, not their ids (which a parallel read assigns in
/// any order).
pub fn store_digest(store: &slean_term::Frozen) -> u64 {
    use slean_term::ExprView;
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut mix = |x: u64| {
        h = (h ^ x).wrapping_mul(0x0000_0100_0000_01b3).rotate_left(17);
    };
    store.for_each_expr(|id, n| {
        let (bits, kids) = match n.view() {
            ExprView::App(f, a) => (0, [f.0, a.0, u32::MAX]),
            ExprView::Lam(_, t, b, bi) | ExprView::Pi(_, t, b, bi) => {
                (bi as u64, [t.0, b.0, u32::MAX])
            }
            ExprView::Let(_, t, v, b, nd) => (u64::from(nd), [t.0, v.0, b.0]),
            ExprView::Proj(_, i, x) => (u64::from(i), [x.0, u32::MAX, u32::MAX]),
            ExprView::MData(_, x) => (0, [x.0, u32::MAX, u32::MAX]),
            ExprView::BVar(i) => (u64::from(i), [u32::MAX; 3]),
            _ => (0, [u32::MAX; 3]),
        };
        mix(u64::from(id.0));
        mix(n.kind() as u64 | (bits << 8) | (u64::from(n.flags()) << 40));
        mix(u64::from(n.loose_bvar_range()));
        mix(u64::from(kids[0]) | (u64::from(kids[1]) << 32));
        mix(u64::from(kids[2]));
        mix(n.hash());
        mix(u64::from(n.support_mask().unwrap_or(u32::MAX)));
    });
    h
}
