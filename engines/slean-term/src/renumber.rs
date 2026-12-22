//! A store's rows under new ids. spec 014 FR26 moves a store's expressions to new ids (its other
//! rows keep theirs); spec 017 DEC-13's package merge interns its module packs on threads, so a
//! row's id in its store depends on which thread got to it first, and the pack it writes numbers
//! each table's rows in the order one thread interning the packs in order would have (each row
//! where it first occurs), so the same packs always give the same bytes.

use crate::node::{Cold, ExprKind, ExprNode, LevelKind, LevelNode, NAME_NUM, NAME_STR, NameNode};

/// New ids for a store's rows, by kind: each kind keeps its ids unless its method says otherwise.
pub trait Renumber {
    /// Expression `x`'s new id.
    fn expr(&self, x: u32) -> u32 {
        x
    }
    /// Name `x`'s new id.
    fn name(&self, x: u32) -> u32 {
        x
    }
    /// String `x`'s new id.
    fn str(&self, x: u32) -> u32 {
        x
    }
    /// Level `x`'s new id.
    fn level(&self, x: u32) -> u32 {
        x
    }
    /// Level list `x`'s new id.
    fn list(&self, x: u32) -> u32 {
        x
    }
    /// Big natural number `x`'s new id.
    fn nat(&self, x: u32) -> u32 {
        x
    }
    /// Metadata map `x`'s new id.
    fn mdata(&self, x: u32) -> u32 {
        x
    }
}

/// spec 014 FR26: a function of expression ids renumbers the expressions alone.
impl<F: Fn(u32) -> u32> Renumber for F {
    #[inline(always)]
    fn expr(&self, x: u32) -> u32 {
        self(x)
    }
}

/// The new id of each row of a store, by kind: row `i` of a kind becomes row `kind[i]`.
pub struct Renumbering<'a> {
    /// The strings' new ids.
    pub strs: &'a [u32],
    /// The names'.
    pub names: &'a [u32],
    /// The levels'.
    pub levels: &'a [u32],
    /// The level lists'.
    pub lists: &'a [u32],
    /// The big natural numbers'.
    pub nats: &'a [u32],
    /// The metadata maps'.
    pub mdatas: &'a [u32],
    /// The expressions'.
    pub exprs: &'a [u32],
}

impl Renumber for Renumbering<'_> {
    fn expr(&self, x: u32) -> u32 {
        self.exprs[x as usize]
    }
    fn name(&self, x: u32) -> u32 {
        self.names[x as usize]
    }
    fn str(&self, x: u32) -> u32 {
        self.strs[x as usize]
    }
    fn level(&self, x: u32) -> u32 {
        self.levels[x as usize]
    }
    fn list(&self, x: u32) -> u32 {
        self.lists[x as usize]
    }
    fn nat(&self, x: u32) -> u32 {
        self.nats[x as usize]
    }
    fn mdata(&self, x: u32) -> u32 {
        self.mdatas[x as usize]
    }
}

impl NameNode {
    /// This node with its prefix and string renumbered by `r` (its hash is the name's own).
    pub fn renumbered(&self, r: &impl Renumber) -> NameNode {
        match self.kind {
            NAME_STR => NameNode {
                prefix: r.name(self.prefix),
                payload: u64::from(r.str(self.payload as u32)),
                ..*self
            },
            NAME_NUM => NameNode {
                prefix: r.name(self.prefix),
                ..*self
            },
            _ => *self,
        }
    }
}

impl LevelNode {
    /// This node with the levels and names it holds renumbered by `r`.
    pub fn renumbered(&self, r: &impl Renumber) -> LevelNode {
        match self.kind {
            LevelKind::Succ => LevelNode {
                a: r.level(self.a),
                ..*self
            },
            LevelKind::Max | LevelKind::IMax => LevelNode {
                a: r.level(self.a),
                b: r.level(self.b),
                ..*self
            },
            LevelKind::Param | LevelKind::MVar => LevelNode {
                a: r.name(self.a),
                ..*self
            },
            LevelKind::Zero | LevelKind::Hole => *self,
        }
    }
}

impl ExprNode {
    /// The node with the ids it holds in its fields renumbered by `r` (a binder's name, a
    /// `let`'s body and a projection's structure are cold fields: [`Cold::renumbered`]). Its
    /// cached data depends on no id.
    #[inline(always)]
    pub fn renumbered(&self, r: &impl Renumber) -> ExprNode {
        let (a, b) = match self.kind {
            ExprKind::FVar | ExprKind::MVar => (r.name(self.a), self.b),
            ExprKind::Sort => (r.level(self.a), self.b),
            ExprKind::Const => (r.name(self.a), r.list(self.b)),
            ExprKind::App | ExprKind::Lam | ExprKind::Pi | ExprKind::Let => {
                (r.expr(self.a), r.expr(self.b))
            }
            ExprKind::NatLit if self.extra() => (r.nat(self.a), self.b),
            ExprKind::StrLit => (r.str(self.a), self.b),
            ExprKind::MData => (r.mdata(self.a), r.expr(self.b)),
            ExprKind::Proj => (self.a, r.expr(self.b)),
            ExprKind::BVar | ExprKind::NatLit | ExprKind::Hole => (self.a, self.b),
        };
        ExprNode { a, b, ..*self }
    }
}

impl Cold {
    /// The cold fields of a node of kind `kind` with the ids they hold renumbered by `r`: a
    /// binder's name (its info stays), a `let`'s name and body, a projection's structure.
    #[inline(always)]
    pub fn renumbered(self, kind: ExprKind, r: &impl Renumber) -> Cold {
        match kind {
            ExprKind::Lam | ExprKind::Pi | ExprKind::Proj => Cold {
                x: r.name(self.x),
                y: self.y,
            },
            ExprKind::Let => Cold {
                x: r.name(self.x),
                y: r.expr(self.y),
            },
            _ => self,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::*;
    use crate::{BinderInfo, ExprView, LevelView, NameView, Store, Terms, TermsMut};

    /// spec 017 DEC-13: a renumbered node holds each id's new one (its view), and keeps its hash.
    #[test]
    fn a_renumbered_node_holds_the_new_ids() {
        let store = Store::new();
        let mut b = store.builder();
        let s = b.intern_str("x");
        let n = b.intern_name(NameView::Str(NameId(0), s));
        let u = b.intern_level(LevelView::Param(n));
        let su = b.intern_level(LevelView::Succ(u));
        let ls = b.intern_levels(&[su]);
        let c = b.intern_expr(ExprView::Const(n, ls));
        let v = b.intern_expr(ExprView::BVar(0));
        let app = b.intern_expr(ExprView::App(c, v));
        let lam = b.intern_expr(ExprView::Lam(n, c, app, BinderInfo::Implicit));
        let flip = |len: u32| (0..len).rev().collect::<Vec<u32>>();
        let (strs, names, levels, lists) = (flip(4), flip(4), flip(4), flip(4));
        let (nats, mdatas, exprs) = (flip(1), flip(1), flip(8));
        let r = Renumbering {
            strs: &strs,
            names: &names,
            levels: &levels,
            lists: &lists,
            nats: &nats,
            mdatas: &mdatas,
            exprs: &exprs,
        };
        let name = b.name(n).renumbered(&r);
        assert_eq!(
            name.view(),
            NameView::Str(NameId(names[0]), StrId(strs[s.0 as usize]))
        );
        assert_eq!(name.hash(), b.name(n).hash());
        let (nn, cc) = (names[n.0 as usize], exprs[c.0 as usize]);
        assert_eq!(
            b.level(su).renumbered(&r).view(),
            LevelView::Succ(LevelId(levels[u.0 as usize]))
        );
        assert_eq!(
            b.level(u).renumbered(&r).view(),
            LevelView::Param(NameId(nn))
        );
        let cold = b.cold(lam).renumbered(ExprKind::Lam, &r);
        assert_eq!(
            b.expr(lam).renumbered(&r).view(cold),
            ExprView::Lam(
                NameId(nn),
                ExprId(cc),
                ExprId(exprs[app.0 as usize]),
                BinderInfo::Implicit
            )
        );
        assert_eq!(
            b.expr(c).renumbered(&r).view(Cold::default()),
            ExprView::Const(NameId(nn), LevelsId(lists[ls.0 as usize]))
        );
        assert_eq!(b.expr(v).renumbered(&r), *b.expr(v));
        // A function of expression ids renumbers the expressions alone (spec 014 FR26).
        let shift = |x: u32| x + 10;
        assert_eq!(
            b.expr(lam)
                .renumbered(&shift)
                .view(b.cold(lam).renumbered(ExprKind::Lam, &shift)),
            ExprView::Lam(
                n,
                ExprId(c.0 + 10),
                ExprId(app.0 + 10),
                BinderInfo::Implicit
            )
        );
    }
}
