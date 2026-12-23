//! Decoding into `slean-term`, the shared interned term store.
//!
//! [`TermsSink`] adapts any [`TermsMut`] (a `slean_term::Builder` on a concurrent `Store`, or a
//! `Local` overlay) to the decoder's [`TermSink`] interface.

use crate::decode::{self, TermSink};
use slean_term::{
    BinderInfo, DataValue, ExprId, FVarId, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId,
    NatValue, Natural, Preresolved, SourceInfo, Substring, SyntaxId, SyntaxNode, TermsMut,
};

/// Decode into a `slean-term` store through `T`.
pub struct TermsSink<'a, T: TermsMut>(pub &'a mut T);

fn binder_info(bi: decode::BinderInfo) -> BinderInfo {
    match bi {
        decode::BinderInfo::Default => BinderInfo::Default,
        decode::BinderInfo::Implicit => BinderInfo::Implicit,
        decode::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
        decode::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
    }
}

impl<T: TermsMut> TermsSink<'_, T> {
    fn nat_value(&mut self, n: &Natural) -> NatValue {
        match n.to_u64() {
            Some(v) => NatValue::Small(v),
            None => NatValue::Big(self.0.intern_big_nat(n.clone())),
        }
    }

    fn substring(&mut self, s: &decode::Substring) -> Substring {
        Substring {
            str: self.0.intern_str(&s.str),
            start: s.start,
            stop: s.stop,
        }
    }

    fn source_info(&mut self, i: &decode::SourceInfo) -> SourceInfo {
        match i {
            decode::SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::Original {
                leading: self.substring(leading),
                pos: *pos,
                trailing: self.substring(trailing),
                end_pos: *end_pos,
            },
            decode::SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => SourceInfo::Synthetic {
                pos: *pos,
                end_pos: *end_pos,
                canonical: *canonical,
            },
            decode::SourceInfo::None => SourceInfo::None,
        }
    }

    fn syntax(&mut self, s: &decode::Syntax<NameId>) -> SyntaxId {
        let node = match s {
            decode::Syntax::Missing => SyntaxNode::Missing,
            decode::Syntax::Node { info, kind, args } => {
                let info = self.source_info(info);
                let args = args.iter().map(|a| self.syntax(a)).collect();
                SyntaxNode::Node {
                    info,
                    kind: *kind,
                    args,
                }
            }
            decode::Syntax::Atom { info, val } => SyntaxNode::Atom {
                info: self.source_info(info),
                val: self.0.intern_str(val),
            },
            decode::Syntax::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let info = self.source_info(info);
                let raw_val = self.substring(raw_val);
                let preresolved = preresolved
                    .iter()
                    .map(|p| match p {
                        decode::Preresolved::Namespace(n) => Preresolved::Namespace(*n),
                        decode::Preresolved::Decl(n, fields) => Preresolved::Decl(
                            *n,
                            fields.iter().map(|f| self.0.intern_str(f)).collect(),
                        ),
                    })
                    .collect();
                SyntaxNode::Ident {
                    info,
                    raw_val,
                    val: *val,
                    preresolved,
                }
            }
        };
        self.0.intern_syntax(node)
    }
}

impl<T: TermsMut> TermSink for TermsSink<'_, T> {
    type Name = NameId;
    type Level = LevelId;
    type Levels = LevelsId;
    type Expr = ExprId;
    type MData = MDataId;

    fn name_anon(&mut self) -> NameId {
        NameId::ANONYMOUS
    }
    fn name_str(&mut self, pre: NameId, s: &str) -> NameId {
        self.0.mk_name_str(pre, s)
    }
    fn name_num(&mut self, pre: NameId, n: &Natural) -> NameId {
        self.0.mk_name_num_of_limbs(pre, n.limbs())
    }
    fn level_zero(&mut self) -> LevelId {
        self.0.intern_level(LevelView::Zero)
    }
    fn level_succ(&mut self, l: LevelId) -> LevelId {
        self.0.mk_succ(l)
    }
    fn level_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.0.mk_max(a, b)
    }
    fn level_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.0.mk_imax(a, b)
    }
    fn level_param(&mut self, n: NameId) -> LevelId {
        self.0.mk_param(n)
    }
    fn level_mvar(&mut self, n: NameId) -> LevelId {
        self.0.mk_level_mvar(n)
    }
    fn levels(&mut self, ls: &[LevelId]) -> LevelsId {
        self.0.intern_levels(ls)
    }
    fn expr_bvar(&mut self, idx: u32) -> ExprId {
        self.0.mk_bvar(idx)
    }
    fn expr_fvar(&mut self, id: NameId) -> ExprId {
        self.0.mk_fvar(FVarId(id.0))
    }
    fn expr_mvar(&mut self, id: NameId) -> ExprId {
        self.0.mk_mvar(id)
    }
    fn expr_sort(&mut self, l: LevelId) -> ExprId {
        self.0.mk_sort(l)
    }
    fn expr_const(&mut self, n: NameId, ls: LevelsId) -> ExprId {
        self.0.mk_const(n, ls)
    }
    fn expr_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.0.mk_app(f, a)
    }
    fn expr_lam(&mut self, n: NameId, bi: decode::BinderInfo, ty: ExprId, b: ExprId) -> ExprId {
        self.0.mk_lam(n, ty, b, binder_info(bi))
    }
    fn expr_forall(&mut self, n: NameId, bi: decode::BinderInfo, ty: ExprId, b: ExprId) -> ExprId {
        self.0.mk_pi(n, ty, b, binder_info(bi))
    }
    fn expr_let(&mut self, n: NameId, ty: ExprId, v: ExprId, b: ExprId, nd: bool) -> ExprId {
        self.0.mk_let(n, ty, v, b, nd)
    }
    fn expr_lit_nat(&mut self, n: &Natural) -> ExprId {
        self.0.mk_nat_lit(n)
    }
    fn expr_lit_str(&mut self, s: &str) -> ExprId {
        self.0.mk_str_lit(s)
    }
    fn expr_mdata(&mut self, m: MDataId, e: ExprId) -> ExprId {
        self.0.mk_mdata(m, e)
    }
    fn expr_proj(&mut self, s: NameId, idx: u32, e: ExprId) -> ExprId {
        self.0.mk_proj(s, idx, e)
    }
    fn mdata(&mut self, kvs: Vec<(NameId, decode::DataValue<NameId>)>) -> MDataId {
        let mut out = Vec::with_capacity(kvs.len());
        for (k, v) in kvs {
            let v = match v {
                decode::DataValue::Str(s) => DataValue::String(self.0.intern_str(&s)),
                decode::DataValue::Bool(b) => DataValue::Bool(b),
                decode::DataValue::Name(n) => DataValue::Name(n),
                decode::DataValue::Nat(n) => DataValue::Nat(self.nat_value(&n)),
                decode::DataValue::Int(i) => DataValue::Int {
                    neg: i.is_below_zero(),
                    mag: self.nat_value(i.magnitude()),
                },
                decode::DataValue::Syntax(s) => DataValue::Syntax(self.syntax(&s)),
            };
            out.push((k, v));
        }
        self.0.intern_mdata(KVMap(out))
    }
}
