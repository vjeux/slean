//! Simple ground declarations (`compileToSimpleGroundExpr` in
//! `Lean/Compiler/LCNF/SimpleGroundExpr.lean`): the nullary declarations the C backend emits as
//! static data instead of computing them in the module's initializer. The compiler records them in
//! an environment extension that no file stores, so they are recomputed here from the IR. This is
//! that function's decision ported to slean-ir's IR: impure LCNF's `let`s are IR `vdecl`s, and the
//! `sset`/`uset` chains and persistent `inc`s are the same instructions. Only declarations of the
//! same module can be referenced: the extension belongs to one environment and is not imported.

use rustc_hash::FxHashMap;
use slean_ir::name::Name;
use slean_ir::types::{Arg, Decl, Expr, FnBody, Instr, IrType, LitVal, Nat, Terminal, VarId};

/// A simple ground declaration, as other ground expressions see it.
#[derive(Clone, Debug)]
enum Ground {
    Str,
    /// A name literal (`Name.str`, `Name.num` or `Name.mkStrN` of literals).
    Name,
    /// An array literal: each element's tagged value, if it is one (for byte arrays).
    Array(Vec<Option<u64>>),
    /// A reference to another ground declaration.
    Ref(Name),
    Other,
}

/// A value during the detection (`SimpleGroundValue`).
#[derive(Clone, Debug)]
enum Val {
    Tagged(u64),
    Ref(Name),
    U8(u64),
    U16(u64),
    U32,
    U64,
    USize,
    /// The elements so far (tagged values, if they are), the remaining capacity.
    ArrayBuilder(Vec<Option<u64>>, u64),
}

/// A `SimpleGroundArg`: a tagged value or a reference.
#[derive(Clone, Debug)]
enum GArg {
    Tagged(u64),
    Ref(Name),
}

struct Detect<'a> {
    ground: &'a FxHashMap<Name, Ground>,
    vals: FxHashMap<VarId, Val>,
}

fn small(n: &Nat) -> Option<u64> {
    match n {
        Nat::Small(v) => Some(*v),
        Nat::Big(_) => None,
    }
}

impl Detect<'_> {
    /// `getSimpleGroundExprWithResolvedRefs`.
    fn resolve(&self, n: &Name) -> Option<&Ground> {
        let mut cur = n.clone();
        loop {
            match self.ground.get(&cur)? {
                Ground::Ref(m) => cur = m.clone(),
                g => return Some(g),
            }
        }
    }

    fn arg(&self, a: &Arg) -> Option<GArg> {
        match a {
            Arg::Erased => Some(GArg::Tagged(0)),
            Arg::Var(x) => match self.vals.get(x)? {
                Val::Tagged(v) => Some(GArg::Tagged(*v)),
                Val::Ref(n) => Some(GArg::Ref(n.clone())),
                _ => None,
            },
        }
    }

    fn args(&self, args: &[Arg]) -> Option<Vec<GArg>> {
        args.iter().map(|a| self.arg(a)).collect()
    }

    /// `compileStrArg`: a reference to a string literal declaration.
    fn str_arg(&self, a: &Arg) -> Option<()> {
        let Arg::Var(x) = a else { return None };
        let Val::Ref(r) = self.vals.get(x)? else {
            return None;
        };
        matches!(self.resolve(r)?, Ground::Str).then_some(())
    }

    /// `interpNameLiteral`.
    fn name_literal(&self, a: &GArg) -> Option<()> {
        match a {
            GArg::Tagged(0) => Some(()),
            GArg::Ref(r) => matches!(self.resolve(r)?, Ground::Name).then_some(()),
            _ => None,
        }
    }

    /// `go`.
    fn go(&mut self, b: &FnBody, i: usize) -> Option<Ground> {
        let instrs = &b.instrs;
        match instrs.get(i)? {
            Instr::Vdecl(x, ty, e) => {
                let rest = &instrs[i + 1..];
                let returns_x = |rest: &[Instr]| {
                    matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && matches!(
                            rest,
                            [] | [Instr::Inc {
                                persistent: true,
                                ..
                            }]
                        )
                };
                if returns_x(rest) {
                    self.final_let(e)
                } else {
                    self.non_final_let(b, i + 1, *x, ty, e)
                }
            }
            Instr::Inc {
                persistent: true, ..
            } => self.go(b, i + 1),
            _ => None,
        }
    }

    fn record(&mut self, x: VarId, v: Val) {
        self.vals.insert(x, v);
    }

    /// `compileNonFinalLet`.
    fn non_final_let(
        &mut self,
        b: &FnBody,
        next: usize,
        x: VarId,
        ty: &IrType,
        e: &Expr,
    ) -> Option<Ground> {
        match e {
            Expr::Fap(c, ys) if ys.is_empty() => {
                self.ground.contains_key(c).then_some(())?;
                self.record(x, Val::Ref(c.clone()));
            }
            Expr::Lit(LitVal::Num(n), _) => {
                let v = small(n);
                match ty {
                    IrType::Tagged => {
                        let v = v.filter(|v| *v < 1 << 31)?;
                        self.record(x, Val::Tagged(v));
                    }
                    IrType::UInt8 => self.record(x, Val::U8(v?)),
                    IrType::UInt16 => self.record(x, Val::U16(v?)),
                    IrType::UInt32 => self.record(x, Val::U32),
                    IrType::UInt64 => self.record(x, Val::U64),
                    IrType::USize => self.record(x, Val::USize),
                    _ => return None,
                }
            }
            Expr::Ctor(info, args) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    self.record(x, Val::Tagged(info.cidx as u64));
                } else {
                    self.args(args)?;
                    return self.set_chain(b, next, x);
                }
            }
            Expr::Box(_, y) => match self.vals.get(y)? {
                Val::U8(v) | Val::U16(v) => {
                    let v = *v;
                    self.record(x, Val::Tagged(v));
                }
                _ => return None,
            },
            Expr::Fap(f, ys) => {
                let f = f.to_string();
                match (f.as_str(), ys.as_slice()) {
                    ("Array.mkEmpty" | "Array.emptyWithCapacity", [Arg::Erased, Arg::Var(n)]) => {
                        let Val::Tagged(size) = self.vals.get(n)? else {
                            return None;
                        };
                        let size = *size;
                        self.record(x, Val::ArrayBuilder(Vec::new(), size));
                    }
                    ("Array.push", [Arg::Erased, Arg::Var(a), y]) => {
                        let Val::ArrayBuilder(elems, cap) = self.vals.get(a)?.clone() else {
                            return None;
                        };
                        let elem = self.arg(y).filter(|_| matches!(y, Arg::Var(_)))?;
                        let mut elems = elems;
                        elems.push(match elem {
                            GArg::Tagged(v) => Some(v),
                            GArg::Ref(_) => None,
                        });
                        self.record(x, Val::ArrayBuilder(elems, cap.saturating_sub(1)));
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        self.go(b, next)
    }

    /// `compileSetChain`: the scalar fields of the constructor `x`, then `ret x`.
    fn set_chain(&self, b: &FnBody, from: usize, x: VarId) -> Option<Ground> {
        for i in &b.instrs[from..] {
            match i {
                Instr::SSet(x2, _, _, y, _) if *x2 == x => match self.vals.get(y)? {
                    Val::U8(_) | Val::U16(_) | Val::U32 | Val::U64 => {}
                    _ => return None,
                },
                Instr::USet(x2, _, y) if *x2 == x => {
                    matches!(self.vals.get(y)?, Val::USize).then_some(())?;
                }
                _ => return None,
            }
        }
        matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == x).then_some(Ground::Other)
    }

    /// `compileFinalLet`.
    fn final_let(&self, e: &Expr) -> Option<Ground> {
        match e {
            Expr::Lit(LitVal::Str(_), _) => Some(Ground::Str),
            Expr::Lit(LitVal::ByteArray(_), _) => Some(Ground::Other),
            Expr::Ctor(info, args) => {
                (info.usize == 0 && info.ssize == 0 && !args.is_empty()).then_some(())?;
                self.args(args)?;
                Some(Ground::Other)
            }
            Expr::Fap(c, ys) if ys.is_empty() => {
                self.ground.contains_key(c).then_some(())?;
                Some(Ground::Ref(c.clone()))
            }
            Expr::Fap(f, ys) => {
                let f = f.to_string();
                match (f.as_str(), ys.as_slice()) {
                    ("Lean.Name.num._override", [pre, i]) => {
                        self.name_literal(&self.arg(pre)?)?;
                        matches!(self.arg(i)?, GArg::Tagged(_)).then_some(Ground::Name)
                    }
                    ("Lean.Name.str._override", [pre, s]) => {
                        self.name_literal(&self.arg(pre)?)?;
                        self.str_arg(s)?;
                        Some(Ground::Name)
                    }
                    (
                        "Lean.Name.mkStr1" | "Lean.Name.mkStr2" | "Lean.Name.mkStr3"
                        | "Lean.Name.mkStr4" | "Lean.Name.mkStr5" | "Lean.Name.mkStr6"
                        | "Lean.Name.mkStr7" | "Lean.Name.mkStr8",
                        args,
                    ) => {
                        for a in args {
                            self.str_arg(a)?;
                        }
                        Some(Ground::Name)
                    }
                    ("Array.mkEmpty" | "Array.emptyWithCapacity", [Arg::Erased, Arg::Var(n)]) => {
                        matches!(self.vals.get(n)?, Val::Tagged(0))
                            .then_some(Ground::Array(Vec::new()))
                    }
                    ("ByteArray.mk", [Arg::Var(a)]) => match self.vals.get(a)? {
                        Val::ArrayBuilder(elems, 0) => {
                            elems.iter().all(Option::is_some).then_some(Ground::Other)
                        }
                        Val::Ref(r) => match self.resolve(r)? {
                            Ground::Array(elems) => {
                                elems.iter().all(Option::is_some).then_some(Ground::Other)
                            }
                            _ => None,
                        },
                        _ => None,
                    },
                    ("Array.push", [Arg::Erased, Arg::Var(a), y]) => {
                        let Val::ArrayBuilder(elems, cap) = self.vals.get(a)? else {
                            return None;
                        };
                        (*cap <= 1).then_some(())?;
                        let elem = self.arg(y).filter(|_| matches!(y, Arg::Var(_)))?;
                        let mut elems = elems.clone();
                        elems.push(match elem {
                            GArg::Tagged(v) => Some(v),
                            GArg::Ref(_) => None,
                        });
                        Some(Ground::Array(elems))
                    }
                    _ => None,
                }
            }
            Expr::Box(_, y) => match self.vals.get(y)? {
                Val::U64 | Val::USize => Some(Ground::Other),
                _ => None,
            },
            Expr::Pap(_, ys) => {
                self.args(ys)?;
                Some(Ground::Other)
            }
            _ => None,
        }
    }
}

/// The simple ground declarations among the nullary declarations of one module's IR `decls`.
pub fn simple_ground(decls: &[Decl]) -> rustc_hash::FxHashSet<Name> {
    let nullary: Vec<(&Name, &FnBody)> = decls
        .iter()
        .filter_map(|d| match d {
            Decl::Fdecl {
                name, params, body, ..
            } if params.is_empty() => Some((name, body)),
            _ => None,
        })
        .collect();
    let mut ground: FxHashMap<Name, Ground> = FxHashMap::default();
    // A declaration is ground when its body is, given the ground declarations it references: a
    // monotone condition, iterated to its fixpoint.
    loop {
        let mut added = Vec::new();
        for (name, body) in &nullary {
            if ground.contains_key(*name) {
                continue;
            }
            let mut d = Detect {
                ground: &ground,
                vals: FxHashMap::default(),
            };
            if let Some(g) = d.go(body, 0) {
                added.push(((*name).clone(), g));
            }
        }
        if added.is_empty() {
            break;
        }
        ground.extend(added);
    }
    ground.into_keys().collect()
}
