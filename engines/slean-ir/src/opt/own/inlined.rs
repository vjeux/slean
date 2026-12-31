//! spec 048 FR10: whether a function with the code of others in the place of some calls does what it did:
//! `proofs/ir-ownership/Own/Inline.lean` in Rust. What the proof says of a program some of whose functions are changed as it
//! accepts (`Own.inline_ok`): whatever a call does, it did before, with the same result and the same objects, and it ends where
//! that ended.
//!
//! Both codes are read side by side, once, with what stands in the new one for each variable of the old one. How the pass renamed
//! them isn't asked: a mistake there is what this is to find. Where a call was replaced shows in the code itself. What was found on
//! the way is the certificate that Lean's version checks ([`Found`]), which reads the codes in another way: it goes by the numbers of
//! the join points, and this by their places.
//!
//! This one asks more, never less: that each number is bound once, and all of what Lean's version doesn't read, which goes by the
//! kinds of values alone ([`Inlined::unread`]: types, names of constructors, what a count takes for granted).

use super::*;
use std::sync::Arc;

/// What stands in the new code for a variable of the old one: a variable, or `◾`; and whether it holds a number for certain
/// (`Own.Tie`).
type Tie = (Arg, bool);

/// A call that the callee's code took the place of (`Own.Place`).
#[derive(Clone, Debug)]
struct Place {
    x: VarId,
    callee: Name,
    /// The join point that has the rest of the caller; none where the call was the last thing it did.
    rest: Option<JoinPointId>,
    /// What stood for the caller's variables there.
    ties: Vec<(VarId, Tie)>,
    /// What the callee returns has to be a number, by its type or by that of `x`.
    number: bool,
}

/// Two join points that are one, of the function itself or of the callee at a place, and what stood for the variables bound before
/// them (`Own.Joint`).
#[derive(Clone, Debug)]
struct Joint {
    at: Option<VarId>,
    old: JoinPointId,
    new: JoinPointId,
    ties: Vec<(VarId, Tie)>,
}

/// The certificate: what Lean's version is told (`Own.Inl`).
#[derive(Clone, Debug, Default)]
pub struct Found {
    places: Vec<Place>,
    joints: Vec<Joint>,
}

impl Found {
    /// As `InlineReading.lean` reads it, a name written by `word`.
    pub fn text(&self, word: &dyn Fn(&Name) -> String) -> String {
        let number = |n: Option<u32>| n.map_or("_".to_string(), |n| n.to_string());
        let ties = |ts: &[(VarId, Tie)]| {
            let each = ts.iter().map(|(x, (z, num))| {
                let z = match z {
                    Arg::Var(z) => Some(*z),
                    Arg::Erased => None,
                };
                format!(" {x} {} {}", number(z), u8::from(*num))
            });
            format!("{}{}", ts.len(), each.collect::<String>())
        };
        let places = self.places.iter().map(|p| {
            let (g, k) = (word(&p.callee), number(p.rest));
            format!(" {} {g} {k} {} {}", p.x, u8::from(p.number), ties(&p.ties))
        });
        let joints = (self.joints.iter())
            .map(|j| format!(" {} {} {} {}", number(j.at), j.old, j.new, ties(&j.ties)));
        let (n, m) = (self.places.len(), self.joints.len());
        let places = places.collect::<String>();
        format!("{n}{places} {m}{}", joints.collect::<String>())
    }

    /// The functions whose code was put in, one for each place.
    pub fn callees(&self) -> impl Iterator<Item = &Name> {
        self.places.iter().map(|p| &p.callee)
    }
}

/// The old code that is read: the function's, or that of a callee.
#[derive(Default)]
struct Side {
    /// The place whose callee it is.
    place: Option<Place>,
    ties: FxMap<VarId, Tie>,
    /// The variables tied, in order: what a scope binds goes at its end.
    order: Vec<VarId>,
    joins: FxMap<JoinPointId, (JoinPointId, Vec<Param>)>,
    declared: Vec<JoinPointId>,
    /// All its join points and variables so far: Lean's version finds a join point, and the place of a call, by its number.
    numbers: FxSet<JoinPointId>,
    vars: FxSet<VarId>,
}

impl Side {
    /// The old code binds `x`.
    fn var(&mut self, x: VarId) -> Res<()> {
        match self.vars.insert(x) {
            true => Ok(()),
            false => Err(format!("x_{x} is bound twice")),
        }
    }

    fn tie(&mut self, x: VarId, z: Arg, number: bool) -> Res<()> {
        self.var(x)?;
        self.ties.insert(x, (z, number));
        self.order.push(x);
        Ok(())
    }

    fn end_scope(&mut self, ties: usize, joins: usize) {
        for x in self.order.drain(ties..) {
            self.ties.remove(&x);
        }
        for j in self.declared.drain(joins..) {
            self.joins.remove(&j);
        }
    }

    fn is_var(&self, x: VarId, v: VarId) -> bool {
        self.ties.get(&x).is_some_and(|t| t.0 == Arg::Var(v))
    }

    fn is_arg(&self, y: &Arg, z: &Arg) -> bool {
        match y {
            Arg::Erased => *z == Arg::Erased,
            Arg::Var(x) => self.ties.get(x).is_some_and(|t| t.0 == *z),
        }
    }

    fn are_args(&self, ys: &[Arg], zs: &[Arg]) -> bool {
        ys.len() == zs.len() && ys.iter().zip(zs).all(|(y, z)| self.is_arg(y, z))
    }

    /// Whether the old code's `y` is a number for certain.
    fn is_number(&self, y: &Arg) -> bool {
        match y {
            Arg::Erased => true,
            Arg::Var(x) => self.ties.get(x).is_some_and(|t| t.1),
        }
    }

    /// Whether numbers are given where the parameters `ps` hold numbers by their types.
    fn numbers_for(&self, ps: &[Param], ys: &[Arg]) -> bool {
        ps.len() == ys.len() && (ps.iter().zip(ys)).all(|(p, y)| is_obj(&p.ty) || self.is_number(y))
    }
}

/// Whether numbers of these types are boxed alike, for all that the proofs know: small ones are a tagged scalar whatever their type
/// is, a larger one has a cell that says which it is.
fn boxed_alike(t: &IrType, u: &IrType) -> bool {
    t == u || small(t) && small(u)
}

type Code<'a> = (&'a [Instr], &'a Terminal);

fn code(b: &FnBody) -> Code<'_> {
    (&b.instrs, &b.term)
}

/// What is compared.
struct Inlined<'a> {
    /// The functions' code before the pass.
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    sigs: &'a Sigs<'a>,
    /// What the new code binds, all of it: no number twice, so none that a caller still needs is bound anew in a callee's code
    /// (`Own.fresh`), and what stood for a variable where a join point is declared does so at each jump to it (`Own.Tie.within`).
    bound: FxSet<VarId>,
    /// Its join points: each jump is to the one of that number.
    blocks: FxSet<JoinPointId>,
    found: Found,
    /// Whether the certificate is wanted with what stands for what, which only Lean's version reads.
    whole: bool,
    /// The first difference that Lean's version doesn't see.
    unread: Option<String>,
}

impl Inlined<'_> {
    fn ties(&self, side: &Side) -> Vec<(VarId, Tie)> {
        match self.whole {
            true => side.order.iter().map(|x| (*x, side.ties[x])).collect(),
            false => Vec::new(),
        }
    }

    /// Notes that something differs, unless it's the `same`, that Lean's version doesn't read: the function is refused, once all the
    /// rest is compared.
    fn unread(&mut self, same: bool, what: impl FnOnce() -> String) {
        if !same && self.unread.is_none() {
            self.unread = Some(what());
        }
    }

    fn bind(&mut self, side: &mut Side, x: VarId, v: VarId, number: bool) -> Res<()> {
        if !self.bound.insert(v) {
            return Err(format!("x_{v} is bound twice"));
        }
        side.tie(x, Arg::Var(v), number)
    }

    /// The new code's join point `k` is declared.
    fn block(&mut self, k: JoinPointId) -> Res<()> {
        match self.blocks.insert(k) {
            true => Ok(()),
            false => Err(format!("block_{k} is bound twice")),
        }
    }

    /// The parameters of a join point, or of the function (`Own.joined`).
    fn params(&mut self, side: &mut Side, ps: &[Param], qs: &[Param]) -> Res<()> {
        if ps.len() != qs.len() {
            return Err("another number of parameters".into());
        }
        for (p, q) in ps.iter().zip(qs) {
            self.unread(p.ty == q.ty && p.borrow == q.borrow, || {
                format!("x_{} is another kind of parameter", q.x)
            });
            self.bind(side, p.x, q.x, !is_obj(&p.ty))?;
        }
        Ok(())
    }

    /// Whether a call of `f` is given the same: what it's given for an erased parameter it doesn't look at.
    fn same_args(&self, side: &Side, f: &Name, ys: &[Arg], zs: &[Arg]) -> bool {
        let sig = (self.sigs)(f);
        let param = |k: usize| sig.as_ref().and_then(|s| s.params.get(k));
        let erased = |k: usize| param(k).is_some_and(|p| p.ty == IrType::Erased);
        let mut each = ys.iter().zip(zs).enumerate();
        ys.len() == zs.len() && each.all(|(k, (y, z))| erased(k) || side.is_arg(y, z))
    }

    /// Whether `let _ : t := e` is `let _ : u := f` (`Own.tiedE`).
    fn same_value(
        &mut self,
        side: &Side,
        (t, e): (&IrType, &Expr),
        (u, f): (&IrType, &Expr),
    ) -> bool {
        let var = |x: &VarId, v: &VarId| side.is_var(*x, *v);
        let args = |ys: &[Arg], zs: &[Arg]| side.are_args(ys, zs);
        // (what of it Lean's version doesn't read is the same, too)
        let mut all = t == u;
        let same = match (e, f) {
            (Expr::Ctor(c, ys), Expr::Ctor(d, zs)) => {
                all &= c == d;
                kind(c) == kind(d) && args(ys, zs)
            }
            (Expr::Reuse(x, c, left, ys), Expr::Reuse(v, d, left2, zs)) => {
                all &= c == d;
                var(x, v) && kind(c) == kind(d) && left == left2 && args(ys, zs)
            }
            (Expr::Proj(i, x), Expr::Proj(j, v)) | (Expr::UProj(i, x), Expr::UProj(j, v)) => {
                i == j && var(x, v)
            }
            (Expr::SProj(n, o, x), Expr::SProj(m, p, v)) => (n, o, t) == (m, p, u) && var(x, v),
            (Expr::Fap(f, ys), Expr::Fap(g, zs)) => {
                all &= f == g && args(ys, zs);
                // (the proofs know the reads of an array's element as one)
                let reads = |f: &Name| (self.sigs)(f).and_then(|s| s.element);
                (f == g || reads(f).is_some() && reads(f) == reads(g))
                    && self.same_args(side, f, ys, zs)
            }
            (Expr::Pap(f, ys), Expr::Pap(g, zs)) => f == g && args(ys, zs),
            (Expr::Ap(x, ys), Expr::Ap(v, zs)) => var(x, v) && args(ys, zs),
            (Expr::Box(t, x), Expr::Box(u, v)) => {
                all &= t == u;
                boxed_alike(t, u) && var(x, v)
            }
            (Expr::Unbox(x), Expr::Unbox(v)) => boxed_alike(t, u) && var(x, v),
            (Expr::IsShared(x), Expr::IsShared(v)) => var(x, v),
            (Expr::Lit(a, _), Expr::Lit(b, _)) => a == b,
            _ => false,
        };
        let same = same && is_obj(t) == is_obj(u);
        if same {
            self.unread(all, || {
                "another type, or a constructor of another name".into()
            });
        }
        same
    }

    /// Whether `i`, which binds nothing, is `j` (`Own.tiedI`).
    fn same_instr(&mut self, side: &Side, i: &Instr, j: &Instr) -> bool {
        let var = |x: &VarId, v: &VarId| side.is_var(*x, *v);
        let mut all = true;
        let same = match (i, j) {
            (Instr::Set(x, i, y), Instr::Set(v, j, z)) => i == j && var(x, v) && side.is_arg(y, z),
            (Instr::SetTag(x, k), Instr::SetTag(v, l)) => k == l && var(x, v),
            (Instr::USet(x, i, y), Instr::USet(v, j, z)) => i == j && var(x, v) && var(y, z),
            (Instr::SSet(x, n, o, y, t), Instr::SSet(v, m, p, z, u)) => {
                (n, o, t) == (m, p, u) && var(x, v) && var(y, z)
            }
            (
                Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                },
                Instr::Inc {
                    x: v,
                    n: m,
                    check: c,
                    persistent: p,
                },
            )
            | (
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                },
                Instr::Dec {
                    x: v,
                    n: m,
                    check: c,
                    persistent: p,
                },
            ) => {
                all = (check, persistent) == (c, p);
                n == m && var(x, v)
            }
            (Instr::Del(x), Instr::Del(v)) => var(x, v),
            _ => false,
        };
        if same {
            self.unread(all, || {
                "a count that takes something else for granted".into()
            });
        }
        same
    }

    /// Whether the new code is the old one, some calls replaced (`Own.Inl.walk`).
    fn walk(&mut self, side: &mut Side, old: Code, new: Code) -> Res<()> {
        let (ties, joins) = (side.order.len(), side.declared.len());
        let r = self.walk_scope(side, old, new);
        side.end_scope(ties, joins);
        r
    }

    fn walk_scope(&mut self, side: &mut Side, (mut is, t): Code, (mut js, u): Code) -> Res<()> {
        loop {
            match (is.split_first(), js.split_first()) {
                (Some((Instr::Jdecl(j, ps, b), is1)), Some((Instr::Jdecl(k, qs, c), js1))) => {
                    if !side.numbers.insert(*j) {
                        return Err(format!("block_{j} is bound twice"));
                    }
                    self.block(*k)?;
                    self.found.joints.push(Joint {
                        at: side.place.as_ref().map(|p| p.x),
                        old: *j,
                        new: *k,
                        ties: self.ties(side),
                    });
                    let (n, m) = (side.order.len(), side.declared.len());
                    self.params(side, ps, qs)?;
                    self.walk(side, code(b), code(c))?;
                    side.end_scope(n, m);
                    side.joins.insert(*j, (*k, ps.clone()));
                    side.declared.push(*j);
                    (is, js) = (is1, js1);
                }
                (Some((Instr::Vdecl(x, ty, e), is1)), next) => {
                    if let Some((Instr::Vdecl(v, ty2, f), js1)) = next
                        && self.same_value(side, (ty, e), (ty2, f))
                    {
                        self.bind(side, *x, *v, !is_obj(ty))?;
                        (is, js) = (is1, js1);
                        continue;
                    }
                    let Expr::Fap(g, ys) = e else {
                        return Err(format!("another value for x_{x}"));
                    };
                    return self.replaced(side, (*x, ty), g, ys, (is1, t), (js, u));
                }
                (Some((i, is1)), Some((j, js1))) if self.same_instr(side, i, j) => {
                    (is, js) = (is1, js1);
                }
                (None, None) => return self.ends(side, t, u),
                (None, _) => return Err("the new code goes on".into()),
                (Some(_), _) => return Err("another instruction".into()),
            }
        }
    }

    /// The new code `new` has that of `g` in the place of `let x := g ys`, after which the old one goes on with `rest`
    /// (`Own.Inl.placeOk`).
    fn replaced(
        &mut self,
        side: &mut Side,
        (x, ty): (VarId, &IrType),
        g: &Name,
        ys: &[Arg],
        rest: Code,
        new: Code,
    ) -> Res<()> {
        if side.place.is_some() {
            return Err(format!("a callee's call of {g} isn't there as it was"));
        }
        // (a constant isn't called: its value is made once and there for good, what its code gives is new each time)
        if ys.is_empty() {
            return Err(format!("the constant {g} isn't there as it was"));
        }
        let d = (self.callee)(g).ok_or_else(|| format!("{g}'s code isn't known"))?;
        let Decl::Fdecl {
            params,
            ty: ret,
            body,
            ..
        } = &*d
        else {
            return Err(format!("{g} has no code"));
        };
        let ties = self.ties(side);
        let last = rest.0.is_empty() && *rest.1 == Terminal::Ret(Arg::Var(x));
        let (k, js) = match new.0.split_first() {
            Some((Instr::Jdecl(k, qs, b), js)) if !last => {
                let [q] = &qs[..] else {
                    return Err(format!("block_{k} takes more than what {g} returns"));
                };
                self.unread(q.ty == *ty && !q.borrow, || {
                    format!("x_{} is of another kind than what {g} returns", q.x)
                });
                self.block(*k)?;
                let (n, m) = (side.order.len(), side.declared.len());
                self.bind(side, x, q.x, !is_obj(ty))?;
                self.walk(side, rest, code(b))?;
                side.end_scope(n, m);
                (Some(*k), js)
            }
            _ if last => {
                side.var(x)?;
                (None, new.0)
            }
            _ => return Err(format!("another value for x_{x}")),
        };
        let place = Place {
            x,
            callee: g.clone(),
            rest: k,
            ties,
            number: !(is_obj(ty) && is_obj(ret)),
        };
        self.found.places.push(place.clone());
        if params.len() != ys.len() {
            return Err(format!("{g} is called with another number of arguments"));
        }
        // what the callee's parameters are given stands for them; nothing for an erased one, whatever that is given: its callee
        // doesn't look at it
        let mut inside = Side {
            place: Some(place),
            ..Side::default()
        };
        for (p, y) in params.iter().zip(ys) {
            let z = match y {
                _ if p.ty == IrType::Erased => Arg::Erased,
                Arg::Erased => Arg::Erased,
                Arg::Var(y) => match side.ties.get(y) {
                    Some(t) if t.1 || is_obj(&p.ty) => t.0,
                    Some(_) => return Err(format!("{g} is given an object for a number, x_{y}")),
                    None => return Err(format!("nothing stands for x_{y}")),
                },
            };
            inside.tie(p.x, z, !is_obj(&p.ty))?;
        }
        self.walk(&mut inside, code(body), (js, new.1))
    }

    fn ends(&mut self, side: &mut Side, t: &Terminal, u: &Terminal) -> Res<()> {
        let same = match (t, u) {
            (Terminal::Ret(a), _) => match &side.place {
                None => matches!(u, Terminal::Ret(z) if side.is_arg(a, z)),
                Some(p) if p.number && !side.is_number(a) => {
                    return Err(format!("{} returns an object for a number", p.callee));
                }
                Some(p) => match (p.rest, u) {
                    (None, Terminal::Ret(z)) => side.is_arg(a, z),
                    (Some(k), Terminal::Jmp(j, zs)) => {
                        k == *j && side.are_args(std::slice::from_ref(a), zs)
                    }
                    _ => false,
                },
            },
            (Terminal::Jmp(j, ys), Terminal::Jmp(k, zs)) => match side.joins.get(j) {
                Some((_, ps)) if !side.numbers_for(ps, ys) => {
                    return Err(format!("block_{j} is given an object for a number"));
                }
                Some((new, _)) => new == k && side.are_args(ys, zs),
                None => false,
            },
            (
                Terminal::Case { tid, x, x_ty, alts },
                Terminal::Case {
                    tid: tid2,
                    x: v,
                    x_ty: v_ty,
                    alts: alts2,
                },
            ) => {
                self.unread(tid == tid2 && x_ty == v_ty, || {
                    "a case of another type".into()
                });
                if !side.is_var(*x, *v) || alts.len() != alts2.len() {
                    return Err("another case".into());
                }
                for (a, b) in alts.iter().zip(alts2) {
                    match (a, b) {
                        (Alt::Ctor(c, _), Alt::Ctor(d, _)) if kind(c) == kind(d) => {
                            self.unread(c == d, || "a constructor of another name".into());
                        }
                        (Alt::Default(_), Alt::Default(_)) => {}
                        _ => return Err("another alternative".into()),
                    }
                    self.walk(side, code(alt_body(a)), code(alt_body(b)))?;
                }
                true
            }
            (Terminal::Unreachable, Terminal::Unreachable) => true,
            _ => false,
        };
        match same {
            true => Ok(()),
            false => Err("another end".into()),
        }
    }
}

/// Whether `new` does what `old` does, the code of functions that `callee` gives in the place of some calls (`Own.Inl.ok`), and what
/// was found on the way, with what stands for what if `whole`. An error that ends in [`BEYOND`] is one that Lean's version doesn't
/// see, and accepts what was found.
pub(in crate::opt) fn inlined(
    old: &Decl,
    new: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    sigs: &Sigs,
    whole: bool,
) -> (Res<()>, Found) {
    let mut c = Inlined {
        callee,
        sigs,
        bound: FxSet::default(),
        blocks: FxSet::default(),
        found: Found::default(),
        whole,
        unread: None,
    };
    let (
        Decl::Fdecl { params, body, .. },
        Decl::Fdecl {
            params: qs,
            body: now,
            ..
        },
    ) = (old, new)
    else {
        return (Err("no code".into()), c.found);
    };
    let mut side = Side::default();
    // (what calls the function goes by the numbers of its parameters: `Judged::same_signature`)
    let said = match params.iter().map(|p| p.x).eq(qs.iter().map(|q| q.x)) {
        false => Err("other parameters".into()),
        true => (c.params(&mut side, params, qs))
            .and_then(|()| c.walk(&mut side, code(body), code(now))),
    };
    let said = match c.unread {
        Some(what) if said.is_ok() => Err(what + BEYOND),
        _ => said,
    };
    (said, c.found)
}

const BEYOND: &str = " (beyond the proof)";

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{DeclInfo, LitObj, Nat};
    use IrType::{Erased, Object, TObject, Tagged, UInt8};

    fn param(x: VarId, ty: IrType) -> Param {
        Param {
            x,
            borrow: false,
            ty,
        }
    }

    fn function(f: &str, params: Vec<Param>, ty: IrType, body: FnBody) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(f),
            params,
            ty,
            body,
            info: DeclInfo::default(),
        }
    }

    fn body(instrs: Vec<Instr>, term: Terminal) -> FnBody {
        FnBody { instrs, term }
    }

    fn set(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, TObject, e)
    }

    fn call(f: &str, ys: &[VarId]) -> Expr {
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        Expr::Fap(Name::from_dotted(f), ys)
    }

    fn block(j: JoinPointId, x: VarId, instrs: Vec<Instr>, term: Terminal) -> Instr {
        Instr::Jdecl(j, vec![param(x, TObject)], body(instrs, term))
    }

    fn ret(x: VarId) -> Terminal {
        Terminal::Ret(Arg::Var(x))
    }

    fn jump(j: JoinPointId, x: VarId) -> Terminal {
        Terminal::Jmp(j, vec![Arg::Var(x)])
    }

    fn count(x: VarId) -> Instr {
        Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        }
    }

    /// `T.g (x_1 x_2 : TObject) := let x_3 := T.k x_1 x_2; ret x_3`.
    fn callee() -> Decl {
        let params = vec![param(1, TObject), param(2, TObject)];
        let code = body(vec![set(3, call("T.k", &[1, 2]))], ret(3));
        function("T.g", params, TObject, code)
    }

    /// What the check says of `T.f (x_1 x_2 : TObject)` with the body `new` where it was `old`; `g`: the one function whose code is
    /// known.
    fn says(old: &FnBody, new: &FnBody, g: &Decl) -> Result<usize, String> {
        let f = |b: &FnBody| {
            let params = vec![param(1, TObject), param(2, TObject)];
            function("T.f", params, TObject, b.clone())
        };
        let callee = |f: &Name| (f == g.name()).then(|| Arc::new(g.clone()));
        // (`T.t` takes a type first)
        let sigs = |f: &Name| {
            let first = if f.to_string() == "T.t" {
                Erased
            } else {
                TObject
            };
            Some(Rc::new(Sig {
                params: vec![param(1, first), param(2, TObject)],
                untouched: Vec::new(),
                c: false,
                ret: TObject,
                held: Vec::new(),
                held_ret: false,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let (said, found) = inlined(&f(old), &f(new), &callee, &sigs, false);
        said.map(|()| found.places.len())
    }

    /// `inc x_1; let x_3 := T.g x_1 x_2; let x_4 := T.h x_3 x_1; ret x_4`.
    fn in_the_middle() -> FnBody {
        let rest = set(4, call("T.h", &[3, 1]));
        body(vec![count(1), set(3, call("T.g", &[1, 2])), rest], ret(4))
    }

    /// `rest` as the join point `block_9 (x_3)`, then `T.g`'s code, `let x_n := T.k x_1 x_2`, and a jump.
    fn replaced(rest: Vec<Instr>, n: VarId, end: Terminal) -> FnBody {
        let k = block(9, 3, rest, ret(4));
        body(vec![count(1), k, set(n, call("T.k", &[1, 2]))], end)
    }

    fn rest(ys: &[VarId]) -> Vec<Instr> {
        vec![set(4, call("T.h", ys))]
    }

    /// spec 048 FR10: a callee's code in the place of its call, its parameters bound to what the call gives, its variables under numbers
    /// of their own and its return a jump to the rest of the caller, is accepted. A mistake in any of these is refused.
    #[test]
    fn each_mistake_in_putting_a_callees_code_in_is_refused() {
        let (old, g) = (in_the_middle(), callee());
        let new = replaced(rest(&[3, 1]), 5, jump(9, 5));
        assert_eq!(says(&old, &new, &g), Ok(1));
        assert_eq!(says(&old, &old, &g), Ok(0));
        let with = |i: usize, new: Instr| {
            let mut b = replaced(rest(&[3, 1]), 5, jump(9, 5));
            b.instrs[i] = new;
            b
        };
        let two = vec![param(3, TObject), param(6, TObject)];
        let two = Instr::Jdecl(9, two, body(rest(&[3, 1]), ret(4)));
        for (wrong, why) in [
            // a number that the caller has, and one that another part of the new code has
            (replaced(rest(&[3, 1]), 1, jump(9, 1)), "x_1 is bound twice"),
            (replaced(rest(&[3, 1]), 4, jump(9, 4)), "x_4 is bound twice"),
            // the callee's return left as it is, a jump elsewhere, and with something else
            (replaced(rest(&[3, 1]), 5, ret(5)), "another end"),
            (replaced(rest(&[3, 1]), 5, jump(8, 5)), "another end"),
            (replaced(rest(&[3, 1]), 5, jump(9, 1)), "another end"),
            // another function's code, and the arguments exchanged
            (
                with(2, set(5, call("T.h", &[1, 2]))),
                "a callee's call of T.k isn't there as it was",
            ),
            (
                with(2, set(5, call("T.k", &[2, 1]))),
                "a callee's call of T.k isn't there as it was",
            ),
            // the rest of the caller: another variable and nothing of it (its call could only have been replaced), and one with more
            // parameters
            (
                replaced(rest(&[3, 2]), 5, jump(9, 5)),
                "T.h's code isn't known",
            ),
            (replaced(vec![], 5, jump(9, 5)), "T.h's code isn't known"),
            (with(1, two), "block_9 takes more than what T.g returns"),
            // what comes before the call: something else, left out, and done twice
            (with(0, count(2)), "another instruction"),
            (
                body(new.instrs[1..].to_vec(), jump(9, 5)),
                "another instruction",
            ),
            (
                body([vec![count(1)], new.instrs.clone()].concat(), jump(9, 5)),
                "another value for x_3",
            ),
        ] {
            assert_eq!(says(&old, &wrong, &g), Err(why.into()), "{wrong:?}");
        }
        // the callee's code isn't known, or the old code gives it another number of arguments
        let unknown = function("T.other", vec![], TObject, callee_body());
        let said = says(&old, &new, &unknown);
        assert_eq!(said, Err("T.g's code isn't known".into()));
        let mut fewer = old.clone();
        fewer.instrs[1] = set(3, call("T.g", &[1]));
        let said = says(&fewer, &new, &g).unwrap_err();
        assert!(said.contains("another number of arguments"), "{said}");
    }

    fn callee_body() -> FnBody {
        match callee() {
            Decl::Fdecl { body, .. } => body,
            Decl::Extern { .. } => unreachable!(),
        }
    }

    /// spec 048 FR10, spec 015 FR23: where the call is the last thing the function does, the callee's returns stay returns. As jumps to a join
    /// point that returns, they would do the same, and the callee's own last call would be none any more: a loop of two functions would
    /// use up the stack, of which the proof says nothing.
    #[test]
    fn a_tail_calls_code_goes_behind_no_join_point() {
        let old = body(vec![set(3, call("T.g", &[1, 2]))], ret(3));
        let code = || set(5, call("T.k", &[1, 2]));
        assert_eq!(says(&old, &body(vec![code()], ret(5)), &callee()), Ok(1));
        let behind = body(vec![block(9, 3, vec![], ret(3)), code()], jump(9, 5));
        let said = says(&old, &behind, &callee()).unwrap_err();
        assert_eq!(said, "a callee's call of T.k isn't there as it was");
    }

    /// spec 048 FR10: only the function's own calls are replaced, none in a callee's code: that code is the callee's as it was before
    /// anything was put into it.
    #[test]
    fn no_call_is_replaced_in_a_callees_code() {
        // `T.g` calls itself
        let mut g = callee();
        if let Decl::Fdecl { body: b, .. } = &mut g {
            *b = body(vec![set(3, call("T.g", &[2, 1]))], ret(3));
        }
        let old = body(vec![set(3, call("T.g", &[1, 2]))], ret(3));
        let once = body(vec![set(5, call("T.g", &[2, 1]))], ret(5));
        let twice = body(vec![set(5, call("T.g", &[1, 2]))], ret(5));
        assert_eq!(says(&old, &once, &g), Ok(1));
        let said = says(&old, &twice, &g);
        assert_eq!(said, Ok(0), "the call itself, renamed");
        let deeper = body(vec![set(5, call("T.k", &[1, 2]))], ret(5));
        let said = says(&old, &deeper, &g).unwrap_err();
        assert_eq!(said, "a callee's call of T.g isn't there as it was");
    }

    /// spec 048 FR10: a constant's code is never put in the place of its value, which is one object for the whole program, made once,
    /// maybe by an initializer that gives another one.
    #[test]
    fn a_constants_code_is_no_place_for_its_value() {
        let made = |x: VarId, f: &str| body(vec![set(x, call(f, &[]))], ret(x));
        let g = function("T.g", vec![], TObject, made(1, "T.k"));
        let old = made(3, "T.g");
        assert_eq!(says(&old, &made(5, "T.g"), &g), Ok(0));
        let said = says(&old, &made(5, "T.k"), &g).unwrap_err();
        assert_eq!(said, "the constant T.g isn't there as it was");
    }

    /// spec 048 FR10: a number is a number by what the old code says of it: an object where a parameter, a join point or the callee's result
    /// takes a small one is refused, since the old program would end there in the proofs' model. For a parameter that was erased, anything
    /// may be given.
    #[test]
    fn an_object_in_a_numbers_place_is_refused() {
        // `T.g (x_1 : t) (x_2 : TObject) : r := ret x_2`
        let g = |t: IrType, r: IrType| {
            let params = vec![param(1, t), param(2, TObject)];
            function("T.g", params, r, body(vec![], ret(2)))
        };
        let old = in_the_middle();
        let new = body(
            vec![count(1), block(9, 3, rest(&[3, 1]), ret(4))],
            jump(9, 2),
        );
        assert_eq!(says(&old, &new, &g(TObject, TObject)), Ok(1));
        assert_eq!(says(&old, &new, &g(Erased, TObject)), Ok(1));
        for t in [Tagged, UInt8] {
            let said = says(&old, &new, &g(t, TObject));
            assert_eq!(said, Err("T.g is given an object for a number, x_1".into()));
        }
        let said = says(&old, &new, &g(TObject, Tagged));
        assert_eq!(said, Err("T.g returns an object for a number".into()));
        // `block_1 (x_5 : t) := ret x_5; jmp block_1 x_1`, in both codes
        let to = |t: IrType| {
            let b = Instr::Jdecl(1, vec![param(5, t)], body(vec![], ret(5)));
            body(vec![b], jump(1, 1))
        };
        assert_eq!(says(&to(Object), &to(Object), &callee()), Ok(0));
        let said = says(&to(Tagged), &to(Tagged), &callee());
        assert_eq!(said, Err("block_1 is given an object for a number".into()));
        // what a call gives for a type may differ; that is told of, since only a mistake makes it so
        let typed = |x: VarId| body(vec![set(3, call("T.t", &[x, 2]))], ret(3));
        let said = says(&typed(1), &typed(2), &callee()).unwrap_err();
        assert!(said.ends_with(BEYOND), "{said}");
        let other = body(vec![set(3, call("T.t", &[1, 1]))], ret(3));
        let said = says(&typed(1), &other, &callee()).unwrap_err();
        assert!(!said.ends_with(BEYOND), "{said}");
    }

    /// spec 048 FR10: what the proof's language has no word for is compared too: the type of a value, a parameter or a `case`, the name of a
    /// constructor, and what a count takes for granted. The reason says that Lean's version doesn't see it.
    #[test]
    fn what_the_proof_does_not_read_is_compared_too() {
        let pair = |name: &str| CtorInfo {
            name: Name::from_dotted(name),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let counted = |check, persistent| {
            let (x, n) = (1, 1);
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            }
        };
        let made = |c: &str| set(3, Expr::Ctor(pair(c), vec![Arg::Var(1), Arg::Var(2)]));
        let zero = || Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj::default());
        let number = |t: IrType| Instr::Vdecl(3, t, zero());
        let boxed = |t: IrType| set(3, Expr::Box(t, 1));
        let taken = |t: IrType, borrow| {
            let p = Param {
                borrow,
                ..param(5, t)
            };
            Instr::Jdecl(1, vec![p], body(vec![], ret(5)))
        };
        let alone = |i: Instr| body(vec![i], ret(2));
        for (a, b) in [
            (made("T.mk"), made("T.other")),
            (number(UInt8), number(Tagged)),
            (boxed(UInt8), boxed(IrType::UInt16)),
            (counted(true, false), counted(false, false)),
            (counted(true, false), counted(true, true)),
            (taken(TObject, false), taken(Object, false)),
            (taken(TObject, false), taken(TObject, true)),
        ] {
            let (a, b) = (alone(a), alone(b));
            assert_eq!(says(&a, &a, &callee()), Ok(0));
            let said = says(&a, &b, &callee()).unwrap_err();
            assert!(said.ends_with(BEYOND), "{a:?} {b:?}: {said}");
        }
        let case = |tid: &str, x_ty: IrType, c: &str| {
            let alts = vec![Alt::Ctor(pair(c), body(vec![], ret(2)))];
            let tid = Name::from_dotted(tid).into();
            body(
                vec![],
                Terminal::Case {
                    tid,
                    x: 1,
                    x_ty,
                    alts,
                },
            )
        };
        let was = || case("T", TObject, "T.mk");
        assert_eq!(says(&was(), &was(), &callee()), Ok(0));
        for other in [
            case("U", TObject, "T.mk"),
            case("T", Object, "T.mk"),
            case("T", TObject, "T.other"),
        ] {
            let said = says(&was(), &other, &callee()).unwrap_err();
            assert!(said.ends_with(BEYOND), "{other:?}: {said}");
        }
    }

    /// spec 048 FR10: each number is bound once, in the old code too: Lean's version finds a place and a join point by its number.
    #[test]
    fn a_number_bound_twice_is_refused_in_either_code() {
        let twice = |j: JoinPointId, x: VarId| {
            let (a, b) = (block(1, 5, vec![], ret(5)), block(j, x, vec![], ret(x)));
            body(vec![a, b], jump(1, 1))
        };
        let right = twice(2, 6);
        assert_eq!(says(&right, &right, &callee()), Ok(0));
        for (old, new, why) in [
            (&right, twice(1, 6), "block_1 is bound twice"),
            (&right, twice(2, 5), "x_5 is bound twice"),
            (&twice(1, 6), right.clone(), "block_1 is bound twice"),
            (&twice(2, 5), right.clone(), "x_5 is bound twice"),
        ] {
            assert_eq!(says(old, &new, &callee()), Err(why.into()));
        }
        // a call in each of two alternatives, of which one is replaced
        let two = |a: FnBody, b: FnBody| {
            let (tid, x) = (Name::from_dotted("T").into(), 1);
            let case = Terminal::Case {
                tid,
                x,
                x_ty: TObject,
                alts: vec![Alt::Default(a), Alt::Default(b)],
            };
            body(vec![], case)
        };
        let calls = |x: VarId| body(vec![set(x, call("T.g", &[1, 2]))], ret(x));
        let put_in = || body(vec![set(5, call("T.k", &[1, 2]))], ret(5));
        let new = two(put_in(), calls(6));
        assert_eq!(says(&two(calls(3), calls(4)), &new, &callee()), Ok(1));
        let said = says(&two(calls(3), calls(3)), &new, &callee());
        assert_eq!(said, Err("x_3 is bound twice".into()));
    }
}
