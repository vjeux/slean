//! spec 048 FR9: what the check proved in Lean takes as given, and the code generator goes by.
//!
//! The proof takes a value to have the type that the IR gives it. So a field that an object hasn't got is no
//! fault there, and it doesn't know that an object made in the frame has room for object fields alone. The
//! generator tells such an object by its variable, and keeps by its variable what else it knows of a value, for
//! the whole function. A pass that takes one variable for another makes code that is wrong in just that; compiled,
//! it writes past an object, or gives a part of the stack to the allocator.
//!
//! [`Checker::fit`] refuses a variable that is bound twice, used where it isn't bound, or used as what its type
//! isn't, and any use of a parameter that was erased. [`Checker::fits`] and [`Checker::fits_case`] refuse what doesn't suit the object that a variable is known
//! to hold on the way there. So the check in Rust refuses more than the proved one, never less. Of an object whose
//! constructor isn't known there, they say nothing.

use std::ops::Range;

use super::*;
use crate::opt::rc_opt::is_heap_boxed_scalar_ty;

/// The type of each variable of a function.
pub(super) struct Types<'a> {
    of: FxMap<VarId, &'a IrType>,
    /// A variable that is bound twice, both times with one type.
    twice: Option<VarId>,
}

impl<'a> Types<'a> {
    /// An error where a variable has two types, or one that the proof has no word for.
    pub(super) fn of(params: &'a [Param], b: &'a FnBody) -> Res<Types<'a>> {
        let mut m = Types {
            of: FxMap::default(),
            twice: None,
        };
        m.add_all(params)?;
        m.body(b)?;
        Ok(m)
    }

    fn body(&mut self, b: &'a FnBody) -> Res<()> {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, _) => self.add(*x, t)?,
                Instr::Jdecl(_, ps, b) => {
                    self.add_all(ps)?;
                    self.body(b)?;
                }
                _ => {}
            }
        }
        match &b.term {
            Terminal::Case { alts, .. } => alts.iter().try_for_each(|a| self.body(alt_body(a))),
            _ => Ok(()),
        }
    }

    fn add_all(&mut self, ps: &'a [Param]) -> Res<()> {
        ps.iter().try_for_each(|p| self.add(p.x, &p.ty))
    }

    fn add(&mut self, x: VarId, t: &'a IrType) -> Res<()> {
        let before = self.of.insert(x, t);
        if matches!(t, IrType::Struct(..) | IrType::Union(..)) || before.is_some_and(|u| u != t) {
            return Err(format!("x_{x} has a type outside the proof"));
        }
        if before.is_some() {
            self.twice = Some(x);
        }
        Ok(())
    }

    pub(super) fn get(&self, x: VarId) -> Option<&'a IrType> {
        self.of.get(&x).copied()
    }
}

/// Whether a `u` may be used as a `t`: a number of the same type, or an object or a boxed number. Which one of
/// these it is the types need not tell (Lean's `eqvTypes`): an erased argument is `box(0)`, whatever its type. But
/// what is an `object` is no `tagged` value: nobody would count it any more.
fn same(u: &IrType, t: &IrType) -> bool {
    u == t || !u.is_scalar() && !t.is_scalar() && (u, t) != (&IrType::Object, &IrType::Tagged)
}

/// A walk over all code of a function, also what no run gets to.
struct Fit<'c, 'a> {
    c: &'c Checker<'a>,
    /// The function's own erased parameters. Its callers may give an object for one, which they don't tell of
    /// ([`Fit::given`]), so nothing here may look at it.
    erased: FxSet<VarId>,
    /// What is bound where the walk is.
    vars: FxSet<VarId>,
    blocks: FxSet<JoinPointId>,
}

impl Fit<'_, '_> {
    /// Whether `x` may be used here, as a `t`.
    fn is(&self, x: VarId, t: &IrType) -> Res<()> {
        match self.c.types.get(x) {
            _ if self.erased.contains(&x) => {
                Err(format!("x_{x} is used, and what it holds was erased"))
            }
            Some(u) if self.vars.contains(&x) => match same(u, t) {
                true => Ok(()),
                false => Err(format!("x_{x} is used as {t}, and it is {u}")),
            },
            _ => Err(format!("x_{x} is used where it is not bound")),
        }
    }

    fn arg(&self, a: &Arg, t: &IrType) -> Res<()> {
        match a {
            Arg::Var(x) => self.is(*x, t),
            Arg::Erased if t.is_scalar() => Err(format!("an erased value is used as {t}")),
            Arg::Erased => Ok(()),
        }
    }

    fn args(&self, ys: &[Arg], ps: &[Param]) -> Res<()> {
        if ys.len() != ps.len() {
            return Err("called with another number of arguments".into());
        }
        let mut given = ys.iter().zip(ps);
        given.try_for_each(|(y, p)| self.arg(y, &p.ty))
    }

    /// What a call gives a function with the parameters `ps`. What was erased here may be handed on for what is erased
    /// there, which doesn't look at it either.
    fn given(&self, ys: &[Arg], ps: &[Param]) -> Res<()> {
        if ys.len() != ps.len() {
            return Err("called with another number of arguments".into());
        }
        let mut given = ys.iter().zip(ps);
        given.try_for_each(|(y, p)| match y {
            Arg::Var(x) if p.ty == IrType::Erased && self.erased.contains(x) => Ok(()),
            y => self.arg(y, &p.ty),
        })
    }

    fn object(&self, x: VarId) -> Res<()> {
        self.is(x, &IrType::TObject)
    }

    /// Whether `x` is a number of type `t`.
    fn number(&self, x: VarId, t: &IrType) -> Res<()> {
        match t.is_scalar() {
            true => self.is(x, t),
            false => Err(format!("x_{x} is taken for a number, and it is {t}")),
        }
    }

    fn objects(&self, ys: &[Arg]) -> Res<()> {
        ys.iter().try_for_each(|y| self.arg(y, &IrType::TObject))
    }

    fn body(&mut self, params: &[Param], b: &FnBody) -> Res<()> {
        self.vars.extend(params.iter().map(|p| p.x));
        for i in &b.instrs {
            self.instr(i)?;
        }
        match &b.term {
            Terminal::Case { x, x_ty, alts, .. } => {
                self.is(*x, x_ty)?;
                let with_fields = |a: &Alt| matches!(a, Alt::Ctor(c, _) if c.is_ref());
                let float = matches!(x_ty, IrType::Float | IrType::Float32);
                if float || x_ty.is_scalar() && alts.iter().any(with_fields) {
                    return Err(format!("a case is on x_{x}, which is {x_ty}"));
                }
                (alts.iter()).try_for_each(|a| self.body(&[], alt_body(a)))?;
            }
            Terminal::Ret(a) => self.arg(a, self.c.ret)?,
            Terminal::Jmp(j, _) if !self.blocks.contains(j) => {
                return Err(format!("a jump to block {j}, which is not known there"));
            }
            Terminal::Jmp(j, ys) => self.args(ys, self.c.block(*j)?.params)?,
            Terminal::Unreachable => {}
        }
        // (each is bound here alone)
        for p in params {
            self.vars.remove(&p.x);
        }
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, ..) => drop(self.vars.remove(x)),
                Instr::Jdecl(j, ..) => drop(self.blocks.remove(j)),
                _ => {}
            }
        }
        Ok(())
    }

    fn instr(&mut self, i: &Instr) -> Res<()> {
        match i {
            Instr::Vdecl(x, t, e) => {
                self.expr(t, e)?;
                self.vars.insert(*x);
            }
            // (a loop's jumps back to itself)
            Instr::Jdecl(j, ps, b) => {
                self.blocks.insert(*j);
                self.body(ps, b)?;
            }
            Instr::Set(x, _, y) => {
                self.object(*x)?;
                self.arg(y, &IrType::TObject)?;
            }
            Instr::USet(x, _, y) => {
                self.object(*x)?;
                self.is(*y, &IrType::USize)?;
            }
            Instr::SSet(x, _, _, y, t) => {
                self.object(*x)?;
                self.number(*y, t)?;
            }
            Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
                self.object(*x)?
            }
        }
        Ok(())
    }

    /// Whether `e` gives a `t`, and is given what it takes.
    fn expr(&self, t: &IrType, e: &Expr) -> Res<()> {
        let gives = match e {
            Expr::UProj(..) => *t == IrType::USize,
            Expr::IsShared(_) => *t == IrType::UInt8,
            Expr::SProj(..) | Expr::Unbox(_) => t.is_scalar(),
            // (what is known of the number is what it says)
            Expr::Lit(LitVal::Num(n), _) => {
                let most = |bits: u32| n.to_u64().is_some_and(|n| n >> bits == 0);
                match t {
                    IrType::UInt8 => most(8),
                    IrType::UInt16 => most(16),
                    IrType::UInt32 => most(32),
                    IrType::UInt64 | IrType::USize => n.to_u64().is_some(),
                    // (a larger one is an object)
                    IrType::Tagged => most(63),
                    _ => true,
                }
            }
            Expr::Fap(..) => true,
            _ => !t.is_scalar(),
        };
        if !gives {
            return Err(format!("a value is called {t}, and it is none"));
        }
        match e {
            Expr::Ctor(_, ys) => self.objects(ys),
            Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                self.object(*x)?;
                self.objects(ys)
            }
            Expr::Reset(_, x)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => self.object(*x),
            Expr::Box(t, x) => self.number(*x, t),
            Expr::Lit(..) => Ok(()),
            Expr::Pap(f, ys) => {
                self.objects(ys)?;
                match ys.len() < self.c.sig(f)?.params.len() {
                    true => Ok(()),
                    false => Err(format!("a closure of {f} holds all that it takes")),
                }
            }
            // (a constant that nothing is known of: the walk says whether it may be read)
            Expr::Fap(f, ys) if ys.is_empty() && self.c.sig(f).is_err() => Ok(()),
            Expr::Fap(f, ys) => {
                let sig = self.c.sig(f)?;
                // (an object that it gives is the caller's to release)
                if !same(&sig.ret, t) || is_obj(&sig.ret) && !is_obj(t) {
                    return Err(format!("{f} gives no {t}"));
                }
                self.given(ys, &sig.params)
            }
        }
    }
}

impl Checker<'_> {
    /// Whether each variable is bound once, before it is used, and used as what its type says.
    pub(super) fn fit(&self) -> Res<()> {
        if let Some(x) = self.types.twice {
            return Err(format!("x_{x} is bound twice"));
        }
        let erased = self.params.iter().filter(|p| p.ty == IrType::Erased);
        let mut fit = Fit {
            c: self,
            erased: erased.map(|p| p.x).collect(),
            vars: FxSet::default(),
            blocks: FxSet::default(),
        };
        fit.body(self.params, self.body)
    }

    /// Whether the generator does with `i`, in the state `p` before it, what the proof says of it.
    pub(super) fn fits(&self, p: &St, i: &Instr) -> Res<()> {
        match i {
            Instr::Vdecl(x, t, e) => match e {
                Expr::Ctor(c, _) if self.frame.contains_key(x) && !crate::jit::fits_frame(c) => {
                    Err(format!("x_{x} has no place in the frame"))
                }
                Expr::Ctor(c, ys) if c.is_ref() => whole(c, ys),
                Expr::Reuse(_, c, _, ys) => whole(c, ys),
                Expr::Proj(i, x) => has(p, *x, Layout::objects, word(*i)),
                Expr::UProj(i, x) => has(p, *x, Layout::words, word(*i)),
                Expr::SProj(n, o, x) => has(p, *x, Layout::bytes, number(*n, *o, t)),
                Expr::Unbox(x) if is_heap_boxed_scalar_ty(t) => {
                    has(p, *x, Layout::bytes, number(0, 0, t))
                }
                // (a smaller number is in the variable itself)
                Expr::Unbox(x) => match p.var(*x)? {
                    Val::Ref(s) if !p.objs[s].immediate && p.objs[s].tag.is_some() => {
                        Err(format!("x_{x} is used as a number, and it is an object"))
                    }
                    _ => Ok(()),
                },
                // (what else a call is given, the types say: the function reads it, not this one)
                Expr::Fap(f, ys) => match self.element_of(f, ys) {
                    Some((_, x)) if object(p, x)?.tag.is_some() => {
                        Err(format!("an element of x_{x} is read, and it is no array"))
                    }
                    _ => Ok(()),
                },
                // (a number is a function that was erased)
                Expr::Ap(f, _) => match p.var(*f)? {
                    Val::Ref(s) if p.objs[s].tag.is_some_and(|k| k.1 != 0) => {
                        Err(format!("x_{f} is applied, and it is no closure"))
                    }
                    _ => Ok(()),
                },
                _ => Ok(()),
            },
            Instr::Set(x, i, _) => {
                written(p, *x)?;
                has(p, *x, Layout::objects, word(*i))
            }
            Instr::USet(x, i, _) => {
                written(p, *x)?;
                has(p, *x, Layout::words, word(*i))
            }
            Instr::SSet(x, n, o, _, t) => {
                written(p, *x)?;
                has(p, *x, Layout::bytes, number(*n, *o, t))
            }
            Instr::SetTag(x, k) if CtorInfo::is_tag(*k) => written(p, *x),
            Instr::SetTag(x, _) => Err(format!("x_{x} is given a tag that no object has")),
            // (counted without a test for a number)
            Instr::Inc {
                x, check: false, ..
            }
            | Instr::Dec {
                x, check: false, ..
            } => object(p, *x).map(drop),
            // An object of the frame goes with it; the generator knows one by the variable, which has the object's place.
            Instr::Del(x) => match p.var(*x)? {
                Val::Ref(s) if p.objs[s].place != self.frame.get(x).copied() => Err(format!(
                    "x_{x} is freed, and its object is another variable's"
                )),
                Val::Ref(s) if p.objs[s].opened && !p.objs[s].is_object() => {
                    Err(format!("x_{x} is freed as a cell, and it may be a number"))
                }
                _ => Ok(()),
            },
            _ => Ok(()),
        }
    }

    /// Whether a case on `x`, a `t` as the case says, goes on where the value belongs: the generator tests no
    /// `object` for a number, and takes a `tagged` value for one.
    pub(super) fn fits_case(&self, p: &St, x: VarId, t: &IrType) -> Res<()> {
        let is = match p.var(x)? {
            Val::Ref(s) if p.objs[s].immediate => Some(&IrType::Tagged),
            Val::Ref(s) if p.objs[s].is_object() => Some(&IrType::Object),
            Val::Ref(_) => self.types.get(x),
            _ => Some(&IrType::Tagged),
        };
        // (the case knows from its alternatives what a variable of type `tobject` may not say)
        match (t, is) {
            (IrType::Object, Some(IrType::Tagged)) | (IrType::Tagged, Some(IrType::Object)) => {
                Err(format!("a case takes x_{x} for {t}, and it is not"))
            }
            _ => Ok(()),
        }
    }
}

/// The object that `x` holds; an error where that is known to be a number.
fn object(p: &St, x: VarId) -> Res<&Obj> {
    match p.var(x)? {
        Val::Ref(s) if !p.objs[s].immediate => Ok(&p.objs[s]),
        _ => Err(format!("x_{x} is used as an object, and it is a number")),
    }
}

/// Whether `x` may be changed: an object of the frame is only read, and what a promise says is held once may be a number
/// that no `case` has told apart from an object yet.
fn written(p: &St, x: VarId) -> Res<()> {
    let o = object(p, x)?;
    if o.in_frame() {
        return Err(format!("x_{x} is changed, and it is in the frame"));
    }
    match o.opened && !o.is_object() {
        true => Err(format!("x_{x} is changed, and it may be a number")),
        false => Ok(()),
    }
}

/// Whether the bytes `at` of the object that `x` holds are among its `fields`, if its constructor is known.
fn has(p: &St, x: VarId, fields: fn(Layout) -> Range<u64>, at: Range<u64>) -> Res<()> {
    let known = object(p, x)?.tag.map(|k| fields(Layout::of(k)));
    match known.is_none_or(|f| f.start <= at.start && at.end <= f.end) {
        true => Ok(()),
        false => Err(format!("x_{x} has no such field")),
    }
}

/// Whether an object of constructor `c` is given all its fields, and is one that there can be ([`CtorInfo::fits`]).
fn whole(c: &CtorInfo, ys: &[Arg]) -> Res<()> {
    if ys.len() != c.size as usize {
        return Err(format!("{} is given another number of fields", c.name));
    }
    match c.fits() {
        true => Ok(()),
        false => Err(format!("{} is larger than an object can be", c.name)),
    }
}

/// How many objects, `USize`s and other bytes a cell has.
#[derive(Clone, Copy)]
struct Layout {
    size: u64,
    usize: u64,
    ssize: u64,
}

impl Layout {
    /// What [`kind`] wrote. A closure's cell has no field that the IR reads.
    fn of((_, layout): Kind) -> Layout {
        let n = layout.saturating_sub(1);
        Layout {
            size: n >> 32,
            usize: (n >> 16) & 0xffff,
            ssize: n & 0xffff,
        }
    }

    /// Where its objects are, in bytes behind the header.
    fn objects(self) -> Range<u64> {
        0..8 * self.size
    }

    fn words(self) -> Range<u64> {
        8 * self.size..8 * (self.size + self.usize)
    }

    fn bytes(self) -> Range<u64> {
        let end = self.words().end;
        end..end + self.ssize
    }
}

/// Where the word `i` is.
fn word(i: u32) -> Range<u64> {
    let at = 8 * u64::from(i);
    at..at + 8
}

/// Where a number of type `t` is, `o` bytes behind `n` words.
fn number(n: u32, o: u32, t: &IrType) -> Range<u64> {
    let width = match t {
        IrType::UInt8 => 1,
        IrType::UInt16 => 2,
        IrType::UInt32 | IrType::Float32 => 4,
        _ => 8,
    };
    let at = 8 * u64::from(n) + u64::from(o);
    at..at + width
}
