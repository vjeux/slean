//! spec 015 FR92: the boxed version of a function, which takes its arguments and gives its result as
//! objects, each argument owned: what a closure over the function runs, and whoever has only objects to
//! call it with.
//!
//! Lean's compiler adds it to the module of a function `g` as a function named `g._boxed`
//! (`ExplicitBoxing.mkBoxedVersion`), and a program can declare a function of that name too. So slean looks
//! for none: it makes the boxed version from the function itself, and gives it a name that nothing else can
//! have ([`Name::boxed`]).

use crate::abi::LEAN_CLOSURE_MAX_ARGS;
use crate::code::{
    A, BodySource, Code, Ex, FxMap, FxSet, NO_NATIVE, Op, ParamInfo, Term, compile_body, name_of,
};
use crate::types::{
    Arg, Callable, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Param, Terminal, VarId,
};
use std::sync::Arc;

/// `ExplicitBoxing.requiresBoxedVersion`: whether a closure over `d` runs its boxed version, not `d` itself;
/// `is_extern`: whether `d` is an `extern`.
fn has_boxed_version(d: &impl Callable, is_extern: bool) -> bool {
    let ps = d.params();
    let not_an_object = |p: &Param| p.ty.is_scalar() || p.borrow || p.ty == IrType::Void;
    !ps.is_empty() && (d.result_type().is_scalar() || ps.iter().any(not_an_object) || is_extern)
        || ps.len() > LEAN_CLOSURE_MAX_ARGS
}

/// The type of the object that holds a value of type `ty` (`ImpureType.boxed`).
fn boxed_type(ty: &IrType) -> IrType {
    match ty {
        IrType::Object | IrType::Float | IrType::Float32 | IrType::UInt64 => IrType::Object,
        IrType::Void | IrType::Tagged | IrType::UInt8 | IrType::UInt16 => IrType::Tagged,
        _ => IrType::TObject,
    }
}

/// The boxed version of `d`: `None` where a closure over `d` runs `d` itself.
pub fn boxed_version(d: &impl Callable) -> Option<Decl> {
    boxed_version_of(d, d.ext().is_some())
}

/// [`boxed_version`] of `d`, which is an `extern` where `is_extern` says so.
fn boxed_version_of(d: &impl Callable, is_extern: bool) -> Option<Decl> {
    if !has_boxed_version(d, is_extern) {
        return None;
    }
    let ps = d.params();
    let n = ps.len() as u32;
    let mut next = n;
    let mut fresh = || {
        next += 1;
        next
    };
    let mut params = Vec::new();
    let mut instrs = Vec::new();
    let mut args = Vec::new();
    let mut left = Vec::new();
    for (p, x) in ps.iter().zip(1..) {
        let ty = boxed_type(&p.ty);
        let dec = |x| Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        params.push(Param {
            x,
            borrow: false,
            ty,
        });
        if p.ty.is_scalar() {
            let value = fresh();
            instrs.push(Instr::Vdecl(value, p.ty.clone(), Expr::Unbox(x)));
            instrs.push(dec(x));
            args.push(Arg::Var(value));
        } else {
            args.push(Arg::Var(x));
            // (what `d` only borrows is left with this one)
            left.extend((p.borrow && p.ty.is_obj()).then(|| dec(x)));
        }
    }
    let ty = d.result_type();
    let mut result = fresh();
    let call = Expr::Fap(d.name().clone(), args);
    instrs.push(Instr::Vdecl(result, ty.clone(), call));
    instrs.append(&mut left);
    if ty.is_scalar() {
        let object = fresh();
        instrs.push(Instr::Vdecl(
            object,
            boxed_type(ty),
            Expr::Box(ty.clone(), result),
        ));
        result = object;
    }
    Some(Decl::Fdecl {
        name: d.name().boxed(),
        params,
        ty: boxed_type(ty),
        body: FnBody {
            instrs,
            term: Terminal::Ret(Arg::Var(result)),
        },
        info: DeclInfo {
            max_var: next,
            ..Default::default()
        },
    })
}

/// spec 015 FR92: the variables that `d` sets to the result of a call of a function named `g._boxed` that passes
/// it objects alone and gets one. The function is one that a program declares, but Lean's compiler looks its
/// signature up by its name, and may have found that of the boxed version of a function `g`: it made a call of
/// that one then.
pub fn called_as_boxed(d: &Decl) -> FxSet<VarId> {
    fn each<'a>(b: &'a FnBody, f: &mut impl FnMut(VarId, &'a IrType, Option<&'a Expr>)) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, e) => f(*x, t, Some(e)),
                Instr::Jdecl(_, xs, b) => {
                    xs.iter().for_each(|p| f(p.x, &p.ty, None));
                    each(b, f);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| each(a.body(), f));
        }
    }
    let Decl::Fdecl { params, body, .. } = d else {
        return FxSet::default();
    };
    let mut calls = Vec::new();
    each(body, &mut |x, t, e| {
        if let Some(Expr::Fap(f, ys)) = e
            && f.last_str() == Some("_boxed")
            && !t.is_scalar()
        {
            calls.push((x, ys));
        }
    });
    if calls.is_empty() {
        return FxSet::default();
    }
    let mut numbers: FxSet<VarId> = (params.iter())
        .filter(|p| p.ty.is_scalar())
        .map(|p| p.x)
        .collect();
    each(body, &mut |x, t, _| {
        numbers.extend(t.is_scalar().then_some(x));
    });
    let is_object = |a: &Arg| !matches!(a, Arg::Var(x) if numbers.contains(x));
    let calls = calls.into_iter().filter(|(_, ys)| ys.iter().all(is_object));
    calls.map(|(x, _)| x).collect()
}

impl Code {
    /// The boxed version of this function, which slean makes once; `None` where a closure over the function
    /// runs it as it is.
    pub fn boxed(&self) -> Option<Arc<Code>> {
        self.boxed.get_or_init(|| self.make_boxed()).clone()
    }

    fn make_boxed(&self) -> Option<Arc<Code>> {
        let params = (self.params.iter().zip(1..)).map(|(p, x)| Param {
            x,
            borrow: p.borrow,
            ty: match p.void {
                true => IrType::Void,
                false => p.ty.ir_type(),
            },
        });
        let of = Decl::Extern {
            name: self.name.clone(),
            params: params.collect(),
            ty: self.ret.ir_type(),
            ext: Vec::new(),
        };
        let d = boxed_version_of(&of, self.is_extern)?;
        let (scope, d, function) = (self.scope, Arc::new(d), self.source.clone());
        let body = d.clone();
        let source: BodySource = Arc::new(move || {
            // (what the function's code holds, this one's needs too: the object at its `origin`)
            let _ = &function;
            compile_body(&body, scope)
        });
        let (name, ty) = (d.name().clone(), d.result_type());
        let made = Code::lazy(
            name,
            d.params(),
            ty,
            None,
            false,
            false,
            self.origin,
            scope,
            source,
        );
        let mut made = made.unwrap_or_else(|e| crate::interp::throw(e));
        made.world = self.world;
        made.library = self.library;
        // (the symbol that it would have is the other function's of its name, and compiled code goes by names)
        made.native = std::sync::atomic::AtomicU64::new(NO_NATIVE);
        let _ = made.jit.set(None);
        Some(Arc::new(made))
    }

    /// [`Code::is_boxed_version_of`] of the function `of` that this one's name says, asked once.
    pub fn is_the_boxed_version_of(&self, of: &Code) -> bool {
        *self.boxes.get_or_init(|| self.is_boxed_version_of(of))
    }

    /// Whether this function does what the boxed version of `of` does: it gives `of` its own arguments, in their
    /// order and each unboxed where `of` takes a number, and returns the result.
    pub fn is_boxed_version_of(&self, of: &Code) -> bool {
        /// What a slot holds.
        #[derive(Clone, Copy, PartialEq)]
        enum Is {
            Param(usize),
            Number(usize),
            Result,
            Object,
        }
        let owned = |p: &ParamInfo| !p.borrow && !p.ty.is_scalar();
        if self.params.len() != of.params.len()
            || !self.params.iter().all(owned)
            || self.ret.is_scalar()
        {
            return false;
        }
        let Some(body) = self.body() else {
            return false;
        };
        let mut is: FxMap<u32, Is> = (0..self.params.len())
            .map(|i| (i as u32, Is::Param(i)))
            .collect();
        // The parameters whose reference is given back.
        let mut left = vec![false; of.params.len()];
        let mut called = false;
        for op in &body.entry.ops {
            let holds = match op {
                Op::Let(_, ty, Ex::Unbox(y)) => match is.get(y) {
                    Some(&Is::Param(i)) if of.params[i].ty == *ty => Is::Number(i),
                    _ => return false,
                },
                Op::Let(_, ty, Ex::Fap(f, args) | Ex::FapBoxed(f, args)) => {
                    let fits = |(i, a): (usize, &A)| {
                        let wants = match of.params[i].ty.is_scalar() {
                            true => Is::Number(i),
                            false => Is::Param(i),
                        };
                        matches!(a, A::Slot(a) if is.get(a) == Some(&wants))
                    };
                    if called
                        || name_of(*f) != of.name
                        || *ty != of.ret
                        || args.len() != of.params.len()
                        || !args.iter().enumerate().all(fits)
                    {
                        return false;
                    }
                    called = true;
                    Is::Result
                }
                Op::Let(_, _, Ex::Box(ty, y)) => {
                    if is.get(y) != Some(&Is::Result) || *ty != of.ret {
                        return false;
                    }
                    Is::Object
                }
                Op::Dec(x, 1) => match is.get(x) {
                    Some(&Is::Param(i))
                        if !left[i] && (of.params[i].ty.is_scalar() || of.params[i].borrow) =>
                    {
                        left[i] = true;
                        continue;
                    }
                    _ => return false,
                },
                _ => return false,
            };
            let Op::Let(x, ..) = op else {
                return false;
            };
            is.insert(*x, holds);
        }
        let returned = match of.ret.is_scalar() {
            true => Is::Object,
            false => Is::Result,
        };
        matches!(&body.entry.term, Term::Ret(A::Slot(x)) if is.get(x) == Some(&returned))
    }
}
