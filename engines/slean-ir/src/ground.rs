//! spec 015 FR56: the constants of a module whose bodies build them from literals alone, as the objects that they are. Lean's C has most of
//! them as data (`Lean.Compiler.LCNF.SimpleGroundExpr`), and the object that slean makes of the module has them all so: nothing computes
//! them, and they are right before anything has run. Lean's compiler keeps in no file which they are, so it's worked out again here from
//! the module's code, and nowhere else; also which of them its C has ([`Ground::in_c`]).

use crate::code::{FnId, FxMap, FxSet, intern};
use crate::name::Name;
use crate::types::*;
use slean_base::name;
use slean_base::names::{ANONYMOUS_HASH, NameLit, Part, hash};
use std::sync::Arc;

/// What a constant is, or a field of an object.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    /// `lean_box` of this number.
    Tagged(u64),
    /// The object at this place of [`Grounds::objects`].
    Object(usize),
}

/// An object, laid out as `lean.h` has it. It refers only to objects before it.
#[derive(Debug, PartialEq)]
pub enum Object {
    /// A constructor: its object fields, and the bytes behind them, of its `USize`s and then its other scalars.
    Ctor {
        tag: u8,
        fields: Vec<Value>,
        scalars: Vec<u8>,
    },
    Str(String),
    /// The function `of`, with its first arguments.
    Closure {
        of: Name,
        fixed: Vec<Value>,
    },
    Array(Vec<Value>),
    Bytes(Vec<u8>),
}

/// A constant that is made of literals.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ground {
    pub value: Value,
    /// Whether Lean's C has it as data, too (`compileToSimpleGroundExpr`). It computes the others as the module is initialized: a small
    /// number by itself, say, and one that reads another module's constant.
    pub in_c: bool,
}

/// What says what a module's code is.
pub trait Code {
    /// The constant `c`, where it's one of the module's and no initializer sets it. (Of another module's constant only the type is known:
    /// that module's file can be another one when the program is linked. The modules of slean's own library are one build, so there it's any
    /// of theirs, spec 035 FR50.)
    fn constant(&mut self, c: &Name) -> Option<Arc<Decl>>;
    /// Whether the function `f` can be a closure's.
    fn closes(&mut self, f: &Name) -> bool;
    /// Whether the function `f` is the one that Lean's library has by that name.
    fn is_leans(&mut self, f: &Name) -> bool;
}

/// The constants of one module that were asked for, and their objects, each with the constant that it was made for.
#[derive(Default)]
pub struct Grounds {
    pub objects: Vec<(Name, Object)>,
    known: FxMap<FnId, Option<Ground>>,
}

/// What a variable of a constant's body holds.
enum Held {
    Value(Value),
    /// The value of another constant.
    Constant(Ground),
    /// A scalar, by its bits.
    Raw(u64),
    /// An array while its elements are pushed, and for how many more it has been given room.
    Building(Vec<Value>, u64),
}

/// The value of what's held as an object.
fn value(h: &Held) -> Option<Value> {
    match h {
        Held::Value(v) | Held::Constant(Ground { value: v, .. }) => Some(*v),
        Held::Raw(_) | Held::Building(..) => None,
    }
}

/// The place of the object that `v` is.
fn object(v: Value) -> Option<usize> {
    match v {
        Value::Object(o) => Some(o),
        Value::Tagged(_) => None,
    }
}

/// The bytes of a number of type `t`. A float has none here: its literal isn't its bits.
fn width(t: &IrType) -> Option<usize> {
    match t {
        IrType::UInt8 => Some(1),
        IrType::UInt16 => Some(2),
        IrType::UInt32 => Some(4),
        IrType::UInt64 | IrType::USize => Some(8),
        _ => None,
    }
}

impl Grounds {
    /// What the constant `c` is, if its body builds it from literals.
    pub fn of(&mut self, c: &Name, code: &mut dyn Code) -> Option<Ground> {
        // (a long list's literal is thousands of constants, one behind the other: no recursion)
        let mut waiting = vec![c.clone()];
        let mut asked: FxSet<FnId> = FxSet::default();
        while let Some(c) = waiting.last().cloned() {
            let id = intern(&c);
            if self.known.contains_key(&id) {
                waiting.pop();
                continue;
            }
            let d = code.constant(&c);
            let body = d.as_deref().and_then(|d| match d {
                Decl::Fdecl {
                    params, ty, body, ..
                } if params.is_empty() && !ty.is_scalar() => Some((ty, body)),
                _ => None,
            });
            // (one that waits for itself isn't made of literals)
            if asked.insert(id)
                && let Some((_, b)) = body
            {
                let read = b.instrs.iter().filter_map(|i| match i {
                    Instr::Vdecl(_, _, Expr::Fap(f, args)) if args.is_empty() => Some(f),
                    _ => None,
                });
                let unknown = read.filter(|f| !self.known.contains_key(&intern(f)));
                let unknown: Vec<Name> = unknown.cloned().collect();
                if !unknown.is_empty() {
                    waiting.extend(unknown);
                    continue;
                }
            }
            let before = self.objects.len();
            let made = body.and_then(|(ty, b)| self.build(&c, ty, b, code));
            if made.is_none() {
                self.objects.truncate(before);
            }
            self.known.insert(id, made);
        }
        self.known.get(&intern(c)).copied().flatten()
    }

    /// The object `o`, made for the constant `c`.
    fn object(&mut self, c: &Name, o: Object) -> Value {
        self.objects.push((c.clone(), o));
        Value::Object(self.objects.len() - 1)
    }

    /// The constant `c` of type `ty`, whose body is `b`: the constants that this reads are known.
    fn build(&mut self, c: &Name, ty: &IrType, b: &FnBody, code: &mut dyn Code) -> Option<Ground> {
        let Terminal::Ret(Arg::Var(r)) = &b.term else {
            return None;
        };
        let own = self.objects.len();
        let mut vars: FxMap<VarId, Held> = FxMap::default();
        let mut in_c = matches!(ty, IrType::Object | IrType::TObject);
        for (at, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Vdecl(x, t, e) => {
                    let behind = (x == r).then(|| &b.instrs[at + 1..]);
                    in_c &= self.is_taken_in_c(t, e, behind, &vars);
                    let held = self.expr(c, t, e, &mut vars, code)?;
                    vars.insert(*x, held);
                }
                // (what's data isn't counted)
                Instr::Inc { x, persistent, .. } if vars.contains_key(x) => in_c &= persistent,
                Instr::USet(x, i, y) => self.set(own, &vars, *x, (*i, 0), *y, &IrType::USize)?,
                Instr::SSet(x, i, offset, y, t) => {
                    self.set(own, &vars, *x, (*i, *offset), *y, t)?;
                }
                _ => return None,
            }
        }
        let value = match vars.remove(r)? {
            // (one with room left has it for what's pushed to a copy of it: as data it would have none)
            Held::Building(all, 0) => self.object(c, Object::Array(all)),
            held => value(&held)?,
        };
        Some(Ground { value, in_c })
    }

    /// Whether `compileToSimpleGroundExpr` takes `e`, of type `t`, where it stands. `behind`: what's behind it in the body, if it is what
    /// this gives. (It's asked only of a body that builds its value from literals: what's said here is what Lean asks beside that.)
    fn is_taken_in_c(
        &self,
        t: &IrType,
        e: &Expr,
        behind: Option<&[Instr]>,
        vars: &FxMap<VarId, Held>,
    ) -> bool {
        // Lean goes by what stands right before the end.
        let last = match behind {
            Some([]) => true,
            Some([Instr::Inc { persistent, .. }]) => *persistent,
            _ => false,
        };
        let held = |a: &Arg| match a {
            Arg::Var(y) => vars.get(y),
            Arg::Erased => Some(&Held::Value(Value::Tagged(0))),
        };
        // An argument is a small number or a constant, and nothing else that the body has made.
        let is_arg = |a: &Arg| match held(a) {
            Some(Held::Constant(g)) => g.in_c,
            Some(Held::Value(Value::Tagged(_))) => true,
            _ => false,
        };
        // (a text is a constant of its own)
        let is_text = |a: &Arg| is_arg(a) && matches!(held(a), Some(Held::Constant(_)));
        let room = |a: &Arg| match held(a) {
            Some(Held::Building(_, room)) => Some(*room),
            Some(Held::Value(Value::Tagged(n))) => Some(*n),
            _ => None,
        };
        match e {
            Expr::Lit(LitVal::Str(_), _) => last,
            Expr::Lit(LitVal::Num(Nat::Small(n)), _) => {
                !last && (width(t).is_some() || *t == IrType::Tagged && *n < 1 << 31)
            }
            Expr::Ctor(ci, _) if !ci.is_ref() => !last,
            Expr::Ctor(ci, ys) => {
                let sets = |i: &Instr| matches!(i, Instr::USet(..) | Instr::SSet(..));
                let ends = match last {
                    true => ci.usize == 0 && ci.ssize == 0,
                    false => behind.is_some_and(|all| all.iter().all(sets)),
                };
                ends && ys.iter().all(is_arg)
            }
            Expr::Box(t, _) => match width(t) {
                Some(1 | 2) => !last,
                Some(8) => last,
                _ => false,
            },
            Expr::Pap(_, ys) => last && ys.iter().all(is_arg),
            Expr::Fap(c, ys) if ys.is_empty() => {
                let known = self.known.get(&intern(c)).copied().flatten();
                known.is_some_and(|g| g.in_c)
            }
            Expr::Fap(f, ys) => match (Builds::of(f, ys.len()), &ys[..]) {
                (Some(Builds::Room), [_, size]) => !last || room(size) == Some(0),
                (Some(Builds::Push), [_, array, element]) => {
                    is_arg(element) && (!last || room(array) <= Some(1))
                }
                (Some(Builds::Bytes), [array]) => last && (is_arg(array) || room(array) == Some(0)),
                (Some(Builds::Number), _) => last && ys.iter().all(is_arg),
                (Some(Builds::Text), [before, text]) => last && is_arg(before) && is_text(text),
                (Some(Builds::Texts), _) => last && ys.iter().all(is_text),
                _ => false,
            },
            _ => false,
        }
    }

    /// Writes the number `y` of type `t` into the object `x`, one of this body's (they're those from `own` on): at the `i`th word behind
    /// its header, and `offset` bytes further on.
    fn set(
        &mut self,
        own: usize,
        vars: &FxMap<VarId, Held>,
        x: VarId,
        (i, offset): (u32, u32),
        y: VarId,
        t: &IrType,
    ) -> Option<()> {
        let (Held::Value(Value::Object(o)), Held::Raw(n)) = (vars.get(&x)?, vars.get(&y)?) else {
            return None;
        };
        let (
            _,
            Object::Ctor {
                fields, scalars, ..
            },
        ) = self.objects.get_mut(*o)?
        else {
            return None;
        };
        let words = (i as usize).checked_sub(fields.len())?;
        let (at, bytes) = (8 * words + offset as usize, width(t)?);
        let place = scalars.get_mut(at..at + bytes).filter(|_| *o >= own)?;
        place.copy_from_slice(&n.to_le_bytes()[..bytes]);
        Some(())
    }

    /// What `e`, of type `t`, gives.
    fn expr(
        &mut self,
        c: &Name,
        t: &IrType,
        e: &Expr,
        vars: &mut FxMap<VarId, Held>,
        code: &mut dyn Code,
    ) -> Option<Held> {
        let args = |all: &[Arg]| {
            let arg = |a: &Arg| match a {
                Arg::Erased => Some(Value::Tagged(0)),
                Arg::Var(y) => value(vars.get(y)?),
            };
            all.iter().map(arg).collect::<Option<Vec<_>>>()
        };
        let tagged = |n: u64| {
            let fits = n <= crate::abi::LEAN_MAX_SMALL_NAT as u64;
            fits.then_some(Held::Value(Value::Tagged(n)))
        };
        let made = match e {
            Expr::Ctor(ci, _) if !ci.is_ref() => return tagged(ci.cidx.into()),
            Expr::Ctor(ci, ys) => {
                let fields = args(ys)?;
                let scalars = 8 * ci.usize as usize + (ci.ssize as usize).next_multiple_of(8);
                if !ci.fits() || fields.len() != ci.size as usize {
                    return None;
                }
                Object::Ctor {
                    tag: ci.cidx as u8,
                    fields,
                    scalars: vec![0; scalars],
                }
            }
            Expr::Lit(LitVal::Str(s), _) => Object::Str(s.clone()),
            Expr::Lit(LitVal::Num(Nat::Small(n)), _) => {
                return match width(t) {
                    // (the bits that the type has)
                    Some(bytes) => Some(Held::Raw(n & (u64::MAX >> (64 - 8 * bytes)))),
                    None if t.is_scalar() => None,
                    None => tagged(*n),
                };
            }
            Expr::Box(t, y) => {
                let Held::Raw(n) = *vars.get(y)? else {
                    return None;
                };
                if width(t)? < 8 {
                    return tagged(n);
                }
                Object::Ctor {
                    tag: 0,
                    fields: Vec::new(),
                    scalars: n.to_le_bytes().to_vec(),
                }
            }
            Expr::Pap(f, ys) => {
                let (of, fixed) = (f.clone(), args(ys)?);
                if !code.closes(f) {
                    return None;
                }
                Object::Closure { of, fixed }
            }
            Expr::Fap(f, ys) if ys.is_empty() => {
                let known = self.known.get(&intern(f)).copied().flatten();
                return known.map(Held::Constant);
            }
            Expr::Fap(f, ys) => return self.call(c, f, ys, vars, code),
            _ => return None,
        };
        Some(Held::Value(self.object(c, made)))
    }

    /// What the function `f` gives of `ys`, if it's one that literals are built with.
    fn call(
        &mut self,
        c: &Name,
        f: &Name,
        ys: &[Arg],
        vars: &mut FxMap<VarId, Held>,
        code: &mut dyn Code,
    ) -> Option<Held> {
        let builds = Builds::of(f, ys.len()).filter(|_| code.is_leans(f))?;
        let var = |a: &Arg| match a {
            Arg::Var(y) => Some(*y),
            Arg::Erased => None,
        };
        let known = |a: &Arg| value(vars.get(&var(a)?)?);
        // (a name's beginning, and the texts behind it)
        let (mut name, texts) = match (builds, ys) {
            (Builds::Room, [_, room]) => {
                let Value::Tagged(room) = known(room)? else {
                    return None;
                };
                return Some(Held::Building(Vec::new(), room));
            }
            (Builds::Push, [_, array, element]) => {
                let element = known(element)?;
                // (the array is used up)
                let Held::Building(mut all, room) = vars.remove(&var(array)?)? else {
                    return None;
                };
                all.push(element);
                return Some(Held::Building(all, room.saturating_sub(1)));
            }
            (Builds::Bytes, [array]) => {
                let all = match vars.get(&var(array)?)? {
                    Held::Building(all, 0) => all,
                    held => match &self.objects[object(value(held)?)?].1 {
                        Object::Array(all) => all,
                        _ => return None,
                    },
                };
                let byte = |v: &Value| match v {
                    Value::Tagged(n) => u8::try_from(*n).ok(),
                    Value::Object(_) => None,
                };
                let bytes = all.iter().map(byte).collect::<Option<Vec<_>>>()?;
                return Some(Held::Value(self.object(c, Object::Bytes(bytes))));
            }
            (Builds::Number, [before, number]) => {
                let (before, number) = (known(before)?, known(number)?);
                let Value::Tagged(n) = number else {
                    return None;
                };
                let with = hash(self.name_hash(before)?, Part::Num(n));
                return Some(Held::Value(self.name(c, 2, [before, number], with)));
            }
            (Builds::Text, [before, text]) => (known(before)?, std::slice::from_ref(text)),
            (Builds::Texts, texts) => (Value::Tagged(0), texts),
            _ => return None,
        };
        for text in texts {
            let text = known(text)?;
            let Object::Str(s) = &self.objects[object(text)?].1 else {
                return None;
            };
            let with = hash(self.name_hash(name)?, Part::Str(s));
            name = self.name(c, 1, [name, text], with);
        }
        Some(Held::Value(name))
    }

    /// The object of a `Lean.Name`, which holds its hash.
    fn name(&mut self, c: &Name, tag: u8, fields: [Value; 2], hash: u64) -> Value {
        let made = Object::Ctor {
            tag,
            fields: fields.to_vec(),
            scalars: hash.to_le_bytes().to_vec(),
        };
        self.object(c, made)
    }

    /// `Name.hash` of the name that `v` is.
    fn name_hash(&self, v: Value) -> Option<u64> {
        let Some(o) = object(v) else {
            return (v == Value::Tagged(0)).then_some(ANONYMOUS_HASH);
        };
        match &self.objects[o].1 {
            Object::Ctor { scalars, .. } => Some(u64::from_le_bytes(scalars[..].try_into().ok()?)),
            _ => None,
        }
    }
}

/// The functions of Lean's library that literals are built with.
#[derive(Clone, Copy)]
enum Builds {
    /// `Array.mkEmpty`: an array with room for so many.
    Room,
    /// `Array.push`
    Push,
    /// `ByteArray.mk`
    Bytes,
    /// `Lean.Name.num`, which holds the name's hash.
    Number,
    /// `Lean.Name.str`, which holds the name's hash.
    Text,
    /// `Lean.Name.mkStr1` to `mkStr8`: a name of so many texts.
    Texts,
}

impl Builds {
    /// What `f` is with `n` arguments.
    fn of(f: &Name, n: usize) -> Option<Builds> {
        const TEXTS: [NameLit; 8] = [
            name!("Lean.Name.mkStr1"),
            name!("Lean.Name.mkStr2"),
            name!("Lean.Name.mkStr3"),
            name!("Lean.Name.mkStr4"),
            name!("Lean.Name.mkStr5"),
            name!("Lean.Name.mkStr6"),
            name!("Lean.Name.mkStr7"),
            name!("Lean.Name.mkStr8"),
        ];
        let is = |n: NameLit| n.is(f.parts());
        let of = [
            (name!("Array.mkEmpty"), Builds::Room),
            (name!("Array.emptyWithCapacity"), Builds::Room),
            (name!("Array.push"), Builds::Push),
            (name!("ByteArray.mk"), Builds::Bytes),
            (name!("Lean.Name.num._override"), Builds::Number),
            (name!("Lean.Name.str._override"), Builds::Text),
        ];
        let texts = TEXTS.get(n.wrapping_sub(1)).filter(|name| is(**name));
        let one = of.into_iter().find(|(name, _)| is(*name));
        one.map(|(_, builds)| builds)
            .or(texts.map(|_| Builds::Texts))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module's code, by name; every function of Lean's library is there, and can be a closure's.
    #[derive(Default)]
    struct Module(FxMap<FnId, Arc<Decl>>);

    impl Code for Module {
        fn constant(&mut self, c: &Name) -> Option<Arc<Decl>> {
            self.0.get(&intern(c)).cloned()
        }
        fn closes(&mut self, f: &Name) -> bool {
            f.last_str() != Some("inline")
        }
        fn is_leans(&mut self, f: &Name) -> bool {
            f.last_str() != Some("mkStr2")
        }
    }

    fn name(n: &str) -> Name {
        Name::from_dotted(n)
    }

    fn text(s: &str) -> Expr {
        Expr::Lit(LitVal::Str(s.into()), LitObj(0))
    }

    fn number(n: u64) -> Expr {
        Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj(0))
    }

    /// `f x₁ … xₙ`, where 0 is an erased argument.
    fn call(f: &str, xs: &[VarId]) -> Expr {
        Expr::Fap(name(f), args(xs))
    }

    fn args(xs: &[VarId]) -> Vec<Arg> {
        let arg = |x: &VarId| match x {
            0 => Arg::Erased,
            x => Arg::Var(*x),
        };
        xs.iter().map(arg).collect()
    }

    fn ctor(cidx: u32, objects: &[VarId], usize: u32, ssize: u32) -> Expr {
        let info = CtorInfo {
            name: name("C"),
            cidx,
            size: objects.len() as u32,
            usize,
            ssize,
        };
        Expr::Ctor(info, args(objects))
    }

    fn value_of(g: &mut Grounds, c: &str, m: &mut Module) -> Option<Value> {
        g.of(&name(c), m).map(|g| g.value)
    }

    impl Module {
        /// The constant `c`, whose body binds 1, 2, … to `lets`, does `rest`, and gives the last of them.
        fn with(mut self, c: &str, lets: Vec<(IrType, Expr)>, rest: Vec<Instr>) -> Module {
            let last = lets.len() as VarId;
            let bind = |(i, (t, e))| Instr::Vdecl(i as VarId + 1, t, e);
            let instrs = lets.into_iter().enumerate().map(bind).chain(rest);
            let d = Decl::Fdecl {
                name: name(c),
                params: Vec::new(),
                ty: IrType::Object,
                body: FnBody {
                    instrs: instrs.collect(),
                    term: Terminal::Ret(Arg::Var(last)),
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 0,
                    max_var: last,
                },
            };
            self.0.insert(intern(&name(c)), Arc::new(d));
            self
        }

        /// A constant whose variables are all objects.
        fn has(self, c: &str, lets: Vec<Expr>) -> Module {
            let lets = lets.into_iter().map(|e| (IrType::Object, e));
            self.with(c, lets.collect(), Vec::new())
        }
    }

    /// spec 015 FR56: each kind of object, as `lean.h` lays it out.
    #[test]
    fn what_literals_build_is_known() {
        let mut m = Module::default()
            .has("a", vec![text("a")])
            .has("b", vec![text("b")])
            .has(
                "list",
                vec![
                    ctor(0, &[], 0, 0),
                    call("a", &[]),
                    ctor(1, &[2, 1, 0], 0, 0),
                ],
            )
            .has(
                "array",
                vec![
                    number(2),
                    call("Array.mkEmpty", &[0, 1]),
                    call("Array.push", &[0, 2, 1]),
                    call("a", &[]),
                    call("Array.push", &[0, 3, 4]),
                ],
            )
            .has(
                "empty",
                vec![number(0), call("Array.emptyWithCapacity", &[0, 1])],
            )
            .has(
                "closure",
                vec![
                    call("a", &[]),
                    number(3),
                    Expr::Pap(name("f"), args(&[1, 0, 2])),
                ],
            )
            .with(
                "bytes",
                vec![
                    (IrType::Tagged, number(2)),
                    (IrType::Object, call("Array.mkEmpty", &[0, 1])),
                    (IrType::UInt8, number(255)),
                    (IrType::Tagged, Expr::Box(IrType::UInt8, 3)),
                    (IrType::Object, call("Array.push", &[0, 2, 4])),
                    (IrType::UInt8, number(0)),
                    (IrType::Tagged, Expr::Box(IrType::UInt8, 6)),
                    (IrType::Object, call("Array.push", &[0, 5, 7])),
                    (IrType::Object, call("ByteArray.mk", &[8])),
                ],
                Vec::new(),
            )
            .with(
                "boxed",
                vec![
                    (IrType::UInt64, number(u64::MAX)),
                    (IrType::Object, Expr::Box(IrType::UInt64, 1)),
                ],
                Vec::new(),
            );
        let mut g = Grounds::default();
        let mut of = |c: &str| {
            let v = g.of(&name(c), &mut m).unwrap();
            let Value::Object(o) = v.value else {
                panic!("{c}: {v:?}")
            };
            format!("{o} {:?}", g.objects[o].1)
        };
        let text = |s: &str| Object::Str(s.into());
        let is = |o: usize, what: Object| format!("{o} {what:?}");
        assert_eq!(of("a"), is(0, text("a")));
        let fields = vec![Value::Object(0), Value::Tagged(0), Value::Tagged(0)];
        let scalars = Vec::new();
        assert_eq!(
            of("list"),
            is(
                1,
                Object::Ctor {
                    tag: 1,
                    fields,
                    scalars
                }
            )
        );
        assert_eq!(
            of("array"),
            is(2, Object::Array(vec![Value::Tagged(2), Value::Object(0)]))
        );
        assert_eq!(of("empty"), is(3, Object::Array(Vec::new())));
        let fixed = vec![Value::Object(0), Value::Tagged(0), Value::Tagged(3)];
        assert_eq!(
            of("closure"),
            is(
                4,
                Object::Closure {
                    of: name("f"),
                    fixed
                }
            )
        );
        assert_eq!(of("bytes"), is(5, Object::Bytes(vec![255, 0])));
        let (fields, scalars) = (Vec::new(), vec![255; 8]);
        assert_eq!(
            of("boxed"),
            is(
                6,
                Object::Ctor {
                    tag: 0,
                    fields,
                    scalars
                }
            )
        );
        assert_eq!(g.objects[0].0, name("a"));
    }

    /// spec 015 FR56: a constructor's numbers are where the code writes them: `USize`s behind the objects, the others behind those, and up
    /// to eight bytes more so that the object's size is a word's.
    #[test]
    fn numbers_beside_objects_are_where_the_code_writes_them() {
        let lets = || {
            vec![
                (IrType::Object, call("a", &[])),
                (IrType::USize, number(0x0102)),
                (IrType::UInt32, number(0x0304_0506)),
                (IrType::UInt8, number(1)),
                (IrType::Object, ctor(2, &[1], 1, 5)),
            ]
        };
        let writes = vec![
            Instr::USet(5, 1, 2),
            Instr::SSet(5, 2, 0, 3, IrType::UInt32),
            Instr::SSet(5, 2, 4, 4, IrType::UInt8),
        ];
        let mut m = Module::default()
            .has("a", vec![text("a")])
            .with("c", lets(), writes)
            .with(
                "beyond",
                lets(),
                vec![Instr::SSet(5, 2, 8, 4, IrType::UInt8)],
            )
            .with(
                "before",
                lets(),
                vec![Instr::SSet(5, 0, 0, 4, IrType::UInt8)],
            )
            .with(
                "other",
                lets(),
                vec![Instr::SSet(1, 0, 0, 4, IrType::UInt8)],
            );
        let mut g = Grounds::default();
        assert_eq!(value_of(&mut g, "c", &mut m), Some(Value::Object(1)));
        let made = Object::Ctor {
            tag: 2,
            fields: vec![Value::Object(0)],
            scalars: vec![2, 1, 0, 0, 0, 0, 0, 0, 6, 5, 4, 3, 1, 0, 0, 0],
        };
        assert_eq!(g.objects[1].1, made);
        for c in ["beyond", "before", "other"] {
            assert_eq!(g.of(&name(c), &mut m), None, "{c}");
        }
        assert_eq!(g.objects.len(), 2);
    }

    /// spec 015 FR56: a name holds its hash, `Lean.Name.hash`'s, however it's put together.
    #[test]
    fn a_name_holds_its_hash() {
        let mut m = Module::default()
            .has("a", vec![text("a")])
            .has("b", vec![text("b")])
            .has(
                "ab",
                vec![
                    call("a", &[]),
                    call("b", &[]),
                    call("Lean.Name.mkStr3", &[1, 2, 1]),
                ],
            )
            .has(
                "num",
                vec![
                    call("ab", &[]),
                    number(7),
                    call("Lean.Name.num._override", &[1, 2]),
                ],
            )
            .has(
                "str",
                vec![
                    call("num", &[]),
                    call("b", &[]),
                    call("Lean.Name.str._override", &[1, 2]),
                ],
            )
            .has(
                "theirs",
                vec![
                    call("a", &[]),
                    call("b", &[]),
                    call("Lean.Name.mkStr2", &[1, 2]),
                ],
            )
            .has(
                "no",
                vec![
                    call("a", &[]),
                    call("b", &[]),
                    call("Lean.Name.str._override", &[1, 2]),
                ],
            );
        let mut g = Grounds::default();
        let Some(Value::Object(last)) = value_of(&mut g, "str", &mut m) else {
            panic!("a name");
        };
        let hash_of = |v: Value| g.name_hash(v);
        let parts = [
            Part::Str("a"),
            Part::Str("b"),
            Part::Str("a"),
            Part::Num(7),
            Part::Str("b"),
        ];
        let whole = parts.into_iter().fold(ANONYMOUS_HASH, hash);
        assert_eq!(hash_of(Value::Object(last)), Some(whole));
        // (what `Lean.Name.hash` says of `a.b.a.7.b`)
        assert_eq!(whole, 9276715839919895560);
        // (another's `mkStr2`, and a text where a name is asked for)
        assert_eq!(g.of(&name("theirs"), &mut m), None);
        assert_eq!(g.of(&name("no"), &mut m), None);
    }

    /// spec 015 FR56: what isn't made of literals alone, or only the code that runs can make it.
    #[test]
    fn what_is_computed_is_none() {
        let mut m = Module::default()
            .has("a", vec![text("a")])
            .has("called", vec![number(1), call("Nat.succ", &[1])])
            .has("of_another", vec![call("Other.c", &[])])
            .has("itself", vec![call("itself", &[])])
            .has("one", vec![call("two", &[])])
            .has("two", vec![call("one", &[])])
            .has(
                "behind",
                vec![call("a", &[]), call("called", &[]), ctor(1, &[1, 2], 0, 0)],
            )
            .has(
                "room",
                vec![
                    number(2),
                    call("Array.mkEmpty", &[0, 1]),
                    call("Array.push", &[0, 2, 1]),
                ],
            )
            .has("inline", vec![Expr::Pap(name("f.inline"), Vec::new())])
            .has("large", vec![number(u64::MAX)])
            .has("wide", vec![Expr::Box(IrType::Float, 1)])
            .with(
                "float",
                vec![
                    (IrType::Float, number(1)),
                    (IrType::Object, Expr::Box(IrType::Float, 1)),
                ],
                Vec::new(),
            )
            .with("raw", vec![(IrType::UInt8, number(1))], Vec::new());
        let mut g = Grounds::default();
        for c in [
            "called",
            "of_another",
            "itself",
            "one",
            "two",
            "behind",
            "room",
            "inline",
            "large",
            "wide",
            "float",
            "raw",
            "unknown",
        ] {
            assert_eq!(g.of(&name(c), &mut m), None, "{c}");
        }
        // (one that waited for another's answer is asked anew by nobody)
        assert_eq!(value_of(&mut g, "a", &mut m), Some(Value::Object(0)));
    }

    /// spec 023 FR120: which constants that are made of literals Lean's C has as data: those that `compileToSimpleGroundExpr` takes, by what
    /// stands where in the body, and not only by what they are.
    #[test]
    fn leans_c_has_what_its_compiler_takes() {
        let inc = |persistent| Instr::Inc {
            x: 1,
            n: 1,
            check: true,
            persistent,
        };
        let object = |e| (IrType::Object, e);
        let mut m = Module::default()
            .has("a", vec![text("a")])
            .has("of_a", vec![call("a", &[])])
            .with("counted", vec![object(call("a", &[]))], vec![inc(true)])
            .with(
                "counted_otherwise",
                vec![object(call("a", &[]))],
                vec![inc(false)],
            )
            .with("small", vec![(IrType::Tagged, number(3))], Vec::new())
            .has("of_small", vec![call("small", &[])])
            .with(
                "empty_list",
                vec![(IrType::Tagged, ctor(0, &[], 0, 0))],
                Vec::new(),
            )
            .with(
                "list",
                vec![
                    (IrType::Tagged, number(3)),
                    (IrType::Tagged, ctor(0, &[], 0, 0)),
                    object(ctor(1, &[1, 2], 0, 0)),
                ],
                Vec::new(),
            )
            .with(
                "list_of_large",
                vec![
                    (IrType::Tagged, number(1 << 31)),
                    (IrType::Tagged, ctor(0, &[], 0, 0)),
                    object(ctor(1, &[1, 2], 0, 0)),
                ],
                Vec::new(),
            )
            .with(
                "nested",
                vec![object(text("b")), object(ctor(1, &[1, 1], 0, 0))],
                Vec::new(),
            )
            .with(
                "word",
                vec![
                    (IrType::UInt32, number(3)),
                    (IrType::Tagged, Expr::Box(IrType::UInt32, 1)),
                ],
                Vec::new(),
            )
            .with(
                "large_word",
                vec![
                    (IrType::UInt64, number(3)),
                    object(Expr::Box(IrType::UInt64, 1)),
                ],
                Vec::new(),
            )
            .with(
                "numbers",
                vec![
                    (IrType::UInt8, number(1)),
                    object(call("a", &[])),
                    object(ctor(0, &[2], 0, 1)),
                ],
                vec![Instr::SSet(3, 1, 0, 1, IrType::UInt8)],
            )
            .with(
                "numbers_unset",
                vec![object(call("a", &[])), object(ctor(0, &[1], 0, 1))],
                Vec::new(),
            )
            .has(
                "closure",
                vec![call("a", &[]), Expr::Pap(name("f"), args(&[1]))],
            )
            .has(
                "named",
                vec![call("a", &[]), call("Lean.Name.mkStr1", &[1])],
            )
            .has(
                "name_of_text",
                vec![text("a"), call("Lean.Name.mkStr1", &[1])],
            );
        let mut g = Grounds::default();
        let mut in_c = |c: &str| g.of(&name(c), &mut m).unwrap_or_else(|| panic!("{c}")).in_c;
        for c in [
            "a",
            "of_a",
            "counted",
            "list",
            "large_word",
            "numbers",
            "closure",
            "named",
        ] {
            assert!(in_c(c), "{c}");
        }
        for c in [
            "counted_otherwise",
            "small",
            "of_small",
            "empty_list",
            "list_of_large",
            "nested",
            "word",
            "numbers_unset",
            "name_of_text",
        ] {
            assert!(!in_c(c), "{c}");
        }
    }

    /// spec 015 FR56: a list's literal is one constant behind the other.
    #[test]
    fn a_long_list_takes_no_stack() {
        let n = 200_000;
        let mut m = Module::default().has("l0", vec![ctor(0, &[], 0, 0)]);
        for i in 1..n {
            m = m.has(
                &format!("l{i}"),
                vec![
                    number(i),
                    call(&format!("l{}", i - 1), &[]),
                    ctor(1, &[1, 2], 0, 0),
                ],
            );
        }
        let mut g = Grounds::default();
        let last = value_of(&mut g, &format!("l{}", n - 1), &mut m);
        assert_eq!(last, Some(Value::Object(n as usize - 2)));
    }
}
