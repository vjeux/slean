//! Lean's λRC intermediate representation, mirroring `src/Lean/Compiler/IR/Basic.lean` (Lean
//! v4.37.0).
//!
//! Function bodies are stored flattened (`FnBody::flatten` in Lean): a run of non-terminal
//! instructions followed by one terminal, so long bodies need no deep recursion.

use crate::c_fn::CFn;
use crate::code::FxSet;
use crate::name::Name;
use std::sync::Arc;

/// Variable index (`VarId.idx`). Lean numbers variables from 1.
pub type VarId = u32;
/// Join point index (`JoinPointId.idx`). Lean numbers join points from 1.
pub type JoinPointId = u32;

/// `IRType`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum IrType {
    Float,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct(Option<Name>, Vec<IrType>),
    Union(Name, Vec<IrType>),
    Tagged,
    Void,
}

impl IrType {
    /// `IRType.isScalar`: an unboxed number.
    pub fn is_scalar(&self) -> bool {
        matches!(
            self,
            IrType::Float
                | IrType::Float32
                | IrType::UInt8
                | IrType::UInt16
                | IrType::UInt32
                | IrType::UInt64
                | IrType::USize
        )
    }

    /// `IRType.isObj`.
    pub fn is_obj(&self) -> bool {
        matches!(
            self,
            IrType::Object | IrType::Tagged | IrType::TObject | IrType::Void
        )
    }
}

/// `Arg`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Arg {
    Var(VarId),
    Erased,
}

/// An arbitrary-precision natural number (`Nat` literals and indices).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Nat {
    Small(u64),
    /// Little-endian 64-bit limbs, no trailing zero limb, value at least 2^64.
    Big(Vec<u64>),
}

impl Nat {
    pub fn from_limbs(mut limbs: Vec<u64>) -> Nat {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        match limbs.len() {
            0 => Nat::Small(0),
            1 => Nat::Small(limbs[0]),
            _ => Nat::Big(limbs),
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Nat::Small(n) => Some(*n),
            Nat::Big(_) => None,
        }
    }

    /// Decimal digits.
    pub fn to_decimal(&self) -> String {
        match self {
            Nat::Small(n) => n.to_string(),
            Nat::Big(limbs) => slean_base::mag::to_decimal(limbs),
        }
    }
}

impl std::fmt::Display for Nat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_decimal())
    }
}

/// The address of the Lean object holding a literal's value (a `String`, or a big `Nat`) in a
/// `Decl` object of the running process, or 0 (IR files, small numbers). Lean's C++ interpreter
/// returns the IR's own literal objects, and Lean code compares objects by address (`ptrEq`), so
/// an interpreter matching its allocations must return the same objects. Where the value lives is
/// not part of the IR: all `LitObj`s compare equal.
#[derive(Clone, Copy, Debug, Default)]
pub struct LitObj(pub usize);

impl PartialEq for LitObj {
    fn eq(&self, _: &LitObj) -> bool {
        true
    }
}

impl Eq for LitObj {}

impl std::hash::Hash for LitObj {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// `LitVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum LitVal {
    Num(Nat),
    Str(String),
}

/// `CtorInfo`: constructor name, tag, number of object fields, of `usize` fields, and the byte
/// size of the other scalar fields.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CtorInfo {
    pub name: Name,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

impl CtorInfo {
    /// `CtorInfo.isRef`: allocated on the heap rather than represented by a tagged scalar.
    pub fn is_ref(&self) -> bool {
        self.size > 0 || self.usize > 0 || self.ssize > 0
    }

    /// Whether a constructor's object can have the tag `tag`: the highest say other kinds of objects.
    pub fn is_tag(tag: u32) -> bool {
        tag <= crate::abi::LeanMaxCtorTag.into()
    }

    /// spec 003 FR29: whether an object can be this constructor. Its header has 8 bits for the number of its fields and
    /// 8 for the tag, and the runtime says how many bytes of numbers it may have. (Lean's compiler refuses any other or
    /// makes several of it. But the check of Lean v4.33 and v4.34 lets 256 fields pass, and then the header says that
    /// there are none.)
    pub fn fits(&self) -> bool {
        let numbers = 8 * u64::from(self.usize) + u64::from(self.ssize);
        !self.is_ref()
            || Self::is_tag(self.cidx)
                && self.size <= u8::MAX.into()
                && numbers <= crate::abi::LEAN_MAX_CTOR_SCALARS_SIZE.into()
    }
}

/// What a `reuse` leaves in the cell as it is, since the new object has the same there (`Own.Left`). The ownership check
/// ([`crate::opt::own`]) asks whether it has.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Left {
    /// The cell is there for certain: nothing asks whether it is.
    pub cell: bool,
    /// Its header, with the tag. (Lean's IR says the opposite, `updtHeader`.)
    pub tag: bool,
    /// These of its fields, in their order.
    pub fields: Vec<u32>,
}

/// `Expr`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, VarId),
    Reuse(VarId, CtorInfo, Left, Vec<Arg>),
    Proj(u32, VarId),
    UProj(u32, VarId),
    SProj(u32, u32, VarId),
    Fap(Name, Vec<Arg>),
    Pap(Name, Vec<Arg>),
    Ap(VarId, Vec<Arg>),
    Box(IrType, VarId),
    Unbox(VarId),
    /// A literal, with the Lean object it was decoded from (see [`LitObj`]).
    Lit(LitVal, LitObj),
    IsShared(VarId),
}

/// `Param`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Param {
    pub x: VarId,
    pub borrow: bool,
    pub ty: IrType,
}

/// `Alt`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Alt {
    Ctor(CtorInfo, FnBody),
    Default(FnBody),
}

/// A constructor of an inductive type by its declaration: its place among those of its type, and how many those are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Constructor {
    pub cidx: u32,
    pub of: u32,
}

impl Constructor {
    /// Those of the type whose constructors are named `names`, in the order of its declaration.
    pub fn number(names: Vec<Name>) -> Vec<(Name, Constructor)> {
        let of = names.len() as u32;
        let numbered = (0..).zip(names);
        numbered
            .map(|(cidx, name)| (name, Constructor { cidx, of }))
            .collect()
    }
}

/// What the IR says a `case` is on, and what becomes there of a value that no alternative names.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CaseOf {
    /// How the value is held (`UInt8`, `obj`, `tobj`): not its type, which only its constructors name.
    pub ty: Name,
    /// spec 015 FR40: it takes the last alternative, as in Lean's C ([`Decl::as_in_c`]). It's an error elsewhere, as in
    /// Lean's interpreter.
    pub last: bool,
}

impl From<Name> for CaseOf {
    fn from(ty: Name) -> CaseOf {
        CaseOf { ty, last: false }
    }
}

impl Alt {
    pub fn body(&self) -> &FnBody {
        match self {
            Alt::Ctor(_, b) | Alt::Default(b) => b,
        }
    }

    pub fn body_mut(&mut self) -> &mut FnBody {
        match self {
            Alt::Ctor(_, b) | Alt::Default(b) => b,
        }
    }

    /// Whether a case's `alts` name every constructor of its type, and nothing else, by what `declared` says of each.
    fn name_all(alts: &[Alt], declared: &dyn Fn(&Name) -> Option<Constructor>) -> bool {
        let named: Option<Vec<&CtorInfo>> = (alts.iter())
            .map(|a| match a {
                Alt::Ctor(c, _) => Some(c),
                Alt::Default(_) => None,
            })
            .collect();
        named.is_some_and(|named| {
            let of = alts.len() as u32;
            let is = |c: &&CtorInfo| declared(&c.name) == Some(Constructor { cidx: c.cidx, of });
            (0..of).all(|k| named.iter().any(|c| c.cidx == k)) && named.iter().all(is)
        })
    }

    /// The alternative among a case's `alts` that a value of constructor `cidx` takes. None where they
    /// don't name it: the case then ends with an error ([`crate::interp`], "incomplete case").
    pub fn of(alts: &[Alt], cidx: u32) -> Option<&Alt> {
        alts.iter()
            .find(|a| matches!(a, Alt::Ctor(c, _) if c.cidx == cidx))
            .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))))
    }
}

/// The non-terminal `FnBody` constructors, without their continuation.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Instr {
    /// `let x : ty := e`
    Vdecl(VarId, IrType, Expr),
    /// `block_j (xs) := v`
    Jdecl(JoinPointId, Vec<Param>, FnBody),
    /// `set x[i] := y`
    Set(VarId, u32, Arg),
    /// `setTag x := cidx`
    SetTag(VarId, u32),
    /// `uset x[i] := y`
    USet(VarId, u32, VarId),
    /// `sset x[i, offset] : ty := y`
    SSet(VarId, u32, u32, VarId, IrType),
    /// `inc[n] x`; `check`: `x` may be a tagged scalar, which only the code that made `x` can rule
    /// out ([`crate::opt::rc_opt`]), not its type; `persistent`: statically persistent.
    Inc {
        x: VarId,
        n: u32,
        check: bool,
        persistent: bool,
    },
    /// `dec[n] x`
    Dec {
        x: VarId,
        n: u32,
        check: bool,
        persistent: bool,
    },
    /// `del x`
    Del(VarId),
}

impl Instr {
    /// Calls `f` on each argument and variable that this reads, which `f` may change; one that must be a variable stays
    /// as it is where `f` erases it. (What a join point's body reads isn't among them.)
    pub(crate) fn each_use(&mut self, f: &mut dyn FnMut(&mut Arg)) {
        let var = |x: &mut VarId, f: &mut dyn FnMut(&mut Arg)| {
            let mut a = Arg::Var(*x);
            f(&mut a);
            if let Arg::Var(y) = a {
                *x = y;
            }
        };
        match self {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => {
                    ys.iter_mut().for_each(f)
                }
                Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                    var(x, f);
                    ys.iter_mut().for_each(f);
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => var(x, f),
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(..) => {}
            Instr::Set(x, _, y) => {
                var(x, f);
                f(y);
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                var(x, f);
                var(y, f);
            }
            Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
                var(x, f);
            }
        }
    }
}

impl Instr {
    /// Calls `f` on each variable that this reads, as often as it does. (What a join point's body reads isn't among them.)
    pub(crate) fn uses(&self, f: &mut dyn FnMut(VarId)) {
        let args =
            |ys: &[Arg], f: &mut dyn FnMut(VarId)| ys.iter().filter_map(Arg::var).for_each(f);
        match self {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => args(ys, f),
                Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                    f(*x);
                    args(ys, f);
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => f(*x),
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(..) => {}
            Instr::Set(x, _, y) => {
                f(*x);
                y.var().into_iter().for_each(f);
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                f(*x);
                f(*y);
            }
            Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
                f(*x)
            }
        }
    }
}

impl Arg {
    pub fn var(&self) -> Option<VarId> {
        match self {
            Arg::Var(x) => Some(*x),
            Arg::Erased => None,
        }
    }
}

impl Terminal {
    /// Calls `f` on each variable that this reads, those of its alternatives' bodies not among them.
    pub(crate) fn uses(&self, f: &mut dyn FnMut(VarId)) {
        match self {
            Terminal::Ret(y) => y.var().into_iter().for_each(f),
            Terminal::Jmp(_, ys) => ys.iter().filter_map(Arg::var).for_each(f),
            Terminal::Case { x, .. } => f(*x),
            Terminal::Unreachable => {}
        }
    }
}

/// The terminal `FnBody` constructors.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Terminal {
    Case {
        tid: CaseOf,
        x: VarId,
        x_ty: IrType,
        alts: Vec<Alt>,
    },
    Ret(Arg),
    Jmp(JoinPointId, Vec<Arg>),
    Unreachable,
}

/// `FnBody`, flattened.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct FnBody {
    pub instrs: Vec<Instr>,
    pub term: Terminal,
}

impl Decl {
    /// spec 015 FR92: what the importers of a module of the module system see of a definition: its parameters and its type, and, where an
    /// `@[extern]` has the name of its C function, the one that it's exported under, which anybody chooses. It's no C function's.
    pub fn as_no_extern(mut self) -> Decl {
        if let Decl::Extern { ext, .. } = &mut self {
            *ext = vec![ExternEntry::Opaque];
        }
        self
    }

    /// What's known of it where its code isn't to be used: how it's called.
    pub fn as_called(&self) -> Decl {
        Decl::Extern {
            name: self.name().clone(),
            params: self.params().to_vec(),
            ty: self.result_type().clone(),
            ext: vec![ExternEntry::Opaque],
        }
    }

    /// The same function by the name `f`.
    pub fn named(&self, f: &Name) -> Decl {
        let mut d = self.clone();
        d.rename(f.clone());
        d
    }

    /// Gives it the name `f`.
    pub fn rename(&mut self, f: Name) {
        let (Decl::Fdecl { name, .. } | Decl::Extern { name, .. }) = self;
        *name = f;
    }

    /// [`FnBody::map_callees`] of its body, if it has one.
    pub fn map_callees(&mut self, to: &dyn Fn(&Name, bool) -> Name) {
        if let Decl::Fdecl { body, .. } = self {
            body.map_callees(to);
        }
    }
}

impl FnBody {
    /// Gives each function that this body calls or, with `true`, partially applies the name `to` says.
    pub fn map_callees(&mut self, to: &dyn Fn(&Name, bool) -> Name) {
        for i in &mut self.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, _)) => *f = to(f, false),
                Instr::Vdecl(_, _, Expr::Pap(f, _)) => *f = to(f, true),
                Instr::Jdecl(_, _, b) => b.map_callees(to),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &mut self.term {
            for Alt::Ctor(_, b) | Alt::Default(b) in alts {
                b.map_callees(to);
            }
        }
    }

    /// Whether `is` holds of each function that this body calls or, with `true`, partially applies.
    pub fn all_callees(&self, is: &dyn Fn(&Name, bool) -> bool) -> bool {
        let called = self.instrs.iter().all(|i| match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _)) => is(f, false),
            Instr::Vdecl(_, _, Expr::Pap(f, _)) => is(f, true),
            Instr::Jdecl(_, _, b) => b.all_callees(is),
            _ => true,
        });
        called
            && match &self.term {
                Terminal::Case { alts, .. } => alts.iter().all(|a| a.body().all_callees(is)),
                _ => true,
            }
    }

    /// The bodies in this one: its join points', then its alternatives'.
    pub(crate) fn inner(&self) -> impl Iterator<Item = &FnBody> {
        let joined = self.instrs.iter().filter_map(|i| match i {
            Instr::Jdecl(_, _, b) => Some(b),
            _ => None,
        });
        let alts = match &self.term {
            Terminal::Case { alts, .. } => &alts[..],
            _ => &[],
        };
        joined.chain(alts.iter().map(Alt::body))
    }

    /// Adds the functions this body calls or partially applies to `out`.
    pub fn callees(&self, out: &mut Vec<Name>) {
        for i in &self.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => out.push(f.clone()),
                Instr::Jdecl(_, _, b) => b.callees(out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &self.term {
            for a in alts {
                a.body().callees(out);
            }
        }
    }
}

/// `DeclInfo`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct DeclInfo {
    pub sorry_dep: Option<Name>,
    pub max_jp: u32,
    pub max_var: u32,
}

/// `ExternEntry`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ExternEntry {
    Adhoc(Name),
    Inline(Name, String),
    Standard(Name, String),
    Opaque,
}

/// Whether an extern with these entries stands for a declaration whose definition isn't here (an `[init]` one, or a
/// function of another module), and isn't C code.
pub fn is_opaque(ext: &[ExternEntry]) -> bool {
    ext.iter().all(|e| matches!(e, ExternEntry::Opaque))
}

/// The boxes that a call of a function's boxed version makes for its scalars, each a small object: of 64 bits and
/// `Float32`s. (A smaller one is its box.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Boxes {
    pub args: u32,
    pub result: u32,
}

impl Boxes {
    /// Whether there are any.
    pub fn any(self) -> bool {
        self.args | self.result != 0
    }

    pub fn of(params: &[Param], result: &IrType) -> Boxes {
        use IrType::{Float, Float32, UInt64, USize};
        let of = |t: &IrType| u32::from(matches!(t, UInt64 | USize | Float | Float32));
        Boxes {
            args: params.iter().map(|p| of(&p.ty)).sum(),
            result: of(result),
        }
    }
}

/// `ExplicitBoxing.requiresBoxedVersion`: whether Lean's compiler makes a boxed version, `f._boxed`, of a function `f` of
/// these parameters, this result type and these entries, if it is an extern. It takes and returns objects that it owns.
/// An extern of C code has one, and a function that takes or returns something else, or more than 16 arguments, which a
/// closure passes as an array. Any other function is called as it is: a function named `f._boxed` beside it is one that
/// the program declares.
pub fn has_boxed_version(params: &[Param], ty: &IrType, ext: Option<&[ExternEntry]>) -> bool {
    let is_other = |p: &Param| p.borrow || p.ty.is_scalar() || matches!(p.ty, IrType::Void);
    let as_it_is = || {
        let few = params.len() <= crate::abi::LEAN_CLOSURE_MAX_ARGS;
        few && !ty.is_scalar() && !params.iter().any(is_other)
    };
    !params.is_empty() && (ext.is_some_and(|ext| !is_opaque(ext)) || !as_it_is())
}

/// `Decl`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Decl {
    Fdecl {
        name: Name,
        params: Vec<Param>,
        ty: IrType,
        body: FnBody,
        info: DeclInfo,
    },
    Extern {
        name: Name,
        params: Vec<Param>,
        ty: IrType,
        /// `ExternAttrData.entries`.
        ext: Vec<ExternEntry>,
    },
}

impl Decl {
    /// The function `name` with the signature of `d` that calls the function `f` with what it gets.
    pub fn calling(name: Name, d: &impl Callable, f: Name) -> Decl {
        let args = d.params().iter().map(|p| Arg::Var(p.x)).collect();
        let x = d.params().iter().map(|p| p.x + 1).max().unwrap_or(1);
        let ty = d.result_type();
        Decl::Fdecl {
            name,
            params: d.params().to_vec(),
            ty: ty.clone(),
            body: FnBody {
                instrs: vec![Instr::Vdecl(x, ty.clone(), Expr::Fap(f, args))],
                term: Terminal::Ret(Arg::Var(x)),
            },
            info: DeclInfo {
                max_var: x,
                ..Default::default()
            },
        }
    }

    /// spec 015 FR40: the declaration as Lean's C has it (`EmitC.emitCases`, `ensureHasDefault`): where a `case` names
    /// every constructor of its type, the last alternative takes any other value too, which only C code can give.
    /// `declared` says what a constructor is; without that the `case` stays as it is.
    pub fn as_in_c(mut self, declared: &dyn Fn(&Name) -> Option<Constructor>) -> Decl {
        fn mark(b: &mut FnBody, declared: &dyn Fn(&Name) -> Option<Constructor>) {
            for i in &mut b.instrs {
                if let Instr::Jdecl(_, _, b) = i {
                    mark(b, declared);
                }
            }
            if let Terminal::Case { tid, alts, .. } = &mut b.term {
                tid.last = Alt::name_all(alts, declared);
                for Alt::Ctor(_, b) | Alt::Default(b) in alts {
                    mark(b, declared);
                }
            }
        }
        if let Decl::Fdecl { body, .. } = &mut self {
            mark(body, declared);
        }
        self
    }

    pub fn name(&self) -> &Name {
        match self {
            Decl::Fdecl { name, .. } | Decl::Extern { name, .. } => name,
        }
    }

    /// spec 015 FR97: whether each variable's and each join point's number is bound once, as Lean's compiler makes them
    /// and its checker asks (`markVar`, `markJP` in Checker.lean). The error says which isn't.
    pub fn binds_once(&self) -> Result<(), String> {
        #[derive(Default)]
        struct Bound {
            vars: FxSet<VarId>,
            blocks: FxSet<JoinPointId>,
        }
        impl Bound {
            fn var(&mut self, x: VarId) -> Result<(), String> {
                match self.vars.insert(x) {
                    true => Ok(()),
                    false => Err(format!("x_{x} is bound twice")),
                }
            }

            fn body(&mut self, b: &FnBody) -> Result<(), String> {
                for i in &b.instrs {
                    match i {
                        Instr::Vdecl(x, ..) => self.var(*x)?,
                        Instr::Jdecl(j, ps, b) => {
                            if !self.blocks.insert(*j) {
                                return Err(format!("block_{j} is bound twice"));
                            }
                            ps.iter().try_for_each(|p| self.var(p.x))?;
                            self.body(b)?;
                        }
                        _ => {}
                    }
                }
                match &b.term {
                    Terminal::Case { alts, .. } => {
                        alts.iter().try_for_each(|a| self.body(a.body()))
                    }
                    _ => Ok(()),
                }
            }
        }
        let Decl::Fdecl { params, body, .. } = self else {
            return Ok(());
        };
        let mut bound = Bound::default();
        params.iter().try_for_each(|p| bound.var(p.x))?;
        bound.body(body)
    }

    pub fn params(&self) -> &[Param] {
        match self {
            Decl::Fdecl { params, .. } | Decl::Extern { params, .. } => params,
        }
    }

    pub fn result_type(&self) -> &IrType {
        match self {
            Decl::Fdecl { ty, .. } | Decl::Extern { ty, .. } => ty,
        }
    }
}

/// What code calling a declaration needs of it: a [`Decl`] has it, and so has a [`Signature`],
/// which has nothing more.
pub trait Callable {
    fn name(&self) -> &Name;
    fn params(&self) -> &[Param];
    fn result_type(&self) -> &IrType;
    /// An `extern`'s entries; `None` for a function with a body.
    fn ext(&self) -> Option<&[ExternEntry]>;

    /// The C function that the declaration names, by its symbol; `None` when it isn't declared as one. Whether a call of
    /// it is that function, [`Signature::c_function`] says.
    fn names_in_c(&self) -> Option<&str> {
        match crate::jit::c_extern_entry(self.ext()?)? {
            ExternEntry::Standard(_, f) => Some(f),
            _ => None,
        }
    }
}

impl Callable for Decl {
    fn name(&self) -> &Name {
        self.name()
    }
    fn params(&self) -> &[Param] {
        self.params()
    }
    fn result_type(&self) -> &IrType {
        self.result_type()
    }
    fn ext(&self) -> Option<&[ExternEntry]> {
        match self {
            Decl::Fdecl { .. } => None,
            Decl::Extern { ext, .. } => Some(ext),
        }
    }
}

/// A declaration without its body: what [`crate::jit::JitEnv::signature`] gives. No method reaches
/// the body, which only [`crate::jit::JitEnv::body`] hands out.
#[derive(Clone)]
pub struct Signature {
    decl: Arc<Decl>,
    /// Whether a call of it is the C function that it names ([`Signature::c_function`]).
    is_c: bool,
    /// What compiled code runs in the place of a call of it, if it's a function that Lean's library has in Lean ([`CFn::of_library`]).
    in_lean: Option<CFn>,
}

impl Signature {
    /// Of the declaration `d`, where `linked` says whether the module that declares it is part of stock Lean's process, so that the C
    /// function that it names is the runtime's, if it names one ([`crate::interp::Env::stock_links`]).
    pub fn new(d: Arc<Decl>, linked: impl FnOnce(&Decl) -> bool) -> Signature {
        let names_c = d.names_in_c().is_some();
        let has_code = d.ext().is_none();
        // (the instructions only look at what they're given)
        let looks = || d.params().iter().all(|p| p.borrow);
        let in_lean = CFn::of_library(d.name()).filter(|_| has_code && looks());
        let is_c = (names_c || in_lean.is_some()) && linked(&d);
        Signature {
            decl: d,
            is_c: is_c && names_c,
            in_lean: in_lean.filter(|_| is_c),
        }
    }

    /// spec 015 FR93: the C function that a call of this extern is, by its symbol, where its module's C is part of stock
    /// Lean's process, or slean runs the function in its place ([`crate::interp::Env::stock_links`]). Any other extern is
    /// the wrapper that a library has of it, whatever C function it names: its definition may say something else than
    /// that computes, which stock Lean never runs for it. So what computes something in place of a call asks this, and
    /// never the symbol that a declaration names, nor its own name: a file that doesn't import Lean's `Nat.xor` may
    /// declare its own (spec 047 FR1).
    pub fn c_function(&self) -> Option<&str> {
        self.names_in_c().filter(|_| self.is_c)
    }

    /// spec 003 FR26: whether a call of this extern is C code of a package's.
    pub fn is_a_packages_c(&self) -> bool {
        let is_c = |ext| crate::jit::c_extern_entry(ext).is_some();
        self.c_function().is_none() && self.ext().is_some_and(is_c)
    }

    /// spec 015 FR100: [`Signature::c_function`], where slean knows what the function does; or [`Signature::in_lean`].
    pub fn c_fn(&self) -> Option<CFn> {
        self.in_lean.or_else(|| CFn::of(self.c_function()?))
    }

    /// spec 015 FR122: what compiled code runs in the place of a call of this function of Lean's library, which Lean defines in Lean.
    pub fn in_lean(&self) -> Option<CFn> {
        self.in_lean
    }
}

impl Callable for Signature {
    fn name(&self) -> &Name {
        self.decl.name()
    }
    fn params(&self) -> &[Param] {
        self.decl.params()
    }
    fn result_type(&self) -> &IrType {
        self.decl.result_type()
    }
    fn ext(&self) -> Option<&[ExternEntry]> {
        self.decl.ext()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR97: a variable's or a join point's number bound twice, in one scope, in two, or by a parameter, is an
    /// error; one number for a variable and a join point is none, as in Lean's checker.
    #[test]
    fn a_number_that_is_bound_twice_is_told() {
        let erased = |x| {
            Instr::Vdecl(
                x,
                IrType::Tagged,
                Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
            )
        };
        let param = |x| Param {
            x,
            borrow: false,
            ty: IrType::Tagged,
        };
        let ends = |instrs: Vec<Instr>| FnBody {
            instrs,
            term: Terminal::Ret(Arg::Erased),
        };
        let told = |params: &[VarId], body: FnBody| {
            let decl = Decl::Fdecl {
                name: Name::from_dotted("f"),
                params: params.iter().map(|x| param(*x)).collect(),
                ty: IrType::Tagged,
                body,
                info: DeclInfo::default(),
            };
            decl.binds_once().err().unwrap_or_default()
        };
        let block = |j, x, b| Instr::Jdecl(j, vec![param(x)], b);
        let two = |a, b| FnBody {
            instrs: vec![],
            term: Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts: vec![Alt::Default(a), Alt::Default(b)],
            },
        };
        let once = [erased(2), block(1, 3, ends(vec![erased(4)])), erased(5)];
        assert_eq!(told(&[1], ends(once.to_vec())), "");
        assert_eq!(told(&[1, 2], ends(vec![erased(2)])), "x_2 is bound twice");
        assert_eq!(told(&[1, 1], ends(vec![])), "x_1 is bound twice");
        let apart = two(ends(vec![erased(7)]), ends(vec![erased(8)]));
        assert_eq!(told(&[1], apart), "");
        let alike = two(ends(vec![erased(7)]), ends(vec![erased(7)]));
        assert_eq!(told(&[1], alike), "x_7 is bound twice");
        let blocks = vec![block(1, 3, ends(vec![])), block(1, 4, ends(vec![]))];
        assert_eq!(told(&[1], ends(blocks)), "block_1 is bound twice");
        let inside = vec![block(1, 3, ends(vec![erased(3)]))];
        assert_eq!(told(&[1], ends(inside)), "x_3 is bound twice");
    }

    #[test]
    fn nat_decimal() {
        assert_eq!(Nat::Small(42).to_decimal(), "42");
        assert_eq!(
            Nat::from_limbs(vec![0, 1]).to_decimal(),
            "18446744073709551616"
        );
        assert_eq!(
            Nat::from_limbs(vec![u64::MAX, u64::MAX]).to_decimal(),
            "340282366920938463463374607431768211455"
        );
        assert_eq!(
            Nat::from_limbs(vec![0, 0, 1]).to_decimal(),
            "340282366920938463463374607431768211456"
        );
        assert_eq!(Nat::from_limbs(vec![7, 0, 0]), Nat::Small(7));
    }

    /// spec 015 FR40: in Lean's C the last alternative takes any other value where a `case` names each constructor, in a
    /// join point's body and in an alternative too; one that leaves a constructor out stays as it is, and so do one
    /// with a default and one on a type nobody knows. The IR says of each only that its value is a `UInt8`.
    #[test]
    fn a_case_that_names_all_has_its_last_alternative_for_the_rest() {
        let ret = || FnBody {
            instrs: Vec::new(),
            term: Terminal::Ret(Arg::Var(1)),
        };
        let alt = |ty: &str, cidx: u32, b: FnBody| {
            let info = CtorInfo {
                name: Name::from_dotted(ty).str(["a", "b", "c"][cidx as usize]),
                cidx,
                size: 0,
                usize: 0,
                ssize: 0,
            };
            Alt::Ctor(info, b)
        };
        let case = |alts: Vec<Alt>| FnBody {
            instrs: Vec::new(),
            term: Terminal::Case {
                tid: Name::from_dotted("UInt8").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts,
            },
        };
        let two = |ty: &str| case(vec![alt(ty, 0, ret()), alt(ty, 1, ret())]);
        let mut body = case(vec![alt("Two", 1, two("Two")), alt("Two", 0, two("Three"))]);
        let joins = [
            two("Two"),
            two("Unknown"),
            case(vec![alt("Two", 0, ret()), Alt::Default(ret())]),
            case(vec![alt("Three", 0, ret()), alt("Three", 2, ret())]),
            case(vec![
                alt("Three", 2, ret()),
                alt("Three", 1, ret()),
                alt("Three", 0, ret()),
            ]),
        ];
        let joins = (1..).zip(joins);
        body.instrs = joins.map(|(j, b)| Instr::Jdecl(j, Vec::new(), b)).collect();
        let decl = Decl::Fdecl {
            name: Name::from_dotted("f"),
            params: Vec::new(),
            ty: IrType::UInt8,
            body,
            info: DeclInfo::default(),
        };
        let declared = |c: &Name| {
            let of = match c.prefix().to_string().as_str() {
                "Two" => 2,
                "Three" => 3,
                _ => return None,
            };
            let cidx = "abc".find(c.last_str()?)? as u32;
            Some(Constructor { cidx, of })
        };
        let last = |b: &FnBody| matches!(&b.term, Terminal::Case { tid, .. } if tid.last);
        let Decl::Fdecl { body, .. } = decl.as_in_c(&declared) else {
            unreachable!()
        };
        let joins = body.instrs.iter().map(|i| match i {
            Instr::Jdecl(_, _, b) => last(b),
            _ => unreachable!(),
        });
        let joins: Vec<_> = joins.collect();
        assert_eq!(joins, [true, false, false, false, true]);
        let Terminal::Case { alts, .. } = &body.term else {
            unreachable!()
        };
        assert!(last(&body) && last(alts[0].body()) && !last(alts[1].body()));
    }
}
