//! Lean's λRC intermediate representation, mirroring `src/Lean/Compiler/IR/Basic.lean` (Lean
//! v4.36.0).
//!
//! Function bodies are stored flattened (`FnBody::flatten` in Lean): a run of non-terminal
//! instructions followed by one terminal, so long bodies need no deep recursion.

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
            Nat::Big(limbs) => {
                // Repeated division by 10^19, the largest power of ten below 2^64.
                const CHUNK: u64 = 10_000_000_000_000_000_000;
                let mut limbs = limbs.clone();
                let mut chunks = Vec::new();
                while !limbs.is_empty() {
                    let mut rem: u128 = 0;
                    for l in limbs.iter_mut().rev() {
                        let cur = (rem << 64) | *l as u128;
                        *l = (cur / CHUNK as u128) as u64;
                        rem = cur % CHUNK as u128;
                    }
                    chunks.push(rem as u64);
                    while limbs.last() == Some(&0) {
                        limbs.pop();
                    }
                }
                let mut s = chunks.pop().unwrap().to_string();
                for c in chunks.iter().rev() {
                    s.push_str(&format!("{c:019}"));
                }
                s
            }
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
}

/// `Expr`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, VarId),
    Reuse(VarId, CtorInfo, bool, Vec<Arg>),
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

impl Alt {
    pub fn body(&self) -> &FnBody {
        match self {
            Alt::Ctor(_, b) | Alt::Default(b) => b,
        }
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
    /// `inc[n] x`; `check`: `x` may be a tagged scalar; `persistent`: statically persistent.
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

/// The terminal `FnBody` constructors.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Terminal {
    Case {
        tid: Name,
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

impl FnBody {
    /// Gives each function this body calls or partially applies the name `to` says, if it says one.
    pub fn rename_callees(&mut self, to: &dyn Fn(&Name) -> Option<Name>) {
        for i in &mut self.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => {
                    if let Some(g) = to(f) {
                        *f = g;
                    }
                }
                Instr::Jdecl(_, _, b) => b.rename_callees(to),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &mut self.term {
            for Alt::Ctor(_, b) | Alt::Default(b) in alts {
                b.rename_callees(to);
            }
        }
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
    pub fn name(&self) -> &Name {
        match self {
            Decl::Fdecl { name, .. } | Decl::Extern { name, .. } => name,
        }
    }

    pub fn params(&self) -> &[Param] {
        match self {
            Decl::Fdecl { params, .. } | Decl::Extern { params, .. } => params,
        }
    }

    /// The declaration of a function whose code is elsewhere.
    pub fn without_body(self) -> Decl {
        match self {
            d @ Decl::Fdecl { .. } => d.without_code(),
            d => d,
        }
    }

    /// It with neither a body nor a C function of its own.
    pub fn without_code(self) -> Decl {
        let (Decl::Fdecl {
            name, params, ty, ..
        }
        | Decl::Extern {
            name, params, ty, ..
        }) = self;
        Decl::Extern {
            name,
            params,
            ty,
            ext: Vec::new(),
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

/// spec 015 FR7: a declaration without its body: what [`crate::jit::JitEnv::signature`] gives. No
/// method reaches the body, which only [`crate::jit::JitEnv::body`] hands out, so that a pass
/// cannot compile another module's code into an object that does not say so.
#[derive(Clone)]
pub struct Signature(Arc<Decl>);

impl Signature {
    pub fn new(d: Arc<Decl>) -> Signature {
        Signature(d)
    }
}

impl Callable for Signature {
    fn name(&self) -> &Name {
        self.0.name()
    }
    fn params(&self) -> &[Param] {
        self.0.params()
    }
    fn result_type(&self) -> &IrType {
        self.0.result_type()
    }
    fn ext(&self) -> Option<&[ExternEntry]> {
        self.0.ext()
    }
}

#[cfg(test)]
mod tests {
    use super::Nat;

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
}
