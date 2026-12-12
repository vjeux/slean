//! Decoding IR declarations from Lean objects.
//!
//! The decoder works on any [`View`] of Lean's object layout: live objects in the running
//! process ([`LiveObj`]) or objects inside mapped `.olean`/`.ir` files. The field layout of each
//! IR type is the one Lean's compiler gives the inductive types of
//! `src/Lean/Compiler/IR/Basic.lean`; `src/library/ir_interpreter.cpp` reads the same layout.

use crate::abi;
use crate::name::{Comp, Name};
use crate::types::*;

/// A decoding error: the objects do not have the shape of the expected IR value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError(pub String);

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for DecodeError {}

pub type Result<T> = std::result::Result<T, DecodeError>;

fn err<T>(msg: impl Into<String>) -> Result<T> {
    Err(DecodeError(msg.into()))
}

/// Read access to Lean objects laid out as in `lean.h`.
pub trait View: Copy {
    /// A tagged scalar (`lean_is_scalar`).
    fn is_scalar(self) -> bool;
    /// The value of a tagged scalar (`lean_unbox`).
    fn unbox(self) -> usize;
    /// An identity for sharing-aware caches: equal for the same object.
    fn addr(self) -> usize;
    /// `lean_ptr_tag` of a heap object.
    fn tag(self) -> Result<u8>;
    /// `lean_ctor_num_objs`.
    fn num_objs(self) -> Result<usize>;
    /// `lean_ctor_get`.
    fn field(self, i: usize) -> Result<Self>;
    /// `lean_ctor_get_uint8`: the byte at `offset` from the start of the object fields.
    fn ctor_u8(self, offset: usize) -> Result<u8>;
    /// The contents of a `String` object.
    fn string(self) -> Result<String>;
    /// The contents of a `String` object, shared (a name component).
    fn arc_str(self) -> Result<std::sync::Arc<str>> {
        Ok(self.string()?.into())
    }
    /// Whether this is a persistent heap object of the running process (`lean_is_persistent`):
    /// immortal, so its address names it for the rest of the process.
    fn persistent(self) -> bool {
        false
    }
    /// The limbs of a big `Nat` object (`LeanMPZ`).
    fn mpz_limbs(self) -> Result<Vec<u64>>;
    /// The elements of an `Array` object.
    fn array(self) -> Result<Vec<Self>>;
    /// The address of a heap object of the running process; `None` for scalars and for objects
    /// read from files.
    fn live(self) -> Option<usize> {
        None
    }
}

/// A live object of the running process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveObj(pub abi::Obj);

impl LiveObj {
    /// A heap object's tag, and whether it is persistent (`m_rc == 0`: never freed, so its
    /// address names it for the rest of the process).
    fn header(self) -> Result<(u8, bool)> {
        if self.is_scalar() {
            return err("expected a heap object, found a scalar");
        }
        // SAFETY: a live heap object.
        Ok(unsafe { (abi::lean_ptr_tag(self.0), abi::lean_is_persistent(self.0)) })
    }

    /// `f` over the bytes of a string object.
    fn with_string_bytes<R>(self, f: impl FnOnce(&[u8]) -> R) -> Result<R> {
        if self.tag()? != abi::LEAN_STRING {
            return err("expected a string object");
        }
        // SAFETY: a live string object.
        Ok(f(unsafe { abi::lean_string_bytes(self.0) }))
    }
}

impl View for LiveObj {
    fn live(self) -> Option<usize> {
        (!abi::lean_is_scalar(self.0)).then_some(self.0 as usize)
    }

    fn is_scalar(self) -> bool {
        abi::lean_is_scalar(self.0)
    }
    fn unbox(self) -> usize {
        abi::lean_unbox(self.0)
    }
    fn addr(self) -> usize {
        self.0 as usize
    }
    fn tag(self) -> Result<u8> {
        self.header().map(|(tag, _)| tag)
    }
    fn num_objs(self) -> Result<usize> {
        let tag = self.tag()?;
        if tag > abi::LEAN_MAX_CTOR_TAG {
            return err(format!("expected a constructor object, found tag {tag}"));
        }
        // SAFETY: a live constructor object.
        Ok(unsafe { abi::lean_ctor_num_objs(self.0) })
    }
    fn field(self, i: usize) -> Result<LiveObj> {
        let n = self.num_objs()?;
        if i >= n {
            return err(format!("field {i} of a constructor with {n} fields"));
        }
        // SAFETY: in bounds of a live constructor object.
        Ok(LiveObj(unsafe { abi::lean_ctor_get(self.0, i) }))
    }
    fn ctor_u8(self, offset: usize) -> Result<u8> {
        let n = self.num_objs()?;
        if offset < n * 8 {
            return err("scalar offset inside the object fields");
        }
        // SAFETY: the scalar area of a live constructor object; the IR layout puts it there.
        Ok(unsafe { abi::lean_ctor_get_uint8(self.0, offset) })
    }
    fn string(self) -> Result<String> {
        self.with_string_bytes(|b| String::from_utf8(b.to_vec()))?
            .map_err(|e| DecodeError(e.to_string()))
    }
    fn arc_str(self) -> Result<std::sync::Arc<str>> {
        self.with_string_bytes(|b| std::str::from_utf8(b).map(std::sync::Arc::from))?
            .map_err(|e| DecodeError(e.to_string()))
    }
    fn persistent(self) -> bool {
        self.header().is_ok_and(|(_, persistent)| persistent)
    }
    fn mpz_limbs(self) -> Result<Vec<u64>> {
        if self.tag()? != abi::LEAN_MPZ {
            return err("expected a big number object");
        }
        // SAFETY: a live GMP number object.
        Ok(unsafe { abi::mpz_limbs(self.0) }.to_vec())
    }
    fn array(self) -> Result<Vec<LiveObj>> {
        if self.tag()? != abi::LEAN_ARRAY {
            return err("expected an array object");
        }
        // SAFETY: a live array object.
        unsafe {
            let n = abi::lean_array_size(self.0);
            let p = abi::lean_array_cptr(self.0);
            Ok((0..n).map(|i| LiveObj(*p.add(i))).collect())
        }
    }
}

/// The signature of a declaration ([`Decoder::decl_signature`]).
pub struct DeclSig {
    pub name: Name,
    pub params: Vec<Param>,
    pub ty: IrType,
    pub is_extern: bool,
    /// The body is `⊥` (`mkDummyExternDecl`).
    pub body_is_unreachable: bool,
    pub sorry_dep: Option<Name>,
}

/// Decodes IR values, caching names by object identity (names are heavily shared; FxHash: the
/// keys are addresses).
#[derive(Default)]
pub struct Decoder {
    names: crate::code::FxMap<usize, Name>,
}

impl Decoder {
    pub fn new() -> Decoder {
        Decoder::default()
    }

    /// `Name`: `anonymous` is `box(0)`; `str p s` is tag 1 and `num p n` tag 2, both with fields
    /// `[p, s/n]` and a cached hash in the scalar area.
    pub fn name<V: View>(&mut self, o: V) -> Result<Name> {
        let mut chain = Vec::new();
        let mut cur = o;
        let mut base = Name::anonymous();
        while !cur.is_scalar() {
            if let Some(n) = self.names.get(&cur.addr()) {
                base = n.clone();
                break;
            }
            if cur.persistent()
                && let Some(n) = persistent_names().read().unwrap().get(&cur.addr())
            {
                base = n.clone();
                self.names.insert(cur.addr(), base.clone());
                break;
            }
            chain.push(cur);
            cur = cur.field(0)?;
        }
        if cur.is_scalar() && cur.unbox() != 0 {
            return err("invalid Name");
        }
        let mut comps = base.comps().to_vec();
        let mut name = base;
        let mut fresh_persistent = Vec::new();
        for &c in chain.iter().rev() {
            let comp = match c.tag()? {
                1 => Comp::Str(c.field(1)?.arc_str()?),
                2 => match self.nat(c.field(1)?)? {
                    Nat::Small(n) => Comp::Num(n),
                    Nat::Big(_) => return err("numeric name component above 2^64"),
                },
                t => return err(format!("invalid Name tag {t}")),
            };
            comps.push(comp);
            name = Name::from_comps(comps.clone());
            if c.persistent() {
                fresh_persistent.push((c.addr(), name.clone()));
            }
            self.names.insert(c.addr(), name.clone());
        }
        if !fresh_persistent.is_empty() {
            persistent_names().write().unwrap().extend(fresh_persistent);
        }
        Ok(name)
    }

    pub fn nat<V: View>(&mut self, o: V) -> Result<Nat> {
        if o.is_scalar() {
            Ok(Nat::Small(o.unbox() as u64))
        } else {
            Ok(Nat::from_limbs(o.mpz_limbs()?))
        }
    }

    fn small<V: View>(&mut self, o: V, what: &str) -> Result<u32> {
        match self.nat(o)? {
            Nat::Small(n) if n <= u32::MAX as u64 => Ok(n as u32),
            n => err(format!("{what} out of range: {n}")),
        }
    }

    fn option_name<V: View>(&mut self, o: V) -> Result<Option<Name>> {
        if o.is_scalar() {
            if o.unbox() != 0 {
                return err("invalid Option");
            }
            Ok(None)
        } else {
            Ok(Some(self.name(o.field(0)?)?))
        }
    }

    /// `IRType`: the constructors without fields are `box(i)`; `struct` (10) and `union` (11)
    /// have fields `[leanTypeName, types]`.
    pub fn ir_type<V: View>(&mut self, o: V) -> Result<IrType> {
        if o.is_scalar() {
            return Ok(match o.unbox() {
                0 => IrType::Float,
                1 => IrType::UInt8,
                2 => IrType::UInt16,
                3 => IrType::UInt32,
                4 => IrType::UInt64,
                5 => IrType::USize,
                6 => IrType::Erased,
                7 => IrType::Object,
                8 => IrType::TObject,
                9 => IrType::Float32,
                12 => IrType::Tagged,
                13 => IrType::Void,
                t => return err(format!("invalid IRType {t}")),
            });
        }
        let tys = o
            .field(1)?
            .array()?
            .into_iter()
            .map(|t| self.ir_type(t))
            .collect::<Result<Vec<_>>>()?;
        match o.tag()? {
            10 => Ok(IrType::Struct(self.option_name(o.field(0)?)?, tys)),
            11 => Ok(IrType::Union(self.name(o.field(0)?)?, tys)),
            t => err(format!("invalid IRType tag {t}")),
        }
    }

    /// `VarId`/`JoinPointId` are single-field structures, represented by their `Nat`.
    fn var<V: View>(&mut self, o: V) -> Result<VarId> {
        self.small(o, "variable index")
    }

    /// `Arg`: `var x` is tag 0 with field `[x]`; `erased` is `box(1)`.
    fn arg<V: View>(&mut self, o: V) -> Result<Arg> {
        if o.is_scalar() {
            if o.unbox() != 1 {
                return err("invalid Arg");
            }
            return Ok(Arg::Erased);
        }
        Ok(Arg::Var(self.var(o.field(0)?)?))
    }

    fn args<V: View>(&mut self, o: V) -> Result<Vec<Arg>> {
        o.array()?.into_iter().map(|a| self.arg(a)).collect()
    }

    /// `CtorInfo`: fields `[name, cidx, size, usize, ssize]`.
    fn ctor_info<V: View>(&mut self, o: V) -> Result<CtorInfo> {
        Ok(CtorInfo {
            name: self.name(o.field(0)?)?,
            cidx: self.small(o.field(1)?, "constructor index")?,
            size: self.small(o.field(2)?, "constructor size")?,
            usize: self.small(o.field(3)?, "constructor usize")?,
            ssize: self.small(o.field(4)?, "constructor ssize")?,
        })
    }

    fn lit<V: View>(&mut self, o: V) -> Result<(LitVal, LitObj)> {
        let v = o.field(0)?;
        let obj = LitObj(v.live().unwrap_or(0));
        match o.tag()? {
            0 => Ok((LitVal::Num(self.nat(v)?), obj)),
            1 => Ok((LitVal::Str(v.string()?), obj)),
            t => err(format!("invalid LitVal tag {t}")),
        }
    }

    /// `Expr`: every constructor has fields, in declaration order; `reuse` keeps its `Bool` in the
    /// scalar area after its three object fields.
    fn expr<V: View>(&mut self, o: V) -> Result<Expr> {
        let f = |i| o.field(i);
        Ok(match o.tag()? {
            0 => Expr::Ctor(self.ctor_info(f(0)?)?, self.args(f(1)?)?),
            1 => Expr::Reset(self.small(f(0)?, "reset size")?, self.var(f(1)?)?),
            2 => Expr::Reuse(
                self.var(f(0)?)?,
                self.ctor_info(f(1)?)?,
                o.ctor_u8(3 * 8)? != 0,
                self.args(f(2)?)?,
            ),
            3 => Expr::Proj(self.small(f(0)?, "proj index")?, self.var(f(1)?)?),
            4 => Expr::UProj(self.small(f(0)?, "uproj index")?, self.var(f(1)?)?),
            5 => Expr::SProj(
                self.small(f(0)?, "sproj index")?,
                self.small(f(1)?, "sproj offset")?,
                self.var(f(2)?)?,
            ),
            6 => Expr::Fap(self.name(f(0)?)?, self.args(f(1)?)?),
            7 => Expr::Pap(self.name(f(0)?)?, self.args(f(1)?)?),
            8 => Expr::Ap(self.var(f(0)?)?, self.args(f(1)?)?),
            9 => Expr::Box(self.ir_type(f(0)?)?, self.var(f(1)?)?),
            10 => Expr::Unbox(self.var(f(0)?)?),
            11 => {
                let (v, obj) = self.lit(f(0)?)?;
                Expr::Lit(v, obj)
            }
            12 => Expr::IsShared(self.var(f(0)?)?),
            t => return err(format!("invalid Expr tag {t}")),
        })
    }

    /// `Param`: fields `[x, ty]`, `borrow` in the scalar area.
    fn param<V: View>(&mut self, o: V) -> Result<Param> {
        Ok(Param {
            x: self.var(o.field(0)?)?,
            borrow: o.ctor_u8(2 * 8)? != 0,
            ty: self.ir_type(o.field(1)?)?,
        })
    }

    fn params<V: View>(&mut self, o: V) -> Result<Vec<Param>> {
        o.array()?.into_iter().map(|p| self.param(p)).collect()
    }

    /// `FnBody`, flattened. Each non-terminal constructor keeps its continuation in its last
    /// object field; `unreachable` is `box(12)`.
    pub fn body<V: View>(&mut self, o: V) -> Result<FnBody> {
        let mut instrs = Vec::new();
        let mut cur = o;
        loop {
            if cur.is_scalar() {
                if cur.unbox() != 12 {
                    return err(format!("invalid FnBody {}", cur.unbox()));
                }
                return Ok(FnBody {
                    instrs,
                    term: Terminal::Unreachable,
                });
            }
            let f = |i| cur.field(i);
            let (instr, next) = match cur.tag()? {
                0 => (
                    Instr::Vdecl(self.var(f(0)?)?, self.ir_type(f(1)?)?, self.expr(f(2)?)?),
                    f(3)?,
                ),
                1 => (
                    Instr::Jdecl(self.var(f(0)?)?, self.params(f(1)?)?, self.body(f(2)?)?),
                    f(3)?,
                ),
                2 => (
                    Instr::Set(
                        self.var(f(0)?)?,
                        self.small(f(1)?, "set index")?,
                        self.arg(f(2)?)?,
                    ),
                    f(3)?,
                ),
                3 => (
                    Instr::SetTag(self.var(f(0)?)?, self.small(f(1)?, "tag")?),
                    f(2)?,
                ),
                4 => (
                    Instr::USet(
                        self.var(f(0)?)?,
                        self.small(f(1)?, "uset index")?,
                        self.var(f(2)?)?,
                    ),
                    f(3)?,
                ),
                5 => (
                    Instr::SSet(
                        self.var(f(0)?)?,
                        self.small(f(1)?, "sset index")?,
                        self.small(f(2)?, "sset offset")?,
                        self.var(f(3)?)?,
                        self.ir_type(f(4)?)?,
                    ),
                    f(5)?,
                ),
                tag @ (6 | 7) => {
                    let x = self.var(f(0)?)?;
                    let n = self.small(f(1)?, "rc count")?;
                    let check = cur.ctor_u8(3 * 8)? != 0;
                    let persistent = cur.ctor_u8(3 * 8 + 1)? != 0;
                    let instr = if tag == 6 {
                        Instr::Inc {
                            x,
                            n,
                            check,
                            persistent,
                        }
                    } else {
                        Instr::Dec {
                            x,
                            n,
                            check,
                            persistent,
                        }
                    };
                    (instr, f(2)?)
                }
                8 => (Instr::Del(self.var(f(0)?)?), f(1)?),
                9 => {
                    let tid = self.name(f(0)?)?;
                    let x = self.var(f(1)?)?;
                    let x_ty = self.ir_type(f(2)?)?;
                    let alts = f(3)?
                        .array()?
                        .into_iter()
                        .map(|a| self.alt(a))
                        .collect::<Result<Vec<_>>>()?;
                    return Ok(FnBody {
                        instrs,
                        term: Terminal::Case { tid, x, x_ty, alts },
                    });
                }
                10 => {
                    return Ok(FnBody {
                        instrs,
                        term: Terminal::Ret(self.arg(f(0)?)?),
                    });
                }
                11 => {
                    return Ok(FnBody {
                        instrs,
                        term: Terminal::Jmp(self.var(f(0)?)?, self.args(f(1)?)?),
                    });
                }
                t => return err(format!("invalid FnBody tag {t}")),
            };
            instrs.push(instr);
            cur = next;
        }
    }

    /// `Alt`: `ctor` (0) has fields `[info, b]`, `default` (1) has `[b]`.
    fn alt<V: View>(&mut self, o: V) -> Result<Alt> {
        match o.tag()? {
            0 => Ok(Alt::Ctor(
                self.ctor_info(o.field(0)?)?,
                self.body(o.field(1)?)?,
            )),
            1 => Ok(Alt::Default(self.body(o.field(0)?)?)),
            t => err(format!("invalid Alt tag {t}")),
        }
    }

    /// `ExternAttrData` is a single-field structure, represented by its `List ExternEntry`.
    fn extern_data<V: View>(&mut self, o: V) -> Result<Vec<ExternEntry>> {
        let mut entries = Vec::new();
        let mut cur = o;
        while !cur.is_scalar() {
            let e = cur.field(0)?;
            let entry = if e.is_scalar() {
                if e.unbox() != 3 {
                    return err("invalid ExternEntry");
                }
                ExternEntry::Opaque
            } else {
                match e.tag()? {
                    0 => ExternEntry::Adhoc(self.name(e.field(0)?)?),
                    1 => ExternEntry::Inline(self.name(e.field(0)?)?, e.field(1)?.string()?),
                    2 => ExternEntry::Standard(self.name(e.field(0)?)?, e.field(1)?.string()?),
                    t => return err(format!("invalid ExternEntry tag {t}")),
                }
            };
            entries.push(entry);
            cur = cur.field(1)?;
        }
        Ok(entries)
    }

    /// `Decl`: `fdecl` (0) has fields `[f, xs, type, body, info]` with `DeclInfo` fields
    /// `[sorryDep?, maxJp, maxVar]`; `extern` (1) has `[f, xs, type, ext]`.
    /// The signature of a declaration, without decoding its body; `name`, when given, is its
    /// already known name.
    pub fn decl_signature<V: View>(&mut self, o: V, name: Option<Name>) -> Result<DeclSig> {
        let name = match name {
            Some(n) => n,
            None => self.name(o.field(0)?)?,
        };
        let params = self.params(o.field(1)?)?;
        let ty = self.ir_type(o.field(2)?)?;
        match o.tag()? {
            0 => {
                // `FnBody.unreachable` is the scalar constructor 12.
                let body = o.field(3)?;
                let info = o.field(4)?;
                Ok(DeclSig {
                    name,
                    params,
                    ty,
                    is_extern: false,
                    body_is_unreachable: body.is_scalar() && body.unbox() == 12,
                    sorry_dep: self.option_name(info.field(0)?)?,
                })
            }
            1 => Ok(DeclSig {
                name,
                params,
                ty,
                is_extern: true,
                body_is_unreachable: false,
                sorry_dep: None,
            }),
            t => err(format!("invalid Decl tag {t}")),
        }
    }

    pub fn decl<V: View>(&mut self, o: V) -> Result<Decl> {
        let name = self.name(o.field(0)?)?;
        let params = self.params(o.field(1)?)?;
        let ty = self.ir_type(o.field(2)?)?;
        match o.tag()? {
            0 => {
                let body = self.body(o.field(3)?)?;
                let info = o.field(4)?;
                let info = DeclInfo {
                    sorry_dep: self.option_name(info.field(0)?)?,
                    max_jp: self.small(info.field(1)?, "maxJp")?,
                    max_var: self.small(info.field(2)?, "maxVar")?,
                };
                Ok(Decl::Fdecl {
                    name,
                    params,
                    ty,
                    body,
                    info,
                })
            }
            1 => Ok(Decl::Extern {
                name,
                params,
                ty,
                ext: self.extern_data(o.field(3)?)?,
            }),
            t => err(format!("invalid Decl tag {t}")),
        }
    }
}

/// The names of persistent name objects, by address, for every [`Decoder`] of the process: such
/// objects are immortal (imported declarations' names live in mapped regions), so an address
/// names the same object for the rest of the process, and each is decoded once instead of once
/// per declaration that mentions it.
fn persistent_names() -> &'static std::sync::RwLock<crate::code::FxMap<usize, Name>> {
    static C: std::sync::OnceLock<std::sync::RwLock<crate::code::FxMap<usize, Name>>> =
        std::sync::OnceLock::new();
    C.get_or_init(Default::default)
}
