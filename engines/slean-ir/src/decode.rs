//! Decoding IR declarations from Lean objects.
//!
//! The decoder works on any [`View`] of Lean's object layout: live objects in the running
//! process ([`LiveObj`]) or objects inside mapped `.olean`/`.ir` files. The field layout of each
//! IR type is the one Lean's compiler gives the inductive types of
//! `src/Lean/Compiler/IR/Basic.lean`; `src/library/ir_interpreter.cpp` reads the same layout.

use crate::abi;
use crate::name::Name;
use crate::on_values::OnValues;
use slean_base::serial::Serial;
use slean_base::sync::OnceLock;
use slean_olean::Ptr;

use crate::types::*;
use slean_base::names::{Number, Part};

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

/// What keeps the name that an object is, once it was decoded, as many objects share each: by what it is an object of and
/// its place there, so that no other object ever has its name (spec 003 FR28).
pub enum Keeper<'a> {
    /// The process, by the object's address: a persistent heap object of the running process (`lean_is_persistent`) is
    /// never freed, so its address names it until its region is released (spec 003 FR17: the caches by address answer
    /// nothing after that, [`crate::code::ByAddr`]).
    Process(usize),
    /// This place, which its source has for this object alone (a pack: [`crate::packobj::PackSrc`]).
    Place(&'a OnceLock<Name>),
    /// The decoder.
    Decoder(Id),
    /// Nothing: it's decoded each time.
    Nothing,
}

/// An object whose name a [`Decoder`] keeps, which may read many files.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Id {
    /// The object at this address of the process, which the decoder's caller holds.
    Live(usize),
    /// The object at this address of the files of this image ([`slean_olean::Image::serial`]).
    File(Serial, Ptr),
}

/// Read access to Lean objects laid out as in `lean.h`.
pub trait View: Copy {
    /// A tagged scalar (`lean_is_scalar`).
    fn is_scalar(self) -> bool;
    /// The value of a tagged scalar (`lean_unbox`).
    fn unbox(self) -> usize;
    /// What keeps the name that this is.
    fn keeper<'k>(self) -> Keeper<'k>
    where
        Self: 'k;
    /// `lean_ptr_tag` of a heap object.
    fn tag(self) -> Result<u8>;
    /// `lean_ctor_num_objs`.
    fn num_objs(self) -> Result<usize>;
    /// `lean_ctor_get`.
    fn field(self, i: usize) -> Result<Self>;
    /// `lean_ctor_get_uint8`: the byte at `offset` from the start of the object fields.
    fn ctor_u8(self, offset: usize) -> Result<u8>;
    /// What `f` makes of the contents of a `String` object.
    fn with_str<R>(self, f: impl FnOnce(&str) -> R) -> Result<R>;
    /// The contents of a `String` object.
    fn string(self) -> Result<String> {
        self.with_str(str::to_owned)
    }
    /// What `f` makes of the last part of a `Name` object that isn't the anonymous name.
    fn with_last_part<R>(self, f: impl FnOnce(Part<'_>) -> R) -> Result<R> {
        last_part_by_fields(self, f)
    }
    /// The hash that this `Name` object holds beside its parts ([`slean_base::names::Name::holding`]); `None` where its source has none, as a pack.
    fn name_hash(self) -> Result<Option<u64>> {
        Ok(None)
    }
    /// Whether this is a `String` object holding `s`.
    fn str_eq(self, s: &str) -> bool {
        self.with_str(|x| x == s).unwrap_or(false)
    }
    /// Whether the number that a big number object (`LeanMPZ`) is lies below zero, and its limbs, as the object has them.
    fn number(self) -> Result<(bool, Vec<u64>)>;
    /// The elements of an `Array` object.
    fn array(self) -> Result<Vec<Self>>;
    /// The address of a heap object of the running process; `None` for scalars and for objects
    /// read from files.
    fn live(self) -> Option<usize> {
        None
    }
}

/// [`View::with_last_part`] of the `Name` object `o`, `str` or `num`, by its second field.
pub(crate) fn last_part_by_fields<V: View, R>(o: V, f: impl FnOnce(Part<'_>) -> R) -> Result<R> {
    let part = o.field(1)?;
    match o.tag()? {
        1 => part.with_str(|s| f(Part::Str(s))),
        2 if part.is_scalar() => Ok(f(Part::Num(part.unbox() as u64))),
        2 => {
            let (below_zero, limbs) = part.number()?;
            Ok(f(Number::of_object(below_zero, &limbs).part()))
        }
        t => err(format!("invalid Name tag {t}")),
    }
}

/// A live object of the running process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveObj(pub abi::Obj);

impl LiveObj {
    /// A heap object's tag, and whether it is persistent (`m_rc == 0`: never freed, so its
    /// address names it until its region, if any, is released).
    fn header(self) -> Result<(u8, bool)> {
        if self.is_scalar() {
            return err("expected a heap object, found a scalar");
        }
        // SAFETY: a live heap object.
        Ok(unsafe { (abi::lean_ptr_tag(self.0), abi::lean_is_persistent(self.0)) })
    }

    /// `f` over the bytes of a string object.
    fn with_string_bytes<R>(self, f: impl FnOnce(&[u8]) -> R) -> Result<R> {
        if self.tag()? != abi::LeanString {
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
    fn keeper<'k>(self) -> Keeper<'k>
    where
        Self: 'k,
    {
        let addr = self.0 as usize;
        match self.header() {
            Ok((_, true)) => Keeper::Process(addr),
            _ => Keeper::Decoder(Id::Live(addr)),
        }
    }
    fn tag(self) -> Result<u8> {
        self.header().map(|(tag, _)| tag)
    }
    fn num_objs(self) -> Result<usize> {
        let tag = self.tag()?;
        if tag > abi::LeanMaxCtorTag {
            return err(format!("expected a constructor object, found tag {tag}"));
        }
        // SAFETY: a live constructor object.
        Ok(unsafe { abi::lean_ctor_num_objs(self.0) } as usize)
    }
    fn field(self, i: usize) -> Result<LiveObj> {
        let n = self.num_objs()?;
        if i >= n {
            return err(format!("field {i} of a constructor with {n} fields"));
        }
        // SAFETY: in bounds of a live constructor object (whose number of fields is a byte: `i` fits).
        Ok(LiveObj(unsafe { abi::lean_ctor_get(self.0, i as u32) }))
    }
    fn ctor_u8(self, offset: usize) -> Result<u8> {
        let n = self.num_objs()?;
        if offset < n * 8 {
            return err("scalar offset inside the object fields");
        }
        let Ok(offset) = u32::try_from(offset) else {
            return err("scalar offset past any object");
        };
        // SAFETY: the scalar area of a live constructor object; the IR layout puts it there.
        Ok(unsafe { abi::lean_ctor_get_uint8(self.0, offset) })
    }
    fn with_str<R>(self, f: impl FnOnce(&str) -> R) -> Result<R> {
        self.with_string_bytes(|b| std::str::from_utf8(b).map(f))?
            .map_err(|e| DecodeError(e.to_string()))
    }
    fn with_last_part<R>(self, f: impl FnOnce(Part<'_>) -> R) -> Result<R> {
        // (spec 010 FR84: a name that a program made can have a string that is no text)
        match self.tag()? {
            1 => self.field(1)?.with_string_bytes(|b| f(Part::of_bytes(b))),
            _ => last_part_by_fields(self, f),
        }
    }
    fn name_hash(self) -> Result<Option<u64>> {
        // SAFETY: a live constructor object with two fields (`num_objs`), which a name is: eight bytes stand behind them.
        let hash = |o: abi::Obj| unsafe { abi::lean_ctor_get_uint64(o, 16) };
        Ok((self.num_objs()? == 2).then(|| hash(self.0)))
    }
    fn number(self) -> Result<(bool, Vec<u64>)> {
        if self.tag()? != abi::LeanMPZ {
            return err("expected a big number object");
        }
        // SAFETY: a live big number object, whose words have the number's sign in their count.
        unsafe {
            let below_zero = (*self.0.cast::<abi::mpz_object>()).m_size < 0;
            Ok((below_zero, abi::mpz_limbs(self.0).to_vec()))
        }
    }
    fn array(self) -> Result<Vec<LiveObj>> {
        if self.tag()? != abi::LeanArray {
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
    /// Lean's compiler makes a boxed version of it ([`has_boxed_version`]).
    pub has_boxed: bool,
    /// The body is `⊥` (`mkDummyExternDecl`).
    pub body_is_unreachable: bool,
    pub sorry_dep: Option<Name>,
    /// An extern's C function as the interpreter calls it, if this is that function ([`crate::on_values::of`]).
    pub on_values: Option<OnValues>,
}

impl DeclSig {
    /// The function that has this signature, without its body.
    pub fn function(self) -> Decl {
        Decl::Fdecl {
            name: self.name,
            params: self.params,
            ty: self.ty,
            body: FnBody {
                instrs: Vec::new(),
                term: Terminal::Unreachable,
            },
            info: DeclInfo::default(),
        }
    }

    /// That of [`Decl::as_no_extern`].
    pub fn as_no_extern(mut self) -> DeclSig {
        if self.is_extern {
            self.has_boxed = has_boxed_version(&self.params, &self.ty, None);
            self.on_values = None;
        }
        self
    }
}

/// Decodes IR values, of one source or of many, keeping the names that nothing else keeps ([`Keeper`]).
#[derive(Default)]
pub struct Decoder {
    names: crate::code::FxMap<Id, Name>,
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
            let known = match cur.keeper() {
                Keeper::Process(addr) => persistent_name(addr),
                Keeper::Place(name) => name.get().cloned(),
                Keeper::Decoder(id) => self.names.get(&id).cloned(),
                Keeper::Nothing => None,
            };
            if let Some(n) = known {
                base = n;
                break;
            }
            chain.push(cur);
            cur = cur.field(0)?;
        }
        if cur.is_scalar() && cur.unbox() != 0 {
            return err("invalid Name");
        }
        // The whole name was known: nothing to make (most calls).
        if chain.is_empty() {
            return Ok(base);
        }
        let mut name = base;
        let mut fresh_persistent = Vec::new();
        for &c in chain.iter().rev() {
            let keeper = c.keeper();
            let made = || {
                let of_parts = c.with_last_part(|part| name.with(part))?;
                Ok(match c.name_hash()? {
                    Some(hash) => of_parts.holding(hash),
                    None => of_parts,
                })
            };
            // (all that a persistent name begins with is persistent, too, so what it shares with that lies there as well)
            name = match keeper {
                Keeper::Process(_) => slean_base::mem::for_the_process(made),
                _ => made(),
            }?;
            // (what something else keeps isn't this decoder's too, spec 015 FR34: every declaration's
            // decoder grew its own map of the names the process already held)
            match keeper {
                Keeper::Process(addr) => fresh_persistent.push((addr, name.clone())),
                // (another thread may have been first)
                Keeper::Place(kept) => drop(kept.set(name.clone())),
                Keeper::Decoder(id) => drop(self.names.insert(id, name.clone())),
                Keeper::Nothing => {}
            }
        }
        if !fresh_persistent.is_empty() {
            slean_base::mem::for_the_process(|| {
                persistent_names()
                    .write()
                    .unwrap()
                    .current()
                    .extend(fresh_persistent);
            });
        }
        Ok(name)
    }

    pub fn nat<V: View>(&mut self, o: V) -> Result<Nat> {
        if o.is_scalar() {
            Ok(Nat::Small(o.unbox() as u64))
        } else {
            Ok(Nat::from_limbs(o.number()?.1))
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

    /// `CtorInfo`: fields `[name, cidx, size, usize, ssize]`, of an object that has a header for it ([`CtorInfo::fits`]).
    fn ctor_info<V: View>(&mut self, o: V) -> Result<CtorInfo> {
        let i = CtorInfo {
            name: self.name(o.field(0)?)?,
            cidx: self.small(o.field(1)?, "constructor index")?,
            size: self.small(o.field(2)?, "constructor size")?,
            usize: self.small(o.field(3)?, "constructor usize")?,
            ssize: self.small(o.field(4)?, "constructor ssize")?,
        };
        if !i.fits() {
            return err(format!(
                "no object can be the constructor `{}`, with the number {}, {} fields, {} `USize`s and {} other bytes",
                i.name, i.cidx, i.size, i.usize, i.ssize
            ));
        }
        Ok(i)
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
                Left {
                    tag: o.ctor_u8(3 * 8)? == 0,
                    ..Left::default()
                },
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
                3 => {
                    let (x, tag) = (self.var(f(0)?)?, self.small(f(1)?, "tag")?);
                    if !CtorInfo::is_tag(tag) {
                        return err(format!("no constructor's object has the tag {tag}"));
                    }
                    (Instr::SetTag(x, tag), f(2)?)
                }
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
                    // (Lean's `checkRef`, at byte 24, goes by the variable's type, which says `obj` of
                    // a constructor that holds nothing at run time too: not believed, spec 046 FR14.)
                    let check = true;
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
                    let tid = self.name(f(0)?)?.into();
                    let x = self.var(f(1)?)?;
                    let x_ty = self.ir_type(f(2)?)?;
                    let alts = f(3)?.array()?.into_iter().map(|a| self.alt(a));
                    let mut alts = alts.collect::<Result<Vec<_>>>()?;
                    // The first alternative that fits is taken, so none after a default one ever is.
                    if let Some(k) = alts.iter().position(|a| matches!(a, Alt::Default(_))) {
                        alts.truncate(k + 1);
                    }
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

    /// `DeclInfo` is its one field itself, `sorryDep?`, an `Option Name`: the numbers of the last join point and variable are the
    /// body's to say. (Since Lean v4.36 it has them as fields. An object can't tell which of the two it is: a structure's may say any
    /// constructor's number, spec 016 FR18.)
    fn decl_info<V: View>(&mut self, info: V, params: &[Param], body: &FnBody) -> Result<DeclInfo> {
        let (max_jp, max_var) = body_max_indices(params, body);
        Ok(DeclInfo {
            sorry_dep: self.option_name(info)?,
            max_jp,
            max_var,
        })
    }

    /// `Decl`: `fdecl` (0) has fields `[f, xs, type, body, info]`; `extern` (1) has `[f, xs, type, ext]`.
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
                    has_boxed: has_boxed_version(&params, &ty, None),
                    params,
                    ty,
                    is_extern: false,
                    body_is_unreachable: body.is_scalar() && body.unbox() == 12,
                    sorry_dep: self.option_name(info)?,
                    on_values: None,
                })
            }
            1 => {
                let ext = self.extern_data(o.field(3)?)?;
                Ok(DeclSig {
                    name,
                    has_boxed: has_boxed_version(&params, &ty, Some(&ext)),
                    on_values: crate::on_values::of(&params, &ty, &ext),
                    params,
                    ty,
                    is_extern: true,
                    body_is_unreachable: false,
                    sorry_dep: None,
                })
            }
            t => err(format!("invalid Decl tag {t}")),
        }
    }

    /// The same without its body, which isn't decoded: it's `⊥` there.
    pub fn without_body<V: View>(&mut self, o: V, name: Option<Name>) -> Result<Decl> {
        match o.tag()? {
            0 => Ok(self.decl_signature(o, name)?.function()),
            _ => self.decl(o, name),
        }
    }

    /// A `Decl`, its name decoded unless the caller gives it (the name it looked the declaration up
    /// by, as [`Decoder::decl_signature`] takes it).
    pub fn decl<V: View>(&mut self, o: V, name: Option<Name>) -> Result<Decl> {
        let name = match name {
            Some(n) => n,
            None => self.name(o.field(0)?)?,
        };
        let params = self.params(o.field(1)?)?;
        let ty = self.ir_type(o.field(2)?)?;
        match o.tag()? {
            0 => {
                let body = self.body(o.field(3)?)?;
                let info = self.decl_info(o.field(4)?, &params, &body)?;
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

/// `(max_jp, max_var)` from an IR function's parameters and body: this Lean's `DeclInfo` doesn't have them.
fn body_max_indices(params: &[Param], body: &FnBody) -> (u32, u32) {
    fn walk(b: &FnBody, max_jp: &mut u32, max_var: &mut u32) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, _) => *max_var = (*max_var).max(*x),
                Instr::Jdecl(j, ps, v) => {
                    *max_jp = (*max_jp).max(*j);
                    for p in ps {
                        *max_var = (*max_var).max(p.x);
                    }
                    walk(v, max_jp, max_var);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                walk(a.body(), max_jp, max_var);
            }
        }
    }
    let mut max_jp = 0;
    let mut max_var = params.iter().map(|p| p.x).max().unwrap_or(0);
    walk(body, &mut max_jp, &mut max_var);
    (max_jp, max_var)
}

/// The names of persistent name objects, by address, for every [`Decoder`] of the process: such
/// objects are never freed, so an address names the same object until its region is released
/// with its environment (`Environment.freeRegions`; then the map answers nothing: [`ByAddr`],
/// spec 003 FR17), and each is decoded once instead of once per declaration that mentions it.
fn persistent_names() -> &'static slean_base::sync::RwLock<crate::code::ByAddr<Name>> {
    static C: slean_base::sync::OnceLock<slean_base::sync::RwLock<crate::code::ByAddr<Name>>> =
        slean_base::sync::OnceLock::new();
    C.get_or_init(|| {
        slean_base::mem::register_footprint("slean-ir's decoded names", || {
            let m = persistent_names().read().unwrap_or_else(|p| p.into_inner());
            m.footprint()
        });
        Default::default()
    })
}

/// The name decoded from the persistent `Name` object at `addr`, if one was (since regions were
/// last released): from this thread's copy first (no lock), then the process's, which fills it.
fn persistent_name(addr: usize) -> Option<Name> {
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static L1: std::cell::RefCell<crate::code::ByAddr<Name>> =
            std::cell::RefCell::new(crate::code::ByAddr::new());
    }
    if let Some(n) = L1.with_fresh(|m| m.borrow().get(addr).cloned()) {
        return Some(n);
    }
    let n = persistent_names().read().unwrap().get(addr).cloned()?;
    L1.with_fresh(|m| m.borrow_mut().insert(addr, n.clone()));
    Some(n)
}

#[cfg(test)]
mod decl_info_tests {
    use super::*;

    #[derive(Clone)]
    enum Fake {
        Scalar(usize),
        Big(Vec<u64>),
        Str(String),
        Ctor { tag: u8, fields: Vec<Fake> },
    }

    #[derive(Clone, Copy)]
    struct FakeRef<'a>(&'a Fake);

    impl View for FakeRef<'_> {
        fn is_scalar(self) -> bool {
            matches!(self.0, Fake::Scalar(_))
        }
        fn unbox(self) -> usize {
            match self.0 {
                Fake::Scalar(n) => *n,
                _ => 0,
            }
        }
        fn keeper<'k>(self) -> Keeper<'k>
        where
            Self: 'k,
        {
            Keeper::Decoder(Id::Live(self.0 as *const Fake as usize))
        }
        fn tag(self) -> Result<u8> {
            match self.0 {
                Fake::Ctor { tag, .. } => Ok(*tag),
                _ => err("not a ctor"),
            }
        }
        fn num_objs(self) -> Result<usize> {
            match self.0 {
                Fake::Ctor { fields, .. } => Ok(fields.len()),
                _ => err("not a ctor"),
            }
        }
        fn field(self, i: usize) -> Result<Self> {
            match self.0 {
                Fake::Ctor { fields, .. } => fields
                    .get(i)
                    .map(FakeRef)
                    .ok_or_else(|| DecodeError("oob".into())),
                _ => err("not a ctor"),
            }
        }
        fn ctor_u8(self, _: usize) -> Result<u8> {
            err("unused")
        }
        fn with_str<R>(self, f: impl FnOnce(&str) -> R) -> Result<R> {
            match self.0 {
                Fake::Str(s) => Ok(f(s)),
                _ => err("not a string"),
            }
        }
        fn number(self) -> Result<(bool, Vec<u64>)> {
            match self.0 {
                Fake::Big(limbs) => Ok((false, limbs.clone())),
                _ => err("not a number"),
            }
        }
        fn array(self) -> Result<Vec<Self>> {
            err("unused")
        }
    }

    fn fake_name(s: &str) -> Fake {
        Fake::Ctor {
            tag: 1,
            fields: vec![Fake::Scalar(0), Fake::Str(s.to_string())],
        }
    }

    /// spec 014 FR78: a name with a number of 2^64 or more is itself in compiled code too, not the one with the number cut
    /// to 64 bits, which may be a function as well.
    #[test]
    fn a_name_with_a_long_number_is_read_whole() {
        let numbered = |n: Fake| Fake::Ctor {
            tag: 2,
            fields: vec![fake_name("F"), n],
        };
        let mut d = Decoder::new();
        let small = numbered(Fake::Scalar(3));
        assert_eq!(d.name(FakeRef(&small)).unwrap().to_string(), "F.3");
        let below = numbered(Fake::Big(vec![u64::MAX]));
        let name = d.name(FakeRef(&below)).unwrap();
        assert_eq!(name.to_string(), "F.18446744073709551615");
        let long = numbered(Fake::Big(vec![3, 1]));
        let name = d.name(FakeRef(&long)).unwrap();
        assert_eq!(name.to_string(), "F.18446744073709551619");
        assert_ne!(name, d.name(FakeRef(&small)).unwrap());
        assert_eq!(name.mangle("l_"), "l_F_18446744073709551619_");
        assert_eq!(Name::demangle("F_18446744073709551619_"), Some(name));
    }

    /// spec 003 FR29: a constructor is read only where an object's header has room for its tag and its number of fields.
    #[test]
    fn a_constructor_fits_an_objects_header() {
        let of = |cidx, size, usize, ssize| {
            let numbers = [cidx, size, usize, ssize].map(Fake::Scalar);
            let fields = [fake_name("some")].into_iter().chain(numbers).collect();
            let i = Decoder::new().ctor_info(FakeRef(&Fake::Ctor { tag: 0, fields }));
            i.map_err(|e| e.0)
        };
        let most = crate::abi::LEAN_MAX_CTOR_SCALARS_SIZE as usize - 1;
        for (cidx, size, usize, ssize) in [
            (243, 255, 0, most),
            (0, 1, most / 8, most % 8),
            (0, 0, 0, 1),
            // (a scalar)
            (100_000, 0, 0, 0),
        ] {
            assert!(of(cidx, size, usize, ssize).is_ok());
        }
        for (cidx, size, usize, ssize) in [
            (1, 256, 0, 0),
            (1, 1 << 16, 0, 0),
            (244, 1, 0, 0),
            (256, 0, 0, 8),
            (0, 0, 0, most + 1),
            (0, 0, most / 8, most % 8 + 1),
            (0, 0, u32::MAX as usize, 0),
        ] {
            let why = of(cidx, size, usize, ssize).unwrap_err();
            assert!(
                why.starts_with("no object can be the constructor `some`"),
                "{why}"
            );
        }
        // `setTag x_1 := tag; ⊥`
        let set_tag = |tag| {
            let fields = [1, tag, 12].map(Fake::Scalar).into();
            let b = Decoder::new().body(FakeRef(&Fake::Ctor { tag: 3, fields }));
            b.map(|b| b.instrs).map_err(|e| e.0)
        };
        assert_eq!(set_tag(243), Ok(vec![Instr::SetTag(1, 243)]));
        let why = "no constructor's object has the tag 244";
        assert_eq!(set_tag(244), Err(why.into()));
    }

    /// spec 036 FR3, spec 016 FR18: a `DeclInfo` is read as this Lean has it, an `Option Name`, whichever number the object says: a
    /// structure's may be another constructor's.
    #[test]
    fn a_decl_info_is_read_as_this_lean_has_it() {
        let params = vec![Param {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        }];
        let body = FnBody {
            instrs: vec![
                Instr::Vdecl(
                    5,
                    IrType::Object,
                    Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
                ),
                Instr::Jdecl(
                    3,
                    vec![Param {
                        x: 7,
                        borrow: false,
                        ty: IrType::Object,
                    }],
                    FnBody {
                        instrs: vec![],
                        term: Terminal::Ret(Arg::Var(7)),
                    },
                ),
            ],
            term: Terminal::Jmp(3, vec![Arg::Var(5)]),
        };
        let mut d = Decoder::new();

        let foo = |tag| Fake::Ctor {
            tag,
            fields: vec![fake_name("foo")],
        };
        for (dep, name) in [
            (Fake::Scalar(0), None),
            (foo(1), Some("foo")),
            (foo(0), Some("foo")),
        ] {
            let got = d.decl_info(FakeRef(&dep), &params, &body).unwrap();
            assert_eq!(got.sorry_dep, name.map(Name::from_dotted));
            assert_eq!((got.max_jp, got.max_var), (3, 7));
        }
    }
}

#[cfg(test)]
mod persistent_name_tests {
    use super::*;

    /// spec 003 FR17: the name decoded from a persistent object's address is not given for that
    /// address once regions were released (another region's object may be there since), from the
    /// thread's copy nor the process's.
    #[test]
    fn a_persistent_name_is_not_given_for_its_address_once_regions_are_released() {
        let _regions = crate::code::regions_test_lock();
        // An address no object of this process has: never dereferenced.
        let addr = 0x7fff_0000_1230;
        let old = Name::from_dotted("Slean.Test.released.old");
        persistent_names()
            .write()
            .unwrap()
            .insert(addr, old.clone());
        assert_eq!(persistent_name(addr), Some(old.clone()));
        // Twice: the second answer is the thread's copy.
        assert_eq!(persistent_name(addr), Some(old));
        slean_base::regions::count_freed();
        assert_eq!(persistent_name(addr), None);
        let new = Name::from_dotted("Slean.Test.released.new");
        persistent_names()
            .write()
            .unwrap()
            .insert(addr, new.clone());
        assert_eq!(persistent_name(addr), Some(new));
    }
}
