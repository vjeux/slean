//! Object code: a Lean module's IR becomes an object file of a program (`lean_exe`), of a shared
//! library with C code, or of a shim ([`super::shim`]), with the C symbols and module initialization
//! functions of Lean's C backend (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.37.0).
//!
//! Differences from the C backend, none visible to Lean code:
//! - Constants other than closed terms are computed at module initialization through a
//!   once-cell (`lean_obj_once_cold`, as the C backend computes closed terms): one used earlier
//!   (by an `[init]` function) is computed then.
//! - Simple ground declarations (static objects in C) are such constants too.

use crate::code::FxMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use super::{
    Backend, Callee, Facts, Jit, JitEnv, NOTRAP, Translator, c_extern_entry, c_params, cl_ty, ops,
};
use crate::code::{FnId, intern};
use crate::fileenv::ModuleInfo;
use crate::init_order::{self, Init, Step};
use crate::name::{IrPhases, Name, module_init_fn_name};
use crate::types::*;

/// The object file of one Lean module being compiled.
pub struct Unit {
    pub(super) module: ObjectModule,
    /// spec 017 DEC-10: an object that stands for a module's C file: a program's (`lean_exe`), whose
    /// module defining Lean's `main` also defines C's ([`main_fn`]), or a library's with C code. Any
    /// other is a shim's.
    executable: bool,
    /// spec 048 FR5: `SLEAN_TUNE=reuse-cells=1`, for an executable.
    reuses_cells: bool,
    /// Constants of this module that compiled code reads.
    consts: FxMap<FnId, LocalConst>,
    /// Data objects declared, by symbol.
    data: FxMap<String, DataId>,
    /// Read-only C strings (literals), by contents.
    cstrings: FxMap<String, DataId>,
    /// Unwind information of the functions defined.
    #[allow(dead_code)]
    pub(super) unwind: Vec<(FuncId, cranelift_codegen::isa::unwind::systemv::UnwindInfo)>,
    #[cfg(windows)]
    pub(super) win_unwind: Vec<(
        FuncId,
        usize,
        cranelift_codegen::isa::unwind::winx64::UnwindInfo,
    )>,
    /// Variables holding this module's string and big-number literals, by contents: built once,
    /// persistent ([`define_literal_init`]), as the interpreter uses the IR's own literal objects
    /// and allocates nothing for them.
    lits: FxMap<String, DataId>,
    lit_values: Vec<(DataId, LitVal)>,
    /// The once-guarded function building them, declared at the first literal ([`Jit::literals_once`]):
    /// its result variable, its once-cell and the function.
    lits_once: Option<(DataId, DataId, FuncId)>,
}

/// A constant (nullary declaration) defined by this module.
#[derive(Clone)]
struct LocalConst {
    /// The variable holding its value.
    value: DataId,
    /// The functions computing it once, unless an `[init]` initializer sets it: its once cell is
    /// in its variable, after the value ([`ONCE_CELL`]).
    once: Option<Once>,
    ty: IrType,
    /// spec 015 FR56: its value when its body builds it from literals alone.
    ground: Option<Ground>,
}

/// spec 015 FR57: how a constant this object computes once is computed: its initializer (its body),
/// and its cold function, which the code reading it calls directly the first time and which runs
/// the initializer under the once cell (`lean_*_once_cold`), so that the code reading it refers to
/// one address, its variable's.
#[derive(Clone, Copy)]
struct Once {
    init: FuncId,
    cold: FuncId,
}

/// spec 015 FR57: the offset of a once-computed constant's once cell (`lean_once_cell_t`, 8 bytes)
/// in its 16-byte variable, after the value.
const ONCE_CELL: i32 = 8;

/// spec 015 FR56: the value of a constant whose body builds it from literals, constructors and
/// other such constants alone (Lean's `SimpleGroundExpr`, which Lean's compiler keeps in no file):
/// a tagged scalar, or a persistent object (`m_rc` 0, which no reference count touches) laid out
/// in the unit's data as Lean's C code lays out its static initializers, read as its address
/// rather than through a once-cell.
#[derive(Clone, Copy)]
enum Ground {
    Scalar(u64),
    Object(DataId),
}

/// A value of a ground constant's body: a tagged scalar, an unboxed literal (which only `box`
/// reads), an object of the body ([`GroundNode`]), or another ground constant's value.
#[derive(Clone, Copy)]
enum GroundVal {
    Tagged(u64),
    Raw(u64),
    Node(usize),
    Const(Ground),
}

/// An object a ground constant's body builds: a constructor with object fields alone, or a
/// string.
enum GroundNode {
    Ctor { tag: u8, fields: Vec<GroundVal> },
    Str(String),
}

/// The value the body of the constant `d` builds, as the objects it makes and its result, when it
/// builds it from literals, constructors without scalar fields, boxed small literals and the
/// constants `known` has the values of; `None` for any other body.
fn ground_body(d: &Decl, known: &FxMap<FnId, Ground>) -> Option<(Vec<GroundNode>, GroundVal)> {
    let Decl::Fdecl {
        params, ty, body, ..
    } = d
    else {
        return None;
    };
    if !params.is_empty() || ty.is_scalar() {
        return None;
    }
    let tagged =
        |n: u64| (n <= crate::facts::MAX_SMALL as u64).then(|| GroundVal::Tagged((n << 1) | 1));
    let mut vals: FxMap<VarId, GroundVal> = FxMap::default();
    let mut nodes = Vec::new();
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, t, e) => {
                let v = match e {
                    Expr::Ctor(ci, args) if ci.usize == 0 && ci.ssize == 0 => {
                        if ci.size == 0 {
                            tagged(ci.cidx as u64)?
                        } else {
                            let fields = args
                                .iter()
                                .map(|a| match a {
                                    Arg::Erased => Some(GroundVal::Tagged(1)),
                                    Arg::Var(y) => match vals.get(y)? {
                                        GroundVal::Raw(_) => None,
                                        v => Some(*v),
                                    },
                                })
                                .collect::<Option<Vec<_>>>()?;
                            if fields.len() != ci.size as usize
                                || fields.len() > u8::MAX as usize
                                || ci.cidx > u8::MAX as u32
                            {
                                return None;
                            }
                            nodes.push(GroundNode::Ctor {
                                tag: ci.cidx as u8,
                                fields,
                            });
                            GroundVal::Node(nodes.len() - 1)
                        }
                    }
                    Expr::Lit(LitVal::Str(s), _) => {
                        nodes.push(GroundNode::Str(s.clone()));
                        GroundVal::Node(nodes.len() - 1)
                    }
                    Expr::Lit(LitVal::Num(Nat::Small(n)), _) if t.is_scalar() => GroundVal::Raw(*n),
                    Expr::Lit(LitVal::Num(Nat::Small(n)), _) => tagged(*n)?,
                    Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, y) => {
                        match vals.get(y)? {
                            GroundVal::Raw(n) => tagged(*n)?,
                            _ => return None,
                        }
                    }
                    Expr::Fap(c, args) if args.is_empty() => {
                        GroundVal::Const(*known.get(&intern(c))?)
                    }
                    _ => return None,
                };
                vals.insert(*x, v);
            }
            // A ground value is persistent: counting its references does nothing.
            Instr::Inc { x, .. } if vals.contains_key(x) => {}
            _ => return None,
        }
    }
    let Terminal::Ret(Arg::Var(r)) = &body.term else {
        return None;
    };
    match vals.get(r)? {
        GroundVal::Raw(_) => None,
        v => Some((nodes, *v)),
    }
}

/// Lays out the objects of a ground constant's body (`sym`'s) in the unit's data, as persistent
/// objects whose object fields point to each other and to other ground constants' objects
/// (`lean_ctor_object`, `lean_string_object`, with the headers Lean's C code gives its static
/// initializers); the constant's value.
fn emit_ground(
    jit: &mut Jit,
    sym: &str,
    nodes: &[GroundNode],
    root: GroundVal,
) -> Result<Ground, String> {
    let mut ids: Vec<DataId> = Vec::with_capacity(nodes.len());
    for (k, node) in nodes.iter().enumerate() {
        let name = format!("_slean_ground_{sym}_{k}");
        let id = jit
            .m()
            .declare_data(&name, Linkage::Local, true, false)
            .map_err(|e| format!("{name}: {e}"))?;
        let mut d = DataDescription::new();
        match node {
            GroundNode::Ctor { tag, fields } => {
                let size = 8 + 8 * fields.len();
                let mut bytes = vec![0u8; size];
                bytes[4..6].copy_from_slice(&(size as u16).to_le_bytes());
                bytes[6] = fields.len() as u8;
                bytes[7] = *tag;
                for (i, f) in fields.iter().enumerate() {
                    if let GroundVal::Tagged(b) | GroundVal::Const(Ground::Scalar(b)) = f {
                        bytes[8 + 8 * i..16 + 8 * i].copy_from_slice(&b.to_le_bytes());
                    }
                }
                d.define(bytes.into_boxed_slice());
                for (i, f) in fields.iter().enumerate() {
                    let target = match f {
                        GroundVal::Node(j) => ids[*j],
                        GroundVal::Const(Ground::Object(o)) => *o,
                        _ => continue,
                    };
                    let gv = jit.m().declare_data_in_data(target, &mut d);
                    d.write_data_addr((8 + 8 * i) as u32, gv, 0);
                }
            }
            GroundNode::Str(s) => {
                let len = s.len() + 1;
                let mut bytes = vec![0u8; 32 + len];
                bytes[7] = LEAN_STRING_TAG;
                bytes[8..16].copy_from_slice(&(len as u64).to_le_bytes());
                bytes[16..24].copy_from_slice(&(len as u64).to_le_bytes());
                bytes[24..32].copy_from_slice(&(s.chars().count() as u64).to_le_bytes());
                bytes[32..32 + s.len()].copy_from_slice(s.as_bytes());
                d.define(bytes.into_boxed_slice());
            }
        }
        d.set_align(8);
        jit.m()
            .define_data(id, &d)
            .map_err(|e| format!("{name}: {e}"))?;
        ids.push(id);
    }
    Ok(match root {
        GroundVal::Tagged(b) => Ground::Scalar(b),
        GroundVal::Node(j) => Ground::Object(ids[j]),
        GroundVal::Const(g) => g,
        GroundVal::Raw(_) => return Err(format!("{sym}: an unboxed ground value")),
    })
}

/// `LeanString`, the tag of string objects.
const LEAN_STRING_TAG: u8 = 249;

/// Whether `f` is a closed term (`_closed_<n>`, see `Lean.Compiler.ClosedTermCache`): local to
/// its module and computed on first use. That of a name with macro scopes, an `initialize`'s, has
/// them after it (`initFn._closed_0._@.M.1._hygCtx._hyg.2`); that of a function made for one has them
/// before (`each._at_.initFn._@.M.1._hygCtx._hyg.2._spec_1._closed_0`).
pub(crate) fn is_closed_term(f: &Name) -> bool {
    use crate::name::Comp;
    let closed = |c: Option<&Comp>| matches!(c, Some(Comp::Str(s)) if s.starts_with("_closed"));
    let comps = f.comps();
    let scopes = (comps.iter()).rposition(|c| matches!(c, Comp::Str(s) if &**s == "_@"));
    closed(comps.last()) || scopes.is_some_and(|at| closed(comps[..at].last()))
}

/// The bytes of a value of type `t` in a variable.
fn size_of(t: &IrType) -> usize {
    match cl_ty(t) {
        types::I8 => 1,
        types::I16 => 2,
        types::I32 | types::F32 => 4,
        _ => 8,
    }
}

/// The runtime's once function for values of type `t` (`lean_obj_once_cold`, ...).
fn once_fn(t: &IrType) -> &'static str {
    match t {
        IrType::UInt8 => "lean_uint8_once_cold",
        IrType::UInt16 => "lean_uint16_once_cold",
        IrType::UInt32 => "lean_uint32_once_cold",
        IrType::UInt64 => "lean_uint64_once_cold",
        IrType::USize => "lean_usize_once_cold",
        IrType::Float => "lean_float_once_cold",
        IrType::Float32 => "lean_float32_once_cold",
        _ => "lean_obj_once_cold",
    }
}

impl Jit {
    fn unit(&mut self) -> &mut Unit {
        match &mut self.backend {
            Backend::Aot(u) => u,
            Backend::Jit { .. } => unreachable!("not compiling an object file"),
        }
    }

    /// Whether this compiles an executable's object (spec 017 DEC-10, [`Unit::executable`]).
    pub(super) fn executable(&self) -> bool {
        matches!(&self.backend, Backend::Aot(u) if u.executable)
    }

    /// spec 048 FR5: whether a function's new objects are written into the cells it frees.
    pub(super) fn reuses_cells(&self) -> bool {
        matches!(&self.backend, Backend::Aot(u) if u.reuses_cells)
    }

    /// How object code calls `f`, which this module does not define: by its C symbol, which
    /// the module defining it, the runtime or Lean's libraries provide when the code is loaded.
    pub(super) fn aot_callee(&mut self, f: &Name, decl: Signature) -> Result<Callee, String> {
        if let Some(ext) = decl.ext() {
            match c_extern_entry(ext) {
                Some(ExternEntry::Standard(_, sym)) => {
                    let executable = self.unit().executable;
                    let stem = self.env.symbol_stem(f);
                    let bsym = crate::name::mangled_boxed_name(&stem);
                    // As the interpreter's error when it is called (`call` in ir_interpreter.cpp).
                    let missing = format!(
                        "Could not find native implementation of external declaration '{f}' (symbols '{bsym}' or '{stem}').\nFor declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`."
                    );
                    // spec 003 FR26: a user's extern is C code. Whether the function it names has the
                    // types it is declared with here, only the C compiler can say.
                    if !self.env.stock_links(f) {
                        return match executable {
                            true => Err(format!("the extern {f} is C code")),
                            false => Ok(Callee::Missing(missing)),
                        };
                    }
                    if ops::has_inline(sym) {
                        return Ok(Callee::Inline {
                            cname: sym.clone(),
                            decl,
                        });
                    }
                    // A C function: exported by the runtime, else (a static-inline function of
                    // `lean.h` without an inline lowering in `ops`) the boxed wrapper Lean's
                    // libraries compiled for the extern, else (Lake's own) the linker's to bind.
                    if crate::abi::lookup_native(sym).is_null() {
                        if !crate::abi::lookup_declared(&bsym).is_null() {
                            let n = decl.params().len();
                            let mut sig = self.m().make_signature();
                            if n > crate::abi::LEAN_CLOSURE_MAX_ARGS {
                                sig.params.push(AbiParam::new(types::I64));
                            } else {
                                sig.params.extend((0..n).map(|_| AbiParam::new(types::I64)));
                            }
                            sig.returns.push(AbiParam::new(types::I64));
                            self.means(&bsym, false);
                            let func = self.declare_import(&bsym, &sig)?;
                            return Ok(Callee::Boxed { func, decl });
                        }
                        if !executable || sym.starts_with("lean_") {
                            return Ok(Callee::Missing(missing));
                        }
                    }
                    let sig = self.signature(&decl, true);
                    self.means(sym, false);
                    let func = self.declare_import(sym, &sig)?;
                    return Ok(Callee::Direct {
                        func,
                        decl,
                        extern_c: true,
                    });
                }
                _ => {
                    return Err(format!(
                        "extern {f}: no C implementation this compiler emits"
                    ));
                }
            }
        }
        let sym = self.c_name(&decl);
        self.means_exported(f, &sym);
        let sig = self.signature(&decl, false);
        let func = self.declare_import(&sym, &sig)?;
        Ok(Callee::Direct {
            func,
            decl,
            extern_c: false,
        })
    }

    /// Declares a data object of `size` bytes.
    fn declare_data(
        &mut self,
        sym: &str,
        linkage: Linkage,
        size: usize,
        define: bool,
    ) -> Result<DataId, String> {
        if let Some(&id) = self.unit().data.get(sym) {
            return Ok(id);
        }
        let u = self.unit();
        let id = u
            .module
            .declare_data(sym, linkage, true, false)
            .map_err(|e| format!("{sym}: {e}"))?;
        if define {
            let mut d = DataDescription::new();
            d.define_zeroinit(size);
            d.set_align(8);
            u.module
                .define_data(id, &d)
                .map_err(|e| format!("{sym}: {e}"))?;
        }
        u.data.insert(sym.to_string(), id);
        Ok(id)
    }

    /// A read-only, NUL-terminated copy of `s`.
    pub(super) fn cstring(&mut self, s: &str) -> Result<DataId, String> {
        if let Some(&id) = self.unit().cstrings.get(s) {
            return Ok(id);
        }
        let u = self.unit();
        let n = u.cstrings.len();
        let id = u
            .module
            .declare_data(&format!("_slean_str_{n}"), Linkage::Local, false, false)
            .map_err(|e| e.to_string())?;
        let mut bytes = s.as_bytes().to_vec();
        bytes.push(0);
        let mut d = DataDescription::new();
        d.define(bytes.into_boxed_slice());
        u.module.define_data(id, &d).map_err(|e| e.to_string())?;
        u.cstrings.insert(s.to_string(), id);
        Ok(id)
    }

    /// The once-cell and function building this module's literals ([`define_literal_init`]), which
    /// every use of a literal and every initializer of the module run first: built at their first
    /// use when no initializer ran (spec 015 FR33: a shim's, which a plain program never runs).
    fn literals_once(&mut self) -> Result<(DataId, DataId, FuncId), String> {
        if let Some(l) = self.unit().lits_once {
            return Ok(l);
        }
        let value = self.declare_data("_slean_literals_built", Linkage::Local, 8, true)?;
        let cell = self.declare_data("_slean_literals_once", Linkage::Local, 8, true)?;
        let mut sig = self.m().make_signature();
        sig.returns.push(AbiParam::new(types::I8));
        let sym = "_slean_literals_init";
        let func = self
            .m()
            .declare_function(sym, Linkage::Local, &sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        let l = (value, cell, func);
        self.unit().lits_once = Some(l);
        Ok(l)
    }

    /// The variable holding the literal `v` (a string, or a number that is an object beyond a
    /// boxed scalar), built by [`Jit::literals_once`]'s function.
    fn literal_slot(&mut self, v: &LitVal) -> Result<DataId, String> {
        let key = match v {
            LitVal::Str(s) => format!("s{s}"),
            LitVal::Num(n) => format!("n{}", n.to_decimal()),
        };
        if let Some(&id) = self.unit().lits.get(&key) {
            return Ok(id);
        }
        let n = self.unit().lit_values.len();
        let id = self.declare_data(&format!("_slean_lit_{n}"), Linkage::Local, 8, true)?;
        let u = self.unit();
        u.lits.insert(key, id);
        u.lit_values.push((id, v.clone()));
        Ok(id)
    }
}

impl Translator<'_, '_> {
    /// The address of data object `id`: one reference to it per function (spec 015 FR57).
    pub(super) fn data_addr(&mut self, id: DataId) -> ir::Value {
        let gv = match self.gvs.get(&id) {
            Some(&gv) => gv,
            None => {
                let gv = self.jit.m().declare_data_in_func(id, self.b.func);
                self.gvs.insert(id, gv);
                gv
            }
        };
        self.b.ins().symbol_value(types::I64, gv)
    }

    /// The value of constant `f` in object code: through its once-cell for this module's
    /// constants (computed then, at module initialization, or on first use for closed terms),
    /// else the variable of the module that defines it (initialized before this one).
    pub(super) fn aot_constant(&mut self, f: &Name, t: &IrType) -> Result<ir::Value, String> {
        let ty = cl_ty(t);
        let id = intern(f);
        if let Some(c) = self.jit.unit().consts.get(&id).cloned() {
            match c.ground {
                Some(Ground::Object(o)) => return Ok(self.data_addr(o)),
                Some(Ground::Scalar(b)) => return Ok(self.b.ins().iconst(ty, b as i64)),
                None => {}
            }
            let Some(once) = c.once else {
                let value = self.data_addr(c.value);
                return Ok(self.b.ins().load(ty, NOTRAP, value, 0));
            };
            return Ok(self.once_local(c.value, once, &c.ty));
        }
        let Some(decl) = self.jit.env.signature(f) else {
            // `load` in ir_interpreter.cpp: `lookup_symbol` raises the error.
            self.throw_in_object(&format!("(interpreter) unknown declaration '{f}'"))?;
            // Not reached: the error unwinds.
            return Ok(match ty {
                types::F64 => self.b.ins().f64const(0.0),
                types::F32 => self.b.ins().f32const(0.0),
                _ => self.b.ins().iconst(ty, 0),
            });
        };
        if is_closed_term(f) {
            return Err(format!("closed term {f} of another module"));
        }
        let sym = self.jit.c_name(&decl);
        let data = self.jit.declare_data(&sym, Linkage::Import, 8, false)?;
        let addr = self.data_addr(data);
        Ok(self.b.ins().load(ty, NOTRAP, addr, 0))
    }

    /// spec 015 FR48: whether `f` is a constant this object computes once (its once cell and
    /// initializer), whose read [`Translator::get`] defers to the variable's uses.
    pub(super) fn once_constant(&mut self, f: &Name) -> bool {
        self.jit.is_aot()
            && self
                .jit
                .unit()
                .consts
                .get(&intern(f))
                .is_some_and(|c| c.once.is_some())
    }

    /// The value of `f`, a constant this object computes once ([`Self::once_constant`]), read
    /// here.
    pub(super) fn once_constant_value(&mut self, f: &Name) -> Option<ir::Value> {
        let c = self.jit.unit().consts.get(&intern(f)).cloned()?;
        let once = c.once?;
        Some(self.once_local(c.value, once, &c.ty))
    }

    /// `lean_*_once(&value, &cell, init)`: the value, computed by `init` the first time.
    fn once(&mut self, value: ir::Value, cell: DataId, init: FuncId, t: &IrType) -> ir::Value {
        let ty = cl_ty(t);
        let cell = self.data_addr(cell);
        // spec 015 FR38: `lean_once_cell_t.state`, at the cell's start
        let state = super::acquire_flag(&mut self.b, types::I32, cell);
        let ready = self
            .b
            .ins()
            .icmp_imm_s(ir::condcodes::IntCC::Equal, state, 1);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(slow);
        self.b.ins().brif(ready, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let v = self.b.ins().load(ty, NOTRAP, value, 0);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let fr = self.func_ref(init);
        let fp = self.b.ins().func_addr(types::I64, fr);
        let v = self
            .c_call(
                once_fn(t),
                &[types::I64, types::I64, types::I64],
                ty,
                &[value, cell, fp],
            )
            .unwrap();
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// spec 015 FR57: the value of the constant whose variable is `value`, computed once
    /// ([`Once`]): the value its variable holds once the once cell after it ([`ONCE_CELL`]) says it
    /// is computed, else the one its cold function computes, called directly: one address for both
    /// reads, and none other in the code reading it.
    fn once_local(&mut self, value: DataId, once: Once, t: &IrType) -> ir::Value {
        let ty = cl_ty(t);
        let base = self.data_addr(value);
        let cell = self.b.ins().iadd_imm_s(base, ONCE_CELL as i64);
        // spec 015 FR38: `lean_once_cell_t.state`, at the cell's start
        let state = super::acquire_flag(&mut self.b, types::I32, cell);
        let ready = self
            .b
            .ins()
            .icmp_imm_s(ir::condcodes::IntCC::Equal, state, 1);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.set_cold_block(slow);
        self.b.ins().brif(ready, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let v = self.b.ins().load(ty, NOTRAP, base, 0);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let fr = self.func_ref(once.cold);
        let call = self.b.ins().call(fr, &[]);
        let v = self.b.inst_results(call)[0];
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// This module's literals built: `lean_uint8_once(&built, &cell, init)` over
    /// [`Jit::literals_once`]'s function, a load and a branch once they are.
    pub(super) fn literals_built(&mut self) -> Result<(), String> {
        let (value, cell, init) = self.jit.literals_once()?;
        let value = self.data_addr(value);
        let _ = self.once(value, cell, init, &IrType::UInt8);
        Ok(())
    }

    /// A literal in object code, built as the C backend builds it (`emitLit`).
    pub(super) fn aot_lit(&mut self, v: &LitVal, t: &IrType) -> Result<ir::Value, String> {
        let ty = cl_ty(t);
        match v {
            // Built once, persistent (so `inc`/`dec` skip it).
            LitVal::Str(_) => {
                let slot = self.jit.literal_slot(v)?;
                self.literals_built()?;
                let addr = self.data_addr(slot);
                Ok(self.b.ins().load(types::I64, NOTRAP, addr, 0))
            }
            LitVal::Num(n) if !t.is_scalar() => match n {
                Nat::Small(v) if *v < 1 << 32 => {
                    Ok(self.b.ins().iconst(types::I64, ((*v as i64) << 1) | 1))
                }
                _ => {
                    let slot = self.jit.literal_slot(v)?;
                    self.literals_built()?;
                    let addr = self.data_addr(slot);
                    Ok(self.b.ins().load(types::I64, NOTRAP, addr, 0))
                }
            },
            LitVal::Num(_) => {
                let bits = crate::code::literal_bits(v, crate::code::ty(t)?)?;
                Ok(match ty {
                    types::F64 => self.b.ins().f64const(f64::from_bits(bits)),
                    types::F32 => self.b.ins().f32const(f32::from_bits(bits as u32)),
                    _ => self.b.ins().iconst(ty, bits as i64),
                })
            }
        }
    }
}

/// Statistics of a compiled module.
#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub functions: usize,
    pub constants: usize,
}

/// Compiles the IR of module `info` (declarations from `env`) to an object file at `out`, for a
/// program (`lean_exe`) or a shared library with C code (spec 017 DEC-10): the linker binds its
/// modules to each other, and the module defining Lean's `main` defines C's, as Lean's C backend
/// does (`emitMainFn`).
pub fn compile_executable_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
    order: Order<'_>,
) -> Result<Stats, String> {
    compile_module(env, info, order, out, None, true)
}

/// What says the order in which a module's initializer runs its declarations (spec 015 FR82).
#[derive(Clone, Copy)]
pub enum Order<'a> {
    /// The module's C.
    C(&'a str),
    /// Its other files. They do not always: the module cannot be compiled then.
    Files,
}

impl Order<'_> {
    /// What each initializer of `info`'s module does: one for each of its phases.
    pub fn plan(
        self,
        env: &dyn JitEnv,
        info: &ModuleInfo,
    ) -> Result<Vec<(IrPhases, Vec<Step>)>, String> {
        let phases: &[IrPhases] = if info.is_module {
            &[IrPhases::Runtime, IrPhases::Comptime]
        } else {
            &[IrPhases::All]
        };
        let plan = |&p: &IrPhases| Ok((p, self.steps(env, info, p)?));
        phases.iter().map(plan).collect()
    }

    /// What the initializer of `info`'s module for `phases` does.
    fn steps(
        self,
        env: &dyn JitEnv,
        info: &ModuleInfo,
        phases: IrPhases,
    ) -> Result<Vec<Step>, String> {
        let init = module_init_fn_name(&info.name, info.package.as_deref(), phases);
        let mine = |d: &&Name| {
            phases == IrPhases::All || (phases == IrPhases::Comptime) == info.meta.contains(d)
        };
        let inits: Vec<&Init> = info.inits.iter().filter(|(d, _, _)| mine(&d)).collect();
        let constant = |d: &&Name| {
            let code = env.body(d);
            !is_closed_term(d)
                && !inits.iter().any(|(i, _, _)| i == *d)
                && matches!(code.as_deref(), Some(Decl::Fdecl { params, .. }) if params.is_empty())
        };
        let mut consts: Vec<Name> = (info.decls.iter().filter(mine).filter(constant))
            .cloned()
            .collect();
        consts.sort_by_cached_key(|d| d.to_string());
        if let Order::C(c) = self {
            let symbol = |d: &Name| env.export_name(d).unwrap_or_else(|| env.symbol_stem(d));
            let decls: FxMap<String, &Name> = info.decls.iter().map(|d| (symbol(d), d)).collect();
            let steps = init_order::in_c(c, &init)?;
            let steps = init_order::named(&steps, &|s| decls.get(s).copied().cloned())?;
            // (made of literals alone, a constant is data in C, which other C can read at once)
            let data = init_order::data_in_c(c);
            let data = consts
                .into_iter()
                .filter(|d| data.contains(&*symbol(d)))
                .map(Step::Compute);
            return Ok(data.chain(steps.iter().cloned()).collect());
        }
        let impure = |c: &Name| init_order::impure(c, &|f| env.body(f), &|d| of_package(env, d));
        let at = env.places(&info.name)?;
        init_order::listed(&inits, consts, &at, &impure)
    }
}

/// spec 046 FR7: the unit's calls passing a closure capturing nothing call copies of their
/// callees specialized on it ([`crate::conv::closure_spec`]), and the copies' own calls in turn (a
/// copy may close over another copy, capturing nothing now), a few rounds; `funcs` and `overlay`
/// take the rewritten functions and the copies, `copies` the copies.
fn closure_specialize(
    funcs: &mut Vec<Arc<Decl>>,
    overlay: &mut FxMap<Name, Arc<Decl>>,
    copies: &mut Vec<Arc<Decl>>,
    env: &dyn JitEnv,
) {
    use crate::conv::closure_spec::{CopyNames, plan};
    let mut round: Vec<Arc<Decl>> = funcs.clone();
    let declared = |f: &Name| env.signature(f).is_some();
    let mut names = CopyNames::new(&declared);
    for _ in 0..3 {
        let decl = |f: &Name| overlay.get(f).cloned().or_else(|| env.body(f));
        let spec = plan(&round, &decl, &mut names);
        if spec.rewritten.is_empty() && spec.copies.is_empty() {
            break;
        }
        for d in funcs.iter_mut() {
            if let Some(rw) = spec.rewritten.get(d.name()) {
                *d = Arc::new(rw.clone());
                overlay.insert(d.name().clone(), d.clone());
            }
        }
        for d in copies.iter_mut() {
            if let Some(rw) = spec.rewritten.get(d.name()) {
                *d = Arc::new(rw.clone());
            }
        }
        round = funcs
            .iter()
            .filter(|d| spec.rewritten.contains_key(d.name()))
            .cloned()
            .collect();
        for c in spec.copies {
            if copies.iter().any(|d| d.name() == c.name()) {
                continue;
            }
            let c = Arc::new(c);
            overlay.insert(c.name().clone(), c.clone());
            funcs.push(c.clone());
            copies.push(c.clone());
            round.push(c);
        }
    }
}

/// The signature of `f` as the unit has it now (the first of `made` holding it: a pass's rewrite of a
/// function, or a copy it made), else as `env` gives it.
fn signature_in(made: &[&FxMap<Name, Arc<Decl>>], f: &Name, env: &dyn JitEnv) -> Option<Signature> {
    match made.iter().find_map(|m| m.get(f)) {
        Some(d) => Some(Signature::new(d.clone())),
        None => env.signature(f),
    }
}

/// Whether a package declares `d`, not Lean: the package of the module that declares it, as the
/// symbol of its name says (`mkPackageSymbolPrefix`: `lp_<pkg>_`), not the symbol `@[export]` gives it.
fn of_package(env: &dyn JitEnv, d: &impl Callable) -> bool {
    env.symbol_stem(d.name()).starts_with("lp_")
}

/// The object of module `info` at `out`; `batch_summary`: the escape summary of the batch it compiles in
/// (spec 015 FR24).
fn compile_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    order: Order<'_>,
    out: &Path,
    batch_summary: Option<Arc<super::escape::Summary>>,
    executable: bool,
) -> Result<Stats, String> {
    let plan = order.plan(&*env, &info)?;
    let isa = super::host_isa(true)?;
    let mut builder = ObjectBuilder::new(isa, info.name.to_string(), default_libcall_names())
        .map_err(|e| e.to_string())?;
    // The `.eh_frame` is written by `write_eh_frame`, with PC-relative function addresses.
    builder.unwind_info(false);
    let module = ObjectModule::new(builder);
    let mut jit = Jit {
        ctx: module.make_context(),
        backend: Backend::Aot(Box::new(Unit {
            module,
            executable,
            reuses_cells: executable && slean_base::tune("reuse-cells") == Some(1u32),
            consts: FxMap::default(),
            data: FxMap::default(),
            cstrings: FxMap::default(),
            lits: FxMap::default(),
            lit_values: Vec::new(),
            lits_once: None,
            unwind: Vec::new(),
            #[cfg(windows)]
            win_unwind: Vec::new(),
        })),
        fctx: FunctionBuilderContext::new(),
        env: env.clone(),
        funcs: FxMap::default(),
        rt: FxMap::default(),
        defined: FxMap::default(),
        named: FxMap::default(),
        caller: None,
        inline_rc: true,
        counts_runs: false,
        counter: None,
        hb_helper: None,
        throw_helper: None,
        static_closures: FxMap::default(),
        tail_helpers: FxMap::default(),
        mv: FxMap::default(),
        mv_returns: None,
        stack_ctors: Default::default(),
        stack_checks: Default::default(),
        alloc_charges: Default::default(),
        meant: Default::default(),
        two_meanings: None,
        cells: Default::default(),
    };
    let mut stats = Stats::default();
    // The declarations the module's initializers always set ([`init_fn`]).
    let set: crate::code::FxSet<&Name> = (plan.iter().flat_map(|(_, steps)| steps))
        .filter_map(|s| match s {
            Step::Run { decl, by } if !by.is_anonymous() => Some(decl),
            _ => None,
        })
        .collect();
    // Declarations first, so that bodies can refer to any of them.
    let mut funcs = Vec::new();
    let mut consts = Vec::new();
    // spec 015 FR57: the cold functions of the constants computed once, defined with their
    // initializers.
    let mut colds: Vec<(Name, DataId, Once, IrType, ir::Signature)> = Vec::new();
    // spec 015 FR56: the constants whose bodies build them from literals alone, laid out as static
    // data, each once the constants it reads are (a pass over the others until none is added);
    // never one an initializer sets.
    let inits: crate::code::FxSet<&Name> = info.inits.iter().map(|(d, _, _)| d).collect();
    let mut grounds: FxMap<FnId, Ground> = FxMap::default();
    loop {
        let mut added = false;
        for n in &info.decls {
            if inits.contains(n) || grounds.contains_key(&intern(n)) {
                continue;
            }
            let Some(d) = env.body(n) else {
                continue;
            };
            if let Some((nodes, root)) = ground_body(&d, &grounds) {
                let sym = jit.c_name(&*d);
                let g = emit_ground(&mut jit, &sym, &nodes, root)?;
                grounds.insert(intern(n), g);
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    for n in &info.decls {
        let d = env
            .body(n)
            .ok_or_else(|| format!("{}: no IR for {n}", info.name))?;
        if !matches!(&*d, Decl::Fdecl { .. }) {
            continue;
        }
        if d.params().is_empty() {
            let ty = d.result_type().clone();
            let sym = jit.c_name(&*d);
            let closed = is_closed_term(n);
            let linkage = if closed {
                Linkage::Local
            } else {
                Linkage::Export
            };
            if let Some(&g) = grounds.get(&intern(n)) {
                // Its variable, which other modules read, holds the value from the start.
                let value = jit.declare_data(&sym, linkage, size_of(&ty), false)?;
                let mut desc = DataDescription::new();
                match g {
                    Ground::Scalar(b) => desc.define(b.to_le_bytes().to_vec().into_boxed_slice()),
                    Ground::Object(o) => {
                        // Bytes, not zero-fill: zero-filled data goes to `.bss`, which holds no
                        // relocation, and the address was dropped (the variable read null).
                        desc.define(vec![0u8; 8].into_boxed_slice());
                        let gv = jit.m().declare_data_in_data(o, &mut desc);
                        desc.write_data_addr(0, gv, 0);
                    }
                }
                desc.set_align(8);
                jit.m()
                    .define_data(value, &desc)
                    .map_err(|e| format!("{sym}: {e}"))?;
                jit.unit().consts.insert(
                    intern(n),
                    LocalConst {
                        value,
                        once: None,
                        ty,
                        ground: Some(g),
                    },
                );
                stats.constants += 1;
                continue;
            }
            // One no initializer always sets is computed from its body, when used or by the module's
            // initializer (its once cell after its value in its variable, spec 015 FR57).
            let computed = !set.contains(n);
            let size = if computed { 16 } else { size_of(&ty) };
            let value = jit.declare_data(&sym, linkage, size, true)?;
            let once = if computed {
                let mut sig = jit.m().make_signature();
                sig.returns.push(super::abi_param(&ty));
                let init = jit
                    .m()
                    .declare_function(&format!("_init_{sym}"), Linkage::Local, &sig)
                    .map_err(|e| e.to_string())?;
                let cold = jit
                    .m()
                    .declare_function(&format!("_slean_cold_{sym}"), Linkage::Local, &sig)
                    .map_err(|e| e.to_string())?;
                consts.push((d.clone(), init, sig.clone()));
                colds.push((n.clone(), value, Once { init, cold }, ty.clone(), sig));
                Some(Once { init, cold })
            } else {
                None
            };
            jit.unit().consts.insert(
                intern(n),
                LocalConst {
                    value,
                    once,
                    ty,
                    ground: None,
                },
            );
            stats.constants += 1;
        } else {
            jit.declare_defined(&d, Linkage::Export)?;
            funcs.push(d);
        }
    }
    // The functions the passes below rewrote or copied, for whoever asks for a function's body.
    let mut overlay_decls: FxMap<Name, Arc<Decl>> = FxMap::default();
    // spec 046 FR11: a read of a constant whose value is a small scalar built from literals is
    // that literal.
    for d in funcs.iter_mut() {
        if let Some(rw) = crate::conv::scalar_const::fold(d, &|f: &Name| env.body(f)) {
            *d = Arc::new(rw);
            overlay_decls.insert(d.name().clone(), d.clone());
        }
    }
    // spec 046 FR7: in an executable, a call passing a closure capturing nothing calls a copy of
    // its callee specialized on it.
    let mut closure_copies: Vec<Arc<Decl>> = Vec::new();
    if executable {
        closure_specialize(&mut funcs, &mut overlay_decls, &mut closure_copies, &*env);
    }
    if !overlay_decls.is_empty() {
        jit.env = Arc::new(crate::opt::OverlayEnv::new(
            jit.env.clone(),
            overlay_decls.clone(),
        ));
    }
    for c in &closure_copies {
        jit.declare_defined(c, Linkage::Local)?;
    }
    // spec 015 FR23: small callees of this module inlined.
    let module_fns: crate::code::FxSet<&Name> = info.decls.iter().collect();
    // spec 015 FR24, FR25: which borrowed parameters of this module's own compiled functions never
    // let an argument escape, and the constructors passed only to those, kept on the stack.
    let summary = if let Some(s) = batch_summary {
        s
    } else {
        Arc::new(super::escape::analyze(&funcs, &|f: &Name| {
            signature_in(&[&overlay_decls], f, &*env)
        }))
    };
    // Each function's body as the passes above left it, for `inline_calls_charging` and
    // `stack_alloc::plan` (`env.body` gives it as Lean compiled it).
    let all_funcs_map: FxMap<Name, Arc<Decl>> = funcs
        .iter()
        .map(|d| (d.name().clone(), d.clone()))
        .collect();
    struct PreparedFn {
        decl: Arc<Decl>,
        alloc_charges: crate::code::FxSet<crate::types::VarId>,
        stack_ctors: crate::code::FxSet<crate::types::VarId>,
        stack_checks: crate::code::FxSet<crate::types::VarId>,
    }
    let mut prepared: Vec<PreparedFn> = Vec::with_capacity(funcs.len());
    for d in &funcs {
        let callee = |f: &Name| -> Option<Arc<Decl>> {
            if let Some(a) = all_funcs_map.get(f) {
                return Some(a.clone());
            }
            if !module_fns.contains(f) {
                return None;
            }
            env.body(f)
        };
        let inlined = super::inline::inline_calls_charging(d, &callee);
        let alloc_charges = inlined
            .as_ref()
            .map(|(_, charges)| charges.clone())
            .unwrap_or_default();
        let d_inlined: &Decl = inlined.as_ref().map_or(&**d, |(d, _)| d);
        let planned = super::stack_alloc::plan(d_inlined, &summary, &|f: &Name| {
            signature_in(&[&all_funcs_map, &overlay_decls], f, &*env)
        });
        let mut stack_ctors = crate::code::FxSet::default();
        let mut stack_checks = crate::code::FxSet::default();
        let d_stacked = match planned {
            // The escape analysis's check: allocated as usual, asserted exclusive where they die.
            Some((_, stack)) if slean_base::env::debug("stack-sentinel") => {
                stack_checks = stack;
                std::borrow::Cow::Borrowed(d_inlined)
            }
            Some((pd, stack)) => {
                stack_ctors = stack;
                std::borrow::Cow::Owned(pd)
            }
            None => std::borrow::Cow::Borrowed(d_inlined),
        };
        let decl = Arc::new(if executable {
            crate::opt::rc_opt::optimize_rc(&d_stacked, &|f| {
                let d = signature_in(&[&all_funcs_map, &overlay_decls], f, &*env)?;
                d.c_symbol().map(Into::into)
            })
        } else {
            d_stacked.into_owned()
        });
        prepared.push(PreparedFn {
            decl,
            alloc_charges,
            stack_ctors,
            stack_checks,
        });
    }

    // spec 046 FR13: in an executable, no counting of the unit's constants, persistent.
    if executable {
        let constants: crate::code::FxSet<_> = jit.unit().consts.keys().copied().collect();
        let local = |c: &Name| constants.contains(&intern(c));
        for pf in &mut prepared {
            if let Some(d) = crate::conv::persistent::drop_rc(&pf.decl, &local) {
                pf.decl = Arc::new(d);
            }
        }
    }
    // spec 046 FR15: in an executable, the small loops calling nothing that the unit's functions
    // call, inlined as loops (after the reference-count passes, none of which takes a join point
    // jumping to itself). A loop with a second copy for its numbers in range (spec 047 FR7) stays a
    // call: its join point would have none.
    if executable {
        let at: FxMap<Name, Arc<Decl>> = prepared
            .iter()
            .map(|pf| (pf.decl.name().clone(), pf.decl.clone()))
            .collect();
        let inline = |g: &Name| {
            jit.env.signature(g).is_some_and(|d| {
                matches!(d.ext().and_then(c_extern_entry), Some(ExternEntry::Standard(_, sym))
                    if ops::has_inline(sym))
            })
        };
        let versioned = std::cell::RefCell::new(FxMap::<Name, bool>::default());
        let callee = |f: &Name| {
            let d = at.get(f)?;
            let Decl::Fdecl { params, body, .. } = &**d else {
                return None;
            };
            if !super::inline::is_loop(f, body) || !super::inline::calls_nothing(f, body, &inline) {
                return None;
            }
            let two = *versioned
                .borrow_mut()
                .entry(f.clone())
                .or_insert_with(|| super::ranges_of(&*jit.env, f, params, body).1.is_some());
            (!two).then(|| d.clone())
        };
        for pf in &mut prepared {
            if let Some(d) = super::inline::inline_loops(&pf.decl, &callee) {
                pf.decl = Arc::new(d);
            }
        }
    }
    // spec 046 FR3: in an executable, the functions returning a constructor in registers, from
    // the bodies as they are compiled.
    if executable {
        let decls: Vec<&Decl> = prepared.iter().map(|pf| &*pf.decl).collect();
        let constant = |f: &Name| {
            overlay_decls
                .get(f)
                .cloned()
                .or_else(|| env.body(f))
                .and_then(|d| crate::conv::mv::constant_ctor(&d))
        };
        let plans = crate::conv::mv::plans(&decls, &|d| jit.mv_eligible(d), &constant);
        jit.declare_mv(plans)?;
    }
    for pf in prepared {
        jit.alloc_charges = pf.alloc_charges;
        jit.stack_ctors = pf.stack_ctors;
        jit.stack_checks = pf.stack_checks;
        let r = jit.define_planned(&pf.decl);
        jit.stack_ctors.clear();
        jit.stack_checks.clear();
        jit.alloc_charges.clear();
        r?;
        stats.functions += 1;
    }
    for (d, init, sig) in &consts {
        jit.define_as(d, *init, sig.clone())?;
    }
    for (n, value, once, ty, sig) in colds {
        define_with(&mut jit, once.cold, sig, &n, |t, _| {
            let base = t.data_addr(value);
            let cell = t.b.ins().iadd_imm_s(base, ONCE_CELL as i64);
            let fr = t.func_ref(once.init);
            let fp = t.b.ins().func_addr(types::I64, fr);
            let v = t
                .c_call(
                    once_fn(&ty),
                    &[types::I64, types::I64, types::I64],
                    cl_ty(&ty),
                    &[base, cell, fp],
                )
                .unwrap();
            t.b.ins().return_(&[v]);
            Ok(())
        })?;
    }
    jit.define_tail_helpers()?;
    define_literal_init(&mut jit, &info)?;
    for (phases, steps) in &plan {
        init_fn(&mut jit, &info, steps, *phases)?;
    }
    if info.is_module {
        legacy_init_fn(&mut jit, &info)?;
    }
    if executable && info.decls.contains(&Name::from_dotted("main")) {
        main_fn(&mut jit, &info)?;
    }
    let add_heartbeats = jit.define_heartbeats_helper()?;
    let throw = jit.define_throw_helper()?;
    jit.one_meaning()?;
    let Backend::Aot(unit) = jit.backend else {
        unreachable!()
    };
    let unit = *unit;
    let cie = unit.module.isa().create_systemv_cie();
    let unwind = unit.unwind;
    #[cfg(windows)]
    let win_unwind = unit.win_unwind;
    let mut product = unit.module.finish();
    // spec 015 FR2: the runtime's `lean_add_heartbeats`, which Lean's runtime lacks, weakly:
    // null there, where the object's helper charges one heartbeat at a time.
    if let Some(id) = add_heartbeats {
        let s = product.function_symbol(id);
        product.object.symbol_mut(s).weak = true;
    }
    // spec 015 FR54: `slean_ir_throw`, which slean's static runtime lacks, weakly: null there,
    // where the object's helper panics with the message.
    if let Some(id) = throw {
        let s = product.function_symbol(id);
        product.object.symbol_mut(s).weak = true;
    }
    if let Some(cie) = cie {
        write_eh_frame(&mut product, cie, &unwind).map_err(|e| format!("{}: {e}", info.name))?;
    }
    #[cfg(windows)]
    write_win_unwind(&mut product, &win_unwind).map_err(|e| format!("{}: {e}", info.name))?;
    let bytes = product.emit().map_err(|e| format!("{}: {e}", info.name))?;
    std::fs::write(out, bytes).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(stats)
}

/// Emits COFF `.xdata` (`UNWIND_INFO`) and `.pdata` (`RUNTIME_FUNCTION`) sections for Windows x64
/// AOT objects (spec 035 FR11), using `IMAGE_REL_AMD64_ADDR32NB` image-relative relocations.
#[cfg(windows)]
fn write_win_unwind(
    product: &mut cranelift_object::ObjectProduct,
    funcs: &[(
        FuncId,
        usize,
        cranelift_codegen::isa::unwind::winx64::UnwindInfo,
    )],
) -> Result<(), String> {
    use cranelift_object::object::write::Relocation;
    use cranelift_object::object::{RelocationFlags, SectionKind, pe};
    if funcs.is_empty() {
        return Ok(());
    }
    let xdata =
        product
            .object
            .add_section(Vec::new(), b".xdata".to_vec(), SectionKind::ReadOnlyData);
    let pdata =
        product
            .object
            .add_section(Vec::new(), b".pdata".to_vec(), SectionKind::ReadOnlyData);
    let xdata_sym = product.object.section_symbol(xdata);
    let flags = RelocationFlags::Coff {
        typ: pe::IMAGE_REL_AMD64_ADDR32NB,
    };
    for (func, code_len, info) in funcs {
        if *code_len == 0 {
            continue;
        }
        let Some((func_sym, _)) = product.functions[*func] else {
            continue;
        };
        let mut buf = vec![0u8; info.emit_size()];
        info.emit(&mut buf);
        let xdata_off = product.object.append_section_data(xdata, &buf, 4);
        let pdata_off = product.object.append_section_data(pdata, &[0u8; 12], 4);
        for (slot, symbol, addend) in [
            (0u64, func_sym, 0i64),
            (4, func_sym, *code_len as i64),
            (8, xdata_sym, xdata_off as i64),
        ] {
            product
                .object
                .add_relocation(
                    pdata,
                    Relocation {
                        offset: pdata_off + slot,
                        symbol,
                        addend,
                        flags,
                    },
                )
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

/// The `.eh_frame` contents and the relocations gimli records while writing them.
struct EhFrameSection {
    writer: cranelift_codegen::gimli::write::EndianVec<cranelift_codegen::gimli::RunTimeEndian>,
    relocations: Vec<cranelift_codegen::gimli::write::Relocation>,
}

impl cranelift_codegen::gimli::write::RelocateWriter for EhFrameSection {
    type Writer =
        cranelift_codegen::gimli::write::EndianVec<cranelift_codegen::gimli::RunTimeEndian>;

    fn writer(&self) -> &Self::Writer {
        &self.writer
    }

    fn writer_mut(&mut self) -> &mut Self::Writer {
        &mut self.writer
    }

    fn relocate(&mut self, r: cranelift_codegen::gimli::write::Relocation) {
        self.relocations.push(r);
    }
}

/// Adds an `.eh_frame` section describing `funcs` to `product`, with PC-relative function
/// addresses (`DW_EH_PE_pcrel | DW_EH_PE_sdata4`, as C compilers emit them): the linker resolves
/// them, and the shared library has no relocations to apply to the section at load time.
fn write_eh_frame(
    product: &mut cranelift_object::ObjectProduct,
    mut cie: cranelift_codegen::gimli::write::CommonInformationEntry,
    funcs: &[(FuncId, cranelift_codegen::isa::unwind::systemv::UnwindInfo)],
) -> Result<(), String> {
    use cranelift_codegen::gimli::constants::{DW_EH_PE_pcrel, DW_EH_PE_sdata4, DwEhPe};
    use cranelift_codegen::gimli::write::{Address, EhFrame, EndianVec, FrameTable};
    use cranelift_object::object::write::{Relocation, StandardSection};
    use cranelift_object::object::{RelocationEncoding, RelocationFlags, RelocationKind};
    if funcs.is_empty() {
        return Ok(());
    }
    cie.fde_address_encoding = DwEhPe(DW_EH_PE_pcrel.0 | DW_EH_PE_sdata4.0);
    let mut table = FrameTable::default();
    let cie_id = table.add_cie(cie);
    let mut symbols = Vec::new();
    for (func, info) in funcs {
        let Some((sym, _)) = product.functions[*func] else {
            continue;
        };
        let address = Address::Symbol {
            symbol: symbols.len(),
            addend: 0,
        };
        symbols.push(sym);
        table.add_fde(cie_id, info.to_fde(address));
    }
    let mut eh = EhFrame(EhFrameSection {
        writer: EndianVec::new(cranelift_codegen::gimli::RunTimeEndian::Little),
        relocations: Vec::new(),
    });
    table.write_eh_frame(&mut eh).map_err(|e| e.to_string())?;
    let EhFrame(EhFrameSection {
        writer,
        relocations,
    }) = eh;
    let section = product.object.section_id(StandardSection::EhFrame);
    let start = product
        .object
        .append_section_data(section, &writer.into_vec(), 8);
    if product.object.format() == cranelift_object::object::BinaryFormat::MachO {
        return macho_eh_frame_relocations(product, section, start, &symbols, relocations);
    }
    for r in relocations {
        let cranelift_codegen::gimli::write::RelocationTarget::Symbol(i) = r.target else {
            continue;
        };
        let kind = if r.eh_pe.map(|p| p.application()) == Some(DW_EH_PE_pcrel) {
            RelocationKind::Relative
        } else {
            RelocationKind::Absolute
        };
        // Against the function's section, as C compilers do: a function symbol may be
        // preempted in a shared library, so the linker refuses PC-relative references to it.
        let (symbol, offset) = product
            .object
            .symbol_section_and_offset(symbols[i])
            .ok_or_else(|| "a function symbol without a section".to_string())?;
        product
            .object
            .add_relocation(
                section,
                Relocation {
                    offset: start + r.offset as u64,
                    symbol,
                    addend: r.addend + offset as i64,
                    flags: RelocationFlags::Generic {
                        kind,
                        encoding: RelocationEncoding::Generic,
                        size: r.size * 8,
                    },
                },
            )
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// The relocations of a Mach-O object's `.eh_frame` (its data at `start` in `section`): each
/// FDE's PC-relative function address (`DW_EH_PE_pcrel | DW_EH_PE_sdata4`, the one encoding ld64
/// takes) as LLVM writes `func - .`: a `SUBTRACTOR` against a local symbol at the section's
/// data, then an `UNSIGNED` against the function's symbol (Mach-O does not preempt it), with
/// the place's distance from that symbol subtracted in the implicit addend. Pairs go in
/// descending offsets, as ld64 wants them and as object then writes them.
fn macho_eh_frame_relocations(
    product: &mut cranelift_object::ObjectProduct,
    section: cranelift_object::object::write::SectionId,
    start: u64,
    symbols: &[cranelift_object::object::write::SymbolId],
    mut relocations: Vec<cranelift_codegen::gimli::write::Relocation>,
) -> Result<(), String> {
    use cranelift_object::object::write::{Relocation, Symbol, SymbolSection};
    use cranelift_object::object::{
        Architecture, RelocationFlags, SymbolFlags, SymbolKind, SymbolScope, macho,
    };
    let (subtractor, unsigned) = match product.object.architecture() {
        Architecture::Aarch64 => (macho::ARM64_RELOC_SUBTRACTOR, macho::ARM64_RELOC_UNSIGNED),
        Architecture::X86_64 => (macho::X86_64_RELOC_SUBTRACTOR, macho::X86_64_RELOC_UNSIGNED),
        a => return Err(format!("no Mach-O .eh_frame relocations for {a:?}")),
    };
    let base = product.object.add_symbol(Symbol {
        name: b"ltmp_slean_eh_frame".to_vec(),
        value: start,
        size: 0,
        kind: SymbolKind::Data,
        scope: SymbolScope::Compilation,
        weak: false,
        section: SymbolSection::Section(section),
        flags: SymbolFlags::None,
    });
    relocations.sort_by_key(|r| std::cmp::Reverse(r.offset));
    for r in relocations {
        let cranelift_codegen::gimli::write::RelocationTarget::Symbol(i) = r.target else {
            continue;
        };
        if r.size != 4 {
            return Err(format!("a {}-byte .eh_frame address", r.size));
        }
        let pair = [
            (base, subtractor, 0),
            (symbols[i], unsigned, r.addend - r.offset as i64),
        ];
        for (symbol, r_type, addend) in pair {
            product
                .object
                .add_relocation(
                    section,
                    Relocation {
                        offset: start + r.offset as u64,
                        symbol,
                        addend,
                        flags: RelocationFlags::MachO {
                            r_type,
                            r_pcrel: false,
                            r_length: 2,
                        },
                    },
                )
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

/// A module initialization function under construction.
struct InitFn<'a, 'b> {
    t: Translator<'a, 'b>,
    builtin: ir::Value,
}

impl InitFn<'_, '_> {
    /// `lean_io_result_mk_ok(lean_box(0))`.
    fn ok_unit(&mut self) -> ir::Value {
        let o = self.t.alloc_ctor(0, 1, 0);
        let unit = self.t.b.ins().iconst(types::I64, 1);
        self.t.b.ins().store(NOTRAP, unit, o, 8);
        o
    }

    /// Returns `res` if it is an error (`lean_io_result_is_error`), else continues with it.
    fn check(&mut self, res: ir::Value) {
        let tag = self.t.b.ins().uload8(types::I32, NOTRAP, res, 7);
        let err = self
            .t
            .b
            .ins()
            .icmp_imm_s(ir::condcodes::IntCC::Equal, tag, 1);
        let fail = self.t.b.create_block();
        let cont = self.t.b.create_block();
        self.t.b.set_cold_block(fail);
        self.t.b.ins().brif(err, fail, &[], cont, &[]);
        self.t.b.switch_to_block(fail);
        self.t.b.ins().return_(&[res]);
        self.t.b.switch_to_block(cont);
    }

    /// Calls the module initializer `sym(builtin)`, returning its error if it fails.
    fn call_init(&mut self, sym: &str) -> Result<(), String> {
        let f = self.t.c_func(sym, &[types::I8], types::I64);
        let c = self.t.b.ins().call(f, &[self.builtin]);
        let res = self.t.b.inst_results(c)[0];
        self.check(res);
        self.t.dec(res, false);
        Ok(())
    }

    /// Calls the IO function `f` (an `[init]` initializer, no C parameters) for its result.
    fn call_io(&mut self, f: &Name) -> Result<ir::Value, String> {
        let decl = self
            .t
            .jit
            .env
            .signature(f)
            .ok_or_else(|| format!("unknown initializer '{f}'"))?;
        if !c_params(decl.params(), false).is_empty() {
            return Err(format!("initializer {f} takes parameters"));
        }
        let res = self.t.full_app(f, &[], decl.result_type())?;
        self.check(res);
        Ok(res)
    }
}

/// Defines the C function `sym` of signature `sig`, its body built by `body` from its parameters.
fn define_c_fn(
    jit: &mut Jit,
    info: &ModuleInfo,
    sym: &str,
    linkage: Linkage,
    sig: ir::Signature,
    body: impl FnOnce(&mut Translator<'_, '_>, &[ir::Value]) -> Result<(), String>,
) -> Result<FuncId, String> {
    let func = jit
        .m()
        .declare_function(sym, linkage, &sig)
        .map_err(|e| format!("{sym}: {e}"))?;
    define_with(jit, func, sig, &info.name, body).map_err(|e| format!("{sym}: {e}"))?;
    Ok(func)
}

/// Defines the declared function `func` (signature `sig`), its body built by `body` from its
/// parameters (`name`: the declaration it belongs to).
pub(super) fn define_with(
    jit: &mut Jit,
    func: FuncId,
    sig: ir::Signature,
    name: &Name,
    body: impl FnOnce(&mut Translator<'_, '_>, &[ir::Value]) -> Result<(), String>,
) -> Result<(), String> {
    let target = jit.m_ref().target_config();
    let mut fctx = std::mem::take(&mut jit.fctx);
    let fresh = jit.m_ref().make_context();
    let mut ctx = std::mem::replace(&mut jit.ctx, fresh);
    ctx.func.signature = sig;
    ctx.func.name = ir::UserFuncName::user(0, func.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let mut t = Translator {
            jit: &mut *jit,
            b,
            vars: FxMap::default(),
            self_id: intern(name),
            params: Vec::new(),
            header: None,
            callees: FxMap::default(),
            defs: FxMap::default(),
            facts: Facts::default(),
            ranges: Default::default(),
            versions: None,
            hb: 0,
            in_cell: false,
            versioned: 0,
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            gvs: FxMap::default(),
            frefs: FxMap::default(),
        };
        let r = body(&mut t, &params);
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.m()
        .define_function(func, &mut ctx)
        .map_err(|e| format!("{e:?}"))?;
    jit.record_unwind(func, &ctx)?;
    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(())
}

/// spec 017 DEC-10: an executable's C `main` and its `run_main`, for the module defining Lean's
/// `main` (Lean's C backend's `emitMainFn`, `src/Lean/Compiler/LCNF/EmitC.lean`): `run_main`
/// calls Lean's `main` with the command line's arguments as a `List String` when it takes them;
/// `main` initializes the module (its runtime phase in a module file), runs `run_main` through
/// the runtime's `lean_run_main` once initialization succeeded, and exits with `main`'s `UInt32`,
/// else 0, or 1 after reporting its error.
fn main_fn(jit: &mut Jit, info: &ModuleInfo) -> Result<(), String> {
    let main = Name::from_dotted("main");
    let decl = jit
        .env
        .signature(&main)
        .ok_or_else(|| format!("{}: no IR for main", info.name))?;
    let takes_args = match decl.params().len() {
        1 => false,
        2 => true,
        _ => return Err("invalid main function, incorrect arity when generating code".into()),
    };
    let returns_u32 = jit.env.main_returns_uint32();
    let mut run_sig = jit.m().make_signature();
    run_sig.params.push(AbiParam::new(types::I32));
    run_sig.params.push(AbiParam::new(types::I64));
    run_sig.returns.push(AbiParam::new(types::I64));
    let run = define_c_fn(
        jit,
        info,
        "_slean_run_main",
        Linkage::Local,
        run_sig,
        |t, ps| {
            let (argc, argv) = (ps[0], ps[1]);
            let Callee::Direct { func, .. } = t.callee(&main)? else {
                return Err("main is not a function of this module".into());
            };
            let main_ref = t.func_ref(func);
            let args = if takes_args {
                // `lean_object* in = lean_box(0); int i = argc; while (i > 1) { i--; n =
                // lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i]));
                // lean_ctor_set(n, 1, in); in = n; }`
                let head = t.b.create_block();
                t.b.append_block_param(head, types::I32);
                t.b.append_block_param(head, types::I64);
                let cons = t.b.create_block();
                let done = t.b.create_block();
                t.b.append_block_param(done, types::I64);
                let nil = t.b.ins().iconst(types::I64, 1);
                t.b.ins().jump(head, &[argc.into(), nil.into()]);
                t.b.switch_to_block(head);
                let (i, list) = (t.b.block_params(head)[0], t.b.block_params(head)[1]);
                let more =
                    t.b.ins()
                        .icmp_imm_s(ir::condcodes::IntCC::SignedGreaterThan, i, 1);
                t.b.ins().brif(more, cons, &[], done, &[list.into()]);
                t.b.switch_to_block(cons);
                let i1 = t.b.ins().iadd_imm_s(i, -1);
                let off = t.b.ins().sextend(types::I64, i1);
                let off = t.b.ins().imul_imm_s(off, 8);
                let at = t.b.ins().iadd(argv, off);
                let arg = t.b.ins().load(types::I64, NOTRAP, at, 0);
                let s = t
                    .c_call("lean_mk_string", &[types::I64], types::I64, &[arg])
                    .ok_or("lean_mk_string returns nothing")?;
                let n = t.alloc_ctor(1, 2, 0);
                t.b.ins().store(NOTRAP, s, n, 8);
                t.b.ins().store(NOTRAP, list, n, 16);
                t.b.ins().jump(head, &[i1.into(), n.into()]);
                t.b.switch_to_block(done);
                vec![t.b.block_params(done)[0]]
            } else {
                Vec::new()
            };
            let c = t.b.ins().call(main_ref, &args);
            let res = t.b.inst_results(c)[0];
            t.b.ins().return_(&[res]);
            Ok(())
        },
    )?;
    let init = module_init_fn_name(
        &info.name,
        info.package.as_deref(),
        if info.is_module {
            IrPhases::Runtime
        } else {
            IrPhases::All
        },
    );
    let mut sig = jit.m().make_signature();
    sig.params.push(AbiParam::new(types::I32));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I32));
    define_c_fn(jit, info, "main", Linkage::Export, sig, |t, ps| {
        let (argc, argv) = (ps[0], ps[1]);
        // `lean_io_result_is_ok(res)`: the result's constructor tag is 0.
        let is_ok = |t: &mut Translator<'_, '_>, res: ir::Value| {
            let tag = t.b.ins().uload8(types::I32, NOTRAP, res, 7);
            t.b.ins().icmp_imm_s(ir::condcodes::IntCC::Equal, tag, 0)
        };
        let argv = t
            .c_call(
                "lean_setup_args",
                &[types::I32, types::I64],
                types::I64,
                &[argc, argv],
            )
            .ok_or("lean_setup_args returns nothing")?;
        let builtin = t.b.ins().iconst(types::I8, 1);
        let res = t
            .c_call(&init, &[types::I8], types::I64, &[builtin])
            .ok_or("the module's initializer returns nothing")?;
        t.c_call("lean_io_mark_end_initialization", &[], types::INVALID, &[]);
        let ran = t.b.create_block();
        let joined = t.b.create_block();
        t.b.append_block_param(joined, types::I64);
        let ok = is_ok(t, res);
        t.b.ins().brif(ok, ran, &[], joined, &[res.into()]);
        t.b.switch_to_block(ran);
        t.dec(res, false);
        t.c_call("lean_init_task_manager", &[], types::INVALID, &[]);
        let run_ref = t.func_ref(run);
        let run_addr = t.b.ins().func_addr(types::I64, run_ref);
        let res = t
            .c_call(
                "lean_run_main",
                &[types::I64, types::I32, types::I64],
                types::I64,
                &[run_addr, argc, argv],
            )
            .ok_or("lean_run_main returns nothing")?;
        t.b.ins().jump(joined, &[res.into()]);
        t.b.switch_to_block(joined);
        let res = t.b.block_params(joined)[0];
        t.c_call("lean_finalize_task_manager", &[], types::INVALID, &[]);
        let ok_block = t.b.create_block();
        let err_block = t.b.create_block();
        let ok = is_ok(t, res);
        t.b.ins().brif(ok, ok_block, &[], err_block, &[]);
        t.b.switch_to_block(ok_block);
        let ret = if returns_u32 {
            // `lean_unbox_uint32(lean_io_result_get_value(res))`
            let v = t.b.ins().load(types::I64, NOTRAP, res, 8);
            let v = t.b.ins().ushr_imm_u(v, 1);
            t.b.ins().ireduce(types::I32, v)
        } else {
            t.b.ins().iconst(types::I32, 0)
        };
        t.dec(res, false);
        t.b.ins().return_(&[ret]);
        t.b.switch_to_block(err_block);
        t.c_call(
            "lean_io_result_show_error",
            &[types::I64],
            types::INVALID,
            &[res],
        );
        t.dec(res, false);
        let one = t.b.ins().iconst(types::I32, 1);
        t.b.ins().return_(&[one]);
        Ok(())
    })?;
    Ok(())
}

/// Emits `initialize_<phase><pkg>_<Module>` (`emitInitFn`), which does `steps` after the imports'.
fn init_fn(
    jit: &mut Jit,
    info: &ModuleInfo,
    steps: &[Step],
    phases: IrPhases,
) -> Result<(), String> {
    let sym = module_init_fn_name(&info.name, info.package.as_deref(), phases);
    let flag = jit.declare_data(
        &format!("_slean_initialized_{sym}"),
        Linkage::Local,
        1,
        true,
    )?;
    let mut sig = jit.m().make_signature();
    sig.params.push(AbiParam::new(types::I8).uext());
    sig.returns.push(AbiParam::new(types::I64));
    let func = jit
        .m()
        .declare_function(&sym, Linkage::Export, &sig)
        .map_err(|e| format!("{sym}: {e}"))?;
    // Imports of this phase, by their initializers' names.
    let imports: Vec<String> = info
        .imports
        .iter()
        .filter(|(_, meta, _)| phases == IrPhases::All || *meta == (phases == IrPhases::Comptime))
        .map(|(m, meta, pkg)| {
            let p = if phases == IrPhases::All {
                IrPhases::All
            } else if *meta {
                IrPhases::Runtime
            } else {
                phases
            };
            module_init_fn_name(m, pkg.as_deref(), p)
        })
        .collect();
    let lean_init = if phases == IrPhases::Comptime {
        None
    } else if info.uses_lean && !Name::from_dotted("Lean").is_prefix_of(&info.name) {
        Some("lean_initialize")
    } else {
        Some("lean_initialize_runtime_module")
    };
    let target = jit.m_ref().target_config();
    let mut fctx = std::mem::take(&mut jit.fctx);
    let fresh = jit.m_ref().make_context();
    let mut ctx = std::mem::replace(&mut jit.ctx, fresh);
    ctx.func.signature = sig;
    ctx.func.name = ir::UserFuncName::user(0, func.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let builtin = b.block_params(entry)[0];
        let t = Translator {
            jit: &mut *jit,
            b,
            vars: FxMap::default(),
            self_id: intern(&info.name),
            params: Vec::new(),
            header: None,
            callees: FxMap::default(),
            defs: FxMap::default(),
            facts: Facts::default(),
            ranges: Default::default(),
            versions: None,
            hb: 0,
            in_cell: false,
            versioned: 0,
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            gvs: FxMap::default(),
            frefs: FxMap::default(),
        };
        let mut f = InitFn { t, builtin };
        let r = (|| -> Result<(), String> {
            // `if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));`
            let flag_addr = f.t.data_addr(flag);
            let done = f.t.b.ins().uload8(types::I32, NOTRAP, flag_addr, 0);
            let again = f.t.b.create_block();
            let first = f.t.b.create_block();
            f.t.b.ins().brif(done, again, &[], first, &[]);
            f.t.b.switch_to_block(again);
            let ok = f.ok_unit();
            f.t.b.ins().return_(&[ok]);
            f.t.b.switch_to_block(first);
            let one = f.t.b.ins().iconst(types::I8, 1);
            f.t.b.ins().store(NOTRAP, one, flag_addr, 0);
            if let Some(init) = lean_init {
                f.t.c_call(init, &[], types::INVALID, &[]);
            }
            // This module's literals, before any of its code runs.
            if f.t.jit.unit().lits_once.is_some() {
                f.t.literals_built()?;
            }
            for i in &imports {
                f.call_init(i)?;
            }
            // `emitDeclInit`. (A constant made as data needs no code, and one another way sets is
            // computed when that ran.)
            for step in steps {
                let (d, init) = match step {
                    Step::Run { decl, by } => (decl, by),
                    Step::Compute(d) => {
                        let c = f.t.jit.unit().consts.get(&intern(d)).cloned();
                        if let Some(c) = c
                            && let Some(once) = c.once
                        {
                            f.t.once_local(c.value, once, &c.ty);
                        }
                        continue;
                    }
                };
                if init.is_anonymous() {
                    let res = f.call_io(d)?;
                    f.t.dec(res, false);
                } else {
                    let Some(c) = f.t.jit.unit().consts.get(&intern(d)).cloned() else {
                        return Err(format!("[init] {d}: not a constant of this module"));
                    };
                    let res = f.call_io(init)?;
                    let v = f.t.b.ins().load(types::I64, NOTRAP, res, 8);
                    let addr = f.t.data_addr(c.value);
                    if c.ty.is_scalar() {
                        let u = f.t.unbox_value(v, &c.ty);
                        f.t.b.ins().store(NOTRAP, u, addr, 0);
                    } else {
                        f.t.b.ins().store(NOTRAP, v, addr, 0);
                        f.t.c_call("lean_mark_persistent", &[types::I64], types::INVALID, &[v]);
                    }
                    f.t.dec(res, false);
                }
            }
            let ok = f.ok_unit();
            f.t.b.ins().return_(&[ok]);
            Ok(())
        })();
        let InitFn { t, .. } = f;
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.m()
        .define_function(func, &mut ctx)
        .map_err(|e| format!("{sym}: {e:?}"))?;
    jit.record_unwind(func, &ctx)?;

    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(())
}

/// Emits the module-system module's `initialize_<pkg>_<Module>` for importers outside the
/// module system (`emitLegacyInitFn`): its imports' initializers, then its runtime and meta
/// phases.
fn legacy_init_fn(jit: &mut Jit, info: &ModuleInfo) -> Result<(), String> {
    let sym = module_init_fn_name(&info.name, info.package.as_deref(), IrPhases::All);
    let flag = jit.declare_data(
        &format!("_slean_initialized_{sym}"),
        Linkage::Local,
        1,
        true,
    )?;
    let mut sig = jit.m().make_signature();
    sig.params.push(AbiParam::new(types::I8).uext());
    sig.returns.push(AbiParam::new(types::I64));
    let func = jit
        .m()
        .declare_function(&sym, Linkage::Export, &sig)
        .map_err(|e| format!("{sym}: {e}"))?;
    // Imports' initializers, then the module's own phases.
    let own = |phase| module_init_fn_name(&info.name, info.package.as_deref(), phase);
    let calls: Vec<String> = info
        .imports
        .iter()
        .map(|(m, _, pkg)| module_init_fn_name(m, pkg.as_deref(), IrPhases::All))
        .chain([own(IrPhases::Runtime), own(IrPhases::Comptime)])
        .collect();
    let target = jit.m_ref().target_config();
    let mut fctx = std::mem::take(&mut jit.fctx);
    let fresh = jit.m_ref().make_context();
    let mut ctx = std::mem::replace(&mut jit.ctx, fresh);
    ctx.func.signature = sig;
    ctx.func.name = ir::UserFuncName::user(0, func.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let builtin = b.block_params(entry)[0];
        let t = Translator {
            jit: &mut *jit,
            b,
            vars: FxMap::default(),
            self_id: intern(&info.name),
            params: Vec::new(),
            header: None,
            callees: FxMap::default(),
            defs: FxMap::default(),
            facts: Facts::default(),
            ranges: Default::default(),
            versions: None,
            hb: 0,
            in_cell: false,
            versioned: 0,
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            gvs: FxMap::default(),
            frefs: FxMap::default(),
        };
        let mut f = InitFn { t, builtin };
        let flag_addr = f.t.data_addr(flag);
        let done = f.t.b.ins().uload8(types::I32, NOTRAP, flag_addr, 0);
        let again = f.t.b.create_block();
        let first = f.t.b.create_block();
        f.t.b.ins().brif(done, again, &[], first, &[]);
        f.t.b.switch_to_block(again);
        let ok = f.ok_unit();
        f.t.b.ins().return_(&[ok]);
        f.t.b.switch_to_block(first);
        let one = f.t.b.ins().iconst(types::I8, 1);
        f.t.b.ins().store(NOTRAP, one, flag_addr, 0);
        let r = (|| -> Result<(), String> {
            for c in &calls {
                f.call_init(c)?;
            }
            let ok = f.ok_unit();
            f.t.b.ins().return_(&[ok]);
            Ok(())
        })();
        let InitFn { t, .. } = f;
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.m()
        .define_function(func, &mut ctx)
        .map_err(|e| format!("{sym}: {e:?}"))?;
    jit.record_unwind(func, &ctx)?;

    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(())
}

/// Defines the function building this module's string and big-number literals (persistent), if any
/// literal was used: [`Jit::literals_once`]'s, which runs once, under its once-cell, at the first
/// use of a literal or in the module's initializers, whichever comes first.
fn define_literal_init(jit: &mut Jit, info: &ModuleInfo) -> Result<(), String> {
    let lits = jit.unit().lit_values.clone();
    let Some((_, _, func)) = jit.unit().lits_once else {
        return Ok(());
    };
    let mut sig = jit.m().make_signature();
    sig.returns.push(AbiParam::new(types::I8));
    let target = jit.m_ref().target_config();
    let mut fctx = std::mem::take(&mut jit.fctx);
    let fresh = jit.m_ref().make_context();
    let mut ctx = std::mem::replace(&mut jit.ctx, fresh);
    ctx.func.signature = sig;
    ctx.func.name = ir::UserFuncName::user(0, func.as_u32());
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        let mut t = Translator {
            jit: &mut *jit,
            b,
            vars: FxMap::default(),
            self_id: intern(&info.name),
            params: Vec::new(),
            header: None,
            callees: FxMap::default(),
            defs: FxMap::default(),
            facts: Facts::default(),
            ranges: Default::default(),
            versions: None,
            hb: 0,
            in_cell: false,
            versioned: 0,
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            gvs: FxMap::default(),
            frefs: FxMap::default(),
        };
        for (slot, v) in &lits {
            // As `emitLit` builds them.
            let o = match v {
                LitVal::Str(s) => {
                    let data = t.jit.cstring(s)?;
                    let p = t.data_addr(data);
                    let sz = t.b.ins().iconst(types::I64, s.len() as i64);
                    let len = t.b.ins().iconst(types::I64, s.chars().count() as i64);
                    t.c_call(
                        "lean_mk_string_unchecked",
                        &[types::I64, types::I64, types::I64],
                        types::I64,
                        &[p, sz, len],
                    )
                    .unwrap()
                }
                LitVal::Num(n) => {
                    let data = t.jit.cstring(&n.to_decimal())?;
                    let p = t.data_addr(data);
                    t.c_call("lean_cstr_to_nat", &[types::I64], types::I64, &[p])
                        .unwrap()
                }
            };
            t.c_call("lean_mark_persistent", &[types::I64], types::INVALID, &[o]);
            let addr = t.data_addr(*slot);
            t.b.ins().store(NOTRAP, o, addr, 0);
        }
        let built = t.b.ins().iconst(types::I8, 1);
        t.b.ins().return_(&[built]);
        let Translator { mut b, .. } = t;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.m()
        .define_function(func, &mut ctx)
        .map_err(|e| format!("_slean_literals_init: {e:?}"))?;
    jit.record_unwind(func, &ctx)?;
    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(())
}

/// spec 035 FR10: an executable's shim's table of the constants it defines of the library's
/// modules (`info.constants_of`), exported as [`super::shim::EXE_SHIM_CONSTANTS`]: per module and
/// phase, three words, its name (NUL-terminated), the phase (1 for `meta`) and a function that
/// computes them through their once-cells; a null name ends it. That module's initializer in
/// slean's library calls the function once its imports' initializers have run, as Lean's own
/// initializer computes its constants then: a program on `Init` and `Std` never runs the shim's
/// own initializer (only `lean_initialize` does), and its code reads the constants directly.
fn module_constants_table(jit: &mut Jit, info: &ModuleInfo) -> Result<(), String> {
    let mut entries: Vec<(DataId, bool, FuncId)> = Vec::new();
    for (i, (module, meta, decls)) in info.constants_of.iter().enumerate() {
        let sym = format!("_slean_module_constants_{i}");
        let sig = jit.m().make_signature();
        let func = jit
            .m()
            .declare_function(&sym, Linkage::Local, &sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        let target = jit.m_ref().target_config();
        let mut fctx = std::mem::take(&mut jit.fctx);
        let fresh = jit.m_ref().make_context();
        let mut ctx = std::mem::replace(&mut jit.ctx, fresh);
        ctx.func.signature = sig;
        ctx.func.name = ir::UserFuncName::user(0, func.as_u32());
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.switch_to_block(entry);
            let mut t = Translator {
                jit: &mut *jit,
                b,
                vars: HashMap::new(),
                self_id: intern(&info.name),
                params: Vec::new(),
                header: None,
                callees: HashMap::new(),
                defs: HashMap::new(),
                facts: Facts::default(),
                ranges: Default::default(),
                versions: None,
                hb: 0,
                versioned: 0,
                virt: Default::default(),
                multi: HashMap::new(),
            };
            for d in decls {
                let Some(c) = t.jit.unit().consts.get(&intern(d)).cloned() else {
                    return Err(format!("{}: {d} is not a constant it defines", info.name));
                };
                if let (Some((cell, init)), false) = (c.once, c.closed) {
                    let value = t.data_addr(c.value);
                    t.once(value, cell, init, &c.ty);
                }
            }
            t.b.ins().return_(&[]);
            let Translator { mut b, .. } = t;
            b.seal_all_blocks();
            b.finalize(target);
        }
        jit.m()
            .define_function(func, &mut ctx)
            .map_err(|e| format!("{sym}: {e:?}"))?;
        jit.record_unwind(func, &ctx)?;
        jit.m().clear_context(&mut ctx);
        jit.ctx = ctx;
        jit.fctx = fctx;
        entries.push((jit.cstring(&module.to_string())?, *meta, func));
    }
    let sym = super::shim::EXE_SHIM_CONSTANTS;
    let u = jit.unit();
    let id = u
        .module
        .declare_data(sym, Linkage::Export, false, false)
        .map_err(|e| format!("{sym}: {e}"))?;
    let mut bytes = vec![0u8; 24 * (entries.len() + 1)];
    for (i, (_, meta, _)) in entries.iter().enumerate() {
        bytes[24 * i + 8..24 * i + 16].copy_from_slice(&u64::from(*meta).to_le_bytes());
    }
    let mut d = DataDescription::new();
    d.define(bytes.into_boxed_slice());
    d.set_align(8);
    for (i, (name, _, func)) in entries.iter().enumerate() {
        let gv = u.module.declare_data_in_data(*name, &mut d);
        d.write_data_addr((24 * i) as u32, gv, 0);
        let fr = u.module.declare_func_in_data(*func, &mut d);
        d.write_function_addr((24 * i + 16) as u32, fr);
    }
    u.module
        .define_data(id, &d)
        .map_err(|e| format!("{sym}: {e}"))
}

/// Compiles the modules `mods` of `env` into a shim's object files under `dir` (`<Module>.o`), on
/// `jobs` threads. Returns the object files, in the order of `mods`, and the total statistics.
pub fn compile_modules(
    env: Arc<dyn JitEnv>,
    mods: &[Arc<ModuleInfo>],
    dir: &Path,
    jobs: usize,
) -> Result<(Vec<PathBuf>, Stats), String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let next = std::sync::atomic::AtomicUsize::new(0);
    // spec 015 FR24: one summary for every function the modules compile together, so a constructor
    // passed to another module's function of the batch can stay on the stack too.
    let summary: Option<Arc<super::escape::Summary>> = Some({
        let mut own = vec![];
        for m in mods {
            for n in &m.decls {
                if let Some(d) = env.body(n)
                    && matches!(&*d, Decl::Fdecl { .. })
                    && !d.params().is_empty()
                {
                    own.push(d);
                }
            }
        }
        Arc::new(super::escape::analyze(&own, &|f: &Name| env.signature(f)))
    });
    let results = slean_base::sync::Mutex::new(Vec::new());
    slean_base::sync::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(m) = mods.get(i) else { break };
                    let out = dir.join(format!("{}.o", m.name));
                    let r = slean_base::panic::catching(|| {
                        let (env, summary) = (env.clone(), summary.clone());
                        compile_module(env, m.clone(), Order::Files, &out, summary, false)
                    })
                    .unwrap_or_else(|p| {
                        Err(p
                            .downcast_ref::<String>()
                            .cloned()
                            .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                            .unwrap_or_else(|| "panic".into()))
                    });
                    results.lock().unwrap().push((i, out, r));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|r| r.0);
    let mut total = Stats::default();
    let mut objs = Vec::new();
    let mut errors = Vec::new();
    for (i, out, r) in results {
        match r {
            Ok(s) => {
                total.functions += s.functions;
                total.constants += s.constants;
                objs.push(out);
            }
            Err(e) => errors.push(format!("{}: {e}", mods[i].name)),
        }
    }
    if !errors.is_empty() {
        return Err(format!(
            "{} of {} modules failed to compile:\n{}",
            errors.len(),
            mods.len(),
            errors.join("\n")
        ));
    }
    Ok((objs, total))
}

/// [`link_shared_with`] under this user's key.
pub fn link_shared(objs: &[PathBuf], out: &Path) -> Result<(), String> {
    link_shared_with(objs, out, &crate::jit::seal::key()?, &[])
}

/// Links object files into the shared library `out` with the system C compiler driver (`cc`) and
/// the linker arguments `extra` (an executable's shim's SONAME and initializer alias, spec 035
/// FR10): the runtime and Lean's libraries provide the undefined symbols when it is loaded, and its
/// own references are bound to its own definitions. The library is linked next to `out` and renamed
/// into place: a process may have the old one mapped.
///
/// spec 003 FR14: the library is sealed under `key` ([`crate::jit::seal`]) as it is renamed into
/// place, since slean loads a cached library only with its seal.
pub fn link_shared_with(
    objs: &[PathBuf],
    out: &Path,
    key: &crate::jit::seal::Key,
    extra: &[String],
) -> Result<(), String> {
    // The link's own files, named for this link alone: processes (Lake's jobs) and threads may link
    // the same library at once, and each removes its files when its link is done.
    let tag = unique_tag();
    // A response file: a shim can have thousands of modules.
    let rsp = out.with_extension(format!("{tag}.rsp"));
    let mut args = String::new();
    for o in objs {
        // Clang parses `\` in `@response` files as an escape character; normalize to `/` on Windows.
        let p = if cfg!(windows) {
            o.display().to_string().replace('\\', "/")
        } else {
            o.display().to_string()
        };
        args.push_str(&format!("\"{p}\"\n"));
    }
    std::fs::write(&rsp, args).map_err(|e| format!("{}: {e}", rsp.display()))?;
    let tmp = out.with_extension(format!("{tag}.tmp"));
    let mut cc = std::process::Command::new(if cfg!(windows) { "clang" } else { "cc" });
    if cfg!(target_vendor = "apple") {
        // Mach-O (spec 035 FR7): references to the host slean resolve when the library is
        // loaded, as `-shared` leaves them undefined on Linux; the two-level namespace already
        // binds the library's own references to its definitions (no `-Bsymbolic`).
        cc.args(["-dynamiclib", "-Wl,-undefined,dynamic_lookup"]);
    } else if cfg!(windows) {
        // Windows PE/COFF (spec 035 FR11): DLLs always bind intra-DLL references directly; export
        // every global definition so `GetProcAddress` finds all module symbols.
        cc.args(["-shared", "-Wl,--export-all-symbols"]);
    } else {
        cc.args(["-shared", "-Wl,-Bsymbolic"]);
    }
    let status = cc
        .args(extra)
        .arg("-o")
        .arg(&tmp)
        .arg(format!("@{}", rsp.display()))
        .status()
        .map_err(|e| format!("cc: {e}"))?;
    let _ = std::fs::remove_file(&rsp);
    if !status.success() {
        let _ = std::fs::remove_file(&tmp);
        return Err(format!("cc -shared failed: {status}"));
    }
    if let Err(e) = crate::jit::seal::seal_as_with(key, &tmp, out) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    std::fs::rename(&tmp, out).map_err(|e| format!("{}: {e}", out.display()))
}

/// A tag no other link or seal of this process or of another running one uses: the process id and
/// a count within it.
pub(crate) fn unique_tag() -> String {
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    format!("{}.{n}", std::process::id())
}

/// The running executable's Mach-O `LC_UUID` (macOS's build-id: the same for copies of one
/// build), as hex, read from its file (`object`: no unsafe).
#[cfg(target_os = "macos")]
fn exe_build_id() -> Option<String> {
    use object::Object as _;
    let data = std::fs::read(std::env::current_exe().ok()?).ok()?;
    let uuid = object::File::parse(&*data).ok()?.mach_uuid().ok()??;
    Some(uuid.iter().map(|b| format!("{b:02x}")).collect())
}

/// The running executable's build identity on Windows: PDB GUID when present, else BLAKE3-128 of
/// the executable file (identical across copies of one build, spec 035 FR11).
#[cfg(target_os = "windows")]
fn exe_build_id() -> Option<String> {
    use object::Object as _;
    let data = std::fs::read(std::env::current_exe().ok()?).ok()?;
    if let Ok(file) = object::File::parse(&*data)
        && let Ok(Some(pdb)) = file.pdb_info()
    {
        return Some(pdb.guid().iter().map(|b| format!("{b:02x}")).collect());
    }
    let digest = blake3::hash(&data);
    Some(
        digest.as_bytes()[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect(),
    )
}

/// The GNU build-id of the running executable (`NT_GNU_BUILD_ID`), as hex: the same for copies
/// of one build (`target/slean-toolchain/bin/lean` is a copy of slean).
#[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
fn exe_build_id() -> Option<String> {
    #[repr(C)]
    struct PhdrInfo {
        addr: usize,
        name: *const std::ffi::c_char,
        phdr: *const u8,
        phnum: u16,
    }
    unsafe extern "C" {
        fn dl_iterate_phdr(
            cb: unsafe extern "C" fn(*mut PhdrInfo, usize, *mut std::ffi::c_void) -> i32,
            data: *mut std::ffi::c_void,
        ) -> i32;
    }
    /// Called for each loaded object, the executable first: reads its build-id note.
    unsafe extern "C" fn first(info: *mut PhdrInfo, _: usize, data: *mut std::ffi::c_void) -> i32 {
        // SAFETY: the loader passes valid program headers of a loaded object (Elf64_Phdr: 56
        // bytes, p_type at 0, p_vaddr at 16, p_memsz at 40), whose PT_NOTE segments are mapped.
        unsafe {
            let info = &*info;
            let out = &mut *(data as *mut Option<String>);
            for i in 0..info.phnum as usize {
                let ph = info.phdr.add(56 * i);
                if (ph as *const u32).read_unaligned() != 4 {
                    continue;
                }
                let vaddr = (ph.add(16) as *const u64).read_unaligned() as usize;
                let size = (ph.add(40) as *const u64).read_unaligned() as usize;
                let notes = std::slice::from_raw_parts((info.addr + vaddr) as *const u8, size);
                let mut at = 0;
                while at + 12 <= notes.len() {
                    let word = |k: usize| {
                        u32::from_ne_bytes(notes[at + k..at + k + 4].try_into().unwrap()) as usize
                    };
                    let (namesz, descsz, ty) = (word(0), word(4), word(8));
                    let name = at + 12;
                    let desc = name + namesz.div_ceil(4) * 4;
                    if desc + descsz > notes.len() {
                        break;
                    }
                    if ty == 3 && &notes[name..name + namesz] == b"GNU\0" {
                        let id: String = notes[desc..desc + descsz]
                            .iter()
                            .map(|b| format!("{b:02x}"))
                            .collect();
                        *out = Some(id);
                        return 1;
                    }
                    at = desc + descsz.div_ceil(4) * 4;
                }
            }
            // Only the executable, the first object.
            1
        }
    }
    let mut out: Option<String> = None;
    // SAFETY: the callback writes only through `data`, an `Option<String>` that outlives the call.
    unsafe {
        dl_iterate_phdr(
            first,
            &mut out as *mut Option<String> as *mut std::ffi::c_void,
        )
    };
    out
}

/// What an object file depends on besides its module's IR and what it read: the compiler (the
/// running executable's build-id, which the linker makes from what it wrote, else the hash of the
/// executable's bytes: any rebuild of slean recompiles) and the target.
pub fn compiler_key() -> String {
    static KEY: slean_base::sync::OnceLock<String> = slean_base::sync::OnceLock::new();
    KEY.get_or_init(|| {
        let target = super::host_isa(true).map_or_else(|e| e, |i| i.triple().to_string());
        let exe = exe_build_id().map_or_else(
            || {
                let exe = std::env::current_exe().and_then(std::fs::read);
                let bytes = exe.expect("the running executable, which has no build-id");
                format!("blake3 {}", blake3::hash(&bytes).to_hex())
            },
            |id| format!("build-id {id}"),
        );
        format!("{exe} {target}")
    })
    .clone()
}

/// The running slean build's identity: 16 hex digits of the hash of [`compiler_key`], the same for
/// every copy of one build and another for any rebuild that changed a byte of the program. What two
/// builds make from the same sources can differ, so what one keeps (native files, entries of Lake's
/// artifact cache) is named or traced by this id, which nothing else computes.
pub fn build_id() -> &'static str {
    static ID: slean_base::sync::OnceLock<String> = slean_base::sync::OnceLock::new();
    ID.get_or_init(|| blake3::hash(compiler_key().as_bytes()).to_hex()[..16].to_string())
}

/// The current IR hash of the module file `ir`: Lake's `<ir>.hash` (16 hex digits), else a hash
/// of the file's contents (the toolchain's own modules have no `.hash` files), else, for a module
/// a pack holds and no file on disk (spec 017 FR54: the Lean core's `core.slean`), Lake's hash of
/// the part as the pack records it, else, in a pack without Lake's records (the core's), the holding
/// pack's identity, which changes with the module (slean-pack's `held_ir_hash`, which looks the
/// pack up once).
pub fn ir_hash(ir: &Path) -> Result<String, String> {
    let mut h = ir.as_os_str().to_owned();
    h.push(".hash");
    if let Ok(s) = std::fs::read_to_string(&h) {
        return Ok(s.trim().to_string());
    }
    let bytes = match std::fs::read(ir) {
        Ok(b) => b,
        Err(e) => {
            let held = slean_pack::adapter::held_ir_hash(ir);
            return held.ok_or_else(|| format!("{}: {e}", ir.display()));
        }
    };
    use std::hash::Hasher;
    let mut f = crate::code::FxHasher::default();
    f.write(&bytes);
    Ok(format!("fx{:016x}", f.finish()))
}

#[cfg(test)]
mod tests {
    /// spec 015 FR82: a closed term is one whatever macro scopes its name has: its own, or those of the
    /// function it is of.
    #[test]
    fn closed_terms_with_macro_scopes_are_known() {
        use crate::name::{Comp, Name};
        let name = |s: &str| {
            let comp = |c: &str| c.parse().map_or_else(|_| Comp::Str(c.into()), Comp::Num);
            Name::from_comps(s.split('.').map(comp).collect())
        };
        for (n, closed) in [
            ("M.f._closed_0", true),
            ("_private.M.0.initFn._closed_0._@.M.12._hygCtx._hyg.2", true),
            (
                "each._at_._private.M.0.initFn._@.M.12._hygCtx._hyg.2.spec_1._closed_1",
                true,
            ),
            ("_private.M.0.initFn._@.M.12._hygCtx._hyg.2", false),
            ("M._closed_0.f", false),
        ] {
            assert_eq!(super::is_closed_term(&name(n)), closed, "{n}");
        }
    }

    /// spec 015 FR18: links of one library at once (Lake's jobs loading the same plugins all
    /// build its shim) each use files of their own: 8 threads link the same objects into the
    /// same library 6 times each, overlapping, and every link succeeds with a library that
    /// verifies, leaving no file behind. With the response file and dynamic list named for the
    /// library alone, one link removed them while another's linker was about to read them
    /// ("cannot open linker script file …dynlist", in a corpus build of verso-slides; this test
    /// on that code: the same error, 3 runs of 3).
    #[test]
    fn concurrent_links_of_one_library_all_succeed() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_module::{Linkage, Module, default_libcall_names};
        use cranelift_object::{ObjectBuilder, ObjectModule};
        let dir = std::env::temp_dir().join(format!("slean-link-race-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let isa = super::super::host_isa(true).unwrap();
        let mut module =
            ObjectModule::new(ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap());
        let mut ctx = module.make_context();
        ctx.func.signature.returns.push(AbiParam::new(types::I64));
        // exported and not reached lazily: in the dynamic list
        let id = module
            .declare_function("l_slean_link_race", Linkage::Export, &ctx.func.signature)
            .unwrap();
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        b.seal_block(entry);
        let v = b.ins().iconst(types::I64, 42);
        b.ins().return_(&[v]);
        b.finalize(module.target_config());
        module.define_function(id, &mut ctx).unwrap();
        let obj = dir.join("T.o");
        std::fs::write(&obj, module.finish().emit().unwrap()).unwrap();
        let out = dir.join("libT.so");
        let key = [0x1du8; 32];
        // staggered and repeated, so that links start while others finish (and remove their files)
        let links: Vec<_> = (0..8u64)
            .map(|t| {
                let (obj, out) = (obj.clone(), out.clone());
                std::thread::spawn(move || {
                    std::thread::sleep(std::time::Duration::from_millis(3 * t));
                    (0..6)
                        .try_for_each(|_| super::link_shared_with(&[obj.clone()], &out, &key, &[]))
                })
            })
            .collect();
        for l in links {
            l.join().unwrap().expect("every link succeeds");
        }
        crate::jit::seal::verify_with(&key, &out).expect("the library verifies");
        let left: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|n| n != "T.o" && n != "libT.so" && n != "libT.so.seal")
            .collect();
        assert!(left.is_empty(), "no link's files left behind: {left:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR7: a Mach-O object's `.eh_frame` gives each FDE's function address as a
    /// `SUBTRACTOR` (the section's start symbol) and `UNSIGNED` (the function) pair, the
    /// PC-relative form ld64 takes, pairs in descending offsets, with the place's distance from the
    /// start in the implicit addend (an object for the host's architecture).
    #[test]
    fn mach_o_eh_frame_names_functions_by_subtractor_pairs() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
        use cranelift_codegen::settings::{self, Configurable};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_module::{Linkage, Module, default_libcall_names};
        use cranelift_object::{ObjectBuilder, ObjectModule};
        use object::macho;
        use object::read::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
        };
        let mut flags = settings::builder();
        flags.set("unwind_info", "true").unwrap();
        flags.set("is_pic", "true").unwrap();
        // The host's architecture (the only Cranelift backend built), as a Mach-O target.
        let triple = format!("{}-apple-darwin", std::env::consts::ARCH);
        let unsigned = match std::env::consts::ARCH {
            "aarch64" => macho::ARM64_RELOC_UNSIGNED,
            _ => macho::X86_64_RELOC_UNSIGNED,
        };
        let isa = cranelift_codegen::isa::lookup(triple.parse().unwrap())
            .unwrap()
            .finish(settings::Flags::new(flags))
            .unwrap();
        let mut builder = ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap();
        builder.unwind_info(false);
        let mut module = ObjectModule::new(builder);
        let mut unwind = Vec::new();
        for name in ["f", "g"] {
            let mut ctx = module.make_context();
            ctx.func.signature.returns.push(AbiParam::new(types::I64));
            let id = module
                .declare_function(name, Linkage::Export, &ctx.func.signature)
                .unwrap();
            let mut fctx = FunctionBuilderContext::new();
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.switch_to_block(entry);
            b.seal_block(entry);
            let zero = b.ins().iconst(types::I64, 0);
            b.ins().return_(&[zero]);
            b.finalize(module.target_config());
            module.define_function(id, &mut ctx).unwrap();
            let info = ctx
                .compiled_code()
                .unwrap()
                .create_unwind_info(module.isa())
                .unwrap();
            let Some(cranelift_codegen::isa::unwind::UnwindInfo::SystemV(info)) = info else {
                panic!("System V unwind information");
            };
            unwind.push((id, info));
        }
        let cie = module.isa().create_systemv_cie().unwrap();
        let mut product = module.finish();
        super::write_eh_frame(&mut product, cie, &unwind).unwrap();
        let bytes = product.emit().unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let eh = file.section_by_name("__eh_frame").unwrap();
        let data = eh.data().unwrap();
        let name = |t: RelocationTarget| match t {
            RelocationTarget::Symbol(i) => {
                file.symbol_by_index(i).unwrap().name().unwrap().to_string()
            }
            _ => panic!("a symbol target"),
        };
        // object reads each SUBTRACTOR and UNSIGNED pair as one relocation with a subtractor.
        let relocs: Vec<_> = eh.relocations().collect();
        assert_eq!(relocs.len(), 2, "a pair per function: {relocs:?}");
        let mut functions = Vec::new();
        for (off, r) in &relocs {
            match r.flags() {
                RelocationFlags::MachO {
                    r_type,
                    r_pcrel,
                    r_length,
                } => assert_eq!((r_type, r_pcrel, r_length), (unsigned, false, 2)),
                f => panic!("{f:?}"),
            }
            let sub = r.subtractor().expect("a SUBTRACTOR before it");
            assert_eq!(
                file.symbol_by_index(sub).unwrap().name().unwrap(),
                "_ltmp_slean_eh_frame"
            );
            functions.push(name(r.target()));
            // the function less the start, less the place's offset from it: the place
            let at = *off as usize;
            let stored = i32::from_le_bytes(data[at..at + 4].try_into().unwrap());
            assert_eq!(stored as i64, -(*off as i64));
        }
        assert!(relocs[0].0 > relocs[1].0, "descending offsets");
        functions.sort();
        assert_eq!(functions, ["_f", "_g"]);
    }

    use super::*;

    #[test]
    fn build_id_is_read() {
        // The test executable is linked like slean, with a build-id.
        let id = exe_build_id().expect("a build-id");
        // spec 031 FR128: the one name of the build, made from it.
        assert!(compiler_key().starts_with(&format!("build-id {id} ")));
        assert_eq!(build_id().len(), 16);
        assert!(build_id().bytes().all(|b| b.is_ascii_hexdigit()));
        assert!(
            id.len() >= 16 && id.chars().all(|c| c.is_ascii_hexdigit()),
            "{id}"
        );
    }
}
