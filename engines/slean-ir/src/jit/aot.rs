//! Ahead-of-time compilation: each Lean module's IR becomes an object file that a shared
//! library links, with the C symbols and module initialization functions of Lean's C backend
//! (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.37.0), so that `lean --load-dynlib` (or slean)
//! runs a package's code natively: `runModInit` finds `initialize_<pkg>_<Module>`, and the
//! interpreter finds every function under its symbol.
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

use super::reads::{Reads, Recording};
use super::session_dependence::SessionDependence;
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
    /// spec 017 DEC-10: an executable's object (`lean_exe`), whose references to the program's
    /// other modules the linker binds, rather than a shared library's, which binds them lazily
    /// (spec 015 FR13); the module defining Lean's `main` also defines C's ([`main_fn`]).
    executable: bool,
    /// spec 048 FR5: `SLEAN_TUNE=reuse-cells=1`, for an executable.
    reuses_cells: bool,
    /// spec 015 FR4: a workspace library's object, whose module `lean` would interpret without it.
    /// Any other stands for the object of the module's C file.
    library: bool,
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
    /// spec 015 FR4, spec 044 OQ1: whether a constant's value may be a session's, by
    /// declaration ([`Jit::session_dependent`]).
    session_dependent: FxMap<FnId, bool>,
    /// Whether the reference `lean` runs a function natively, by symbol (see
    /// [`Jit::reference_native`]).
    reference_native: FxMap<String, bool>,
    /// The lazy slots of the symbols of other modules of the library this object refers to, by
    /// symbol (spec 015 FR13).
    lazy: FxMap<String, DataId>,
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
<<<<<<< branch
/// its module and computed on first use.
pub(crate) fn is_closed_term(f: &Name) -> bool {
    f.last_str().is_some_and(|s| s.starts_with("_closed"))
||||||| base
/// its module and computed on first use.
fn is_closed_term(f: &Name) -> bool {
    f.last_str().is_some_and(|s| s.starts_with("_closed"))
=======
/// its module and computed on first use. That of a name with macro scopes, an `initialize`'s, has
/// them after it (`initFn._closed_0._@.M.1._hygCtx._hyg.2`); that of a function made for one has them
/// before (`each._at_.initFn._@.M.1._hygCtx._hyg.2._spec_1._closed_0`).
pub(crate) fn is_closed_term(f: &Name) -> bool {
    use crate::name::Comp;
    let closed = |c: Option<&Comp>| matches!(c, Some(Comp::Str(s)) if s.starts_with("_closed"));
    let comps = f.comps();
    let scopes = (comps.iter()).rposition(|c| matches!(c, Comp::Str(s) if &**s == "_@"));
    closed(comps.last()) || scopes.is_some_and(|at| closed(comps[..at].last()))
>>>>>>> main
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
                            let func = self.declare_import(&bsym, &sig)?;
                            return Ok(Callee::Boxed { func, decl });
                        }
                        if !executable || sym.starts_with("lean_") {
                            return Ok(Callee::Missing(missing));
                        }
                    }
                    let sig = self.signature(&decl, true);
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
        // spec 015 FR13: a package's function (another module of the library) through a lazy
        // slot; Lean's own functions through the GOT, bound when the library loads. An
        // executable's linker binds them all (spec 017 DEC-10).
        if !self.unit().executable
            && !self.reference_native(&decl)
            && sym.starts_with(PACKAGE_SYMBOL_PREFIX)
        {
            return Ok(Callee::Lazy { sym, decl });
        }
        let sig = self.signature(&decl, false);
        let func = self.declare_import(&sym, &sig)?;
        Ok(Callee::Direct {
            func,
            decl,
            extern_c: false,
        })
    }

    /// The lazy slot of `sym`, a symbol another module of the library defines: a zeroed word that
    /// holds its address once resolved (spec 015 FR13). One slot per symbol in a whole library:
    /// every object that refers to `sym` defines it weakly, under a name of its own, and the
    /// object is written with it hidden ([`compile_module_with`]), so the linker merges them.
    fn lazy_slot(&mut self, sym: &str) -> Result<DataId, String> {
        if let Some(&id) = self.unit().lazy.get(sym) {
            return Ok(id);
        }
        let id = self.declare_data(&format!("_slean_lazy_{sym}"), Linkage::Preemptible, 8, true)?;
        self.unit().lazy.insert(sym.to_string(), id);
        Ok(id)
    }

    /// Whether `sym`, a function or variable of another module, is a package declaration's
    /// (`lp_` prefix, spec 015 FR13), which the library defines and object code reaches through
    /// a lazy slot. Lean's own declarations (the compiling process defines them, or the glue
    /// dropped their forwards) and Lake's keep their relocations, bound when the library loads.
    pub(super) fn in_library(&mut self, sym: &str) -> bool {
        !self.unit().executable
            && sym.starts_with(PACKAGE_SYMBOL_PREFIX)
            && crate::abi::lookup_symbol(sym).is_null()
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

    /// Whether the reference `lean` runs `decl` natively (an `extern`, or a function of Lean's
    /// own libraries, which the compiling process has loaded), so that its interpreter calls it
    /// through the boxed wrapper; the declarations of the packages being compiled (and Lake's,
    /// which `lean` does not link) it interprets.
    /// spec 015 FR4, spec 044 OQ1: whether object code reads the package constant `f` through the
    /// bound session in a process running sessions, where no package module's initializer runs
    /// (each session runs the `[init]` declarations itself): another module's (its variable,
    /// which that module's initializer sets, stays unset there), or this module's when its value
    /// may be a session's ([`Jit::session_dependent`]; the others are computed by their once-cell
    /// at their first use, the same for every session).
    pub(super) fn read_in_session(&mut self, f: &Name) -> bool {
        let Some(d) = self.env.signature(f) else {
            return true;
        };
        if !of_package(&*self.env, &d) {
            return false;
        }
        if self.unit().consts.contains_key(&intern(f)) {
            self.session_dependent(f)
        } else {
            true
        }
    }

    /// spec 015 FR4, spec 044 OQ1: whether the value of constant `f` may differ between the
    /// sessions of one process ([`SessionDependence::constant`]): its module's once-cell keeps
    /// only a constant that is the same in every session.
    pub(super) fn session_dependent(&mut self, f: &Name) -> bool {
        let env = self.env.clone();
        let signature = |g: &Name| env.signature(g);
        let body = |g: &Name| env.body(g);
        let package = |d: &Signature| of_package(&*env, d);
        let regular_init = |g: &Name| env.regular_init_fn_name(g).is_some();
        let analysis = SessionDependence {
            signature: &signature,
            body: &body,
            package: &package,
            regular_init: &regular_init,
        };
        let mut memo = std::mem::take(&mut self.unit().session_dependent);
        let r = analysis.constant(f, &mut memo);
        self.unit().session_dependent = memo;
        r
    }

    pub(super) fn reference_native(&mut self, decl: &impl Callable) -> bool {
        if decl.ext().is_some() {
            return true;
        }
        let stem = self.env.symbol_stem(decl.name());
        if let Some(&r) = self.unit().reference_native.get(&stem) {
            return r;
        }
        let boxed = crate::name::mangled_boxed_name(&stem);
        let r = !crate::abi::lookup_declared(&boxed).is_null()
            || !crate::abi::lookup_declared(&self.c_name(decl)).is_null();
        self.unit().reference_native.insert(stem, r);
        r
    }
}

/// Whether the interpreter boxes values of type `t` on the heap (`lean_box_uint64` and the
/// like), allocating, where compiled code passes them unboxed.
fn heap_boxed(t: &IrType) -> bool {
    matches!(
        t,
        IrType::UInt64 | IrType::USize | IrType::Float | IrType::Float32
    )
}

/// The allocations the interpreter makes calling native `decl` through its boxed wrapper: one
/// per argument boxed on the heap, and one for such a result (boxed by the wrapper).
pub(super) fn boxing_heartbeats(decl: &impl Callable) -> (usize, usize) {
    (
        decl.params().iter().filter(|p| heap_boxed(&p.ty)).count(),
        heap_boxed(decl.result_type()) as usize,
    )
}

impl Translator<'_, '_> {
    /// Counts `n` heartbeats (as many allocations), charged with the rest of the straight-line
    /// run's ([`Translator::flush_heartbeats`]).
    pub(super) fn charge_heartbeats(&mut self, n: usize) -> Result<(), String> {
        self.hb += n as u64;
        Ok(())
    }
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
        if !self.jit.executable() && self.jit.read_in_session(f) {
            return self.session_constant(f, t);
        }
        self.aot_constant_variable(f, t)
    }

    /// spec 015 FR4, spec 044 OQ1: a package constant read through the bound session in a process
    /// running sessions ([`Jit::read_in_session`]): there (`slean_aot_sessions`, a load and a
    /// branch) the session's value (`slean_aot_session_const`), since the module initializers that
    /// set the variables do not run there; elsewhere its module's variable.
    fn session_constant(&mut self, f: &Name, t: &IrType) -> Result<ir::Value, String> {
        let ty = cl_ty(t);
        let flag = self
            .jit
            .declare_data("slean_aot_sessions", Linkage::Import, 1, false)?;
        let addr = self.data_addr(flag);
        let on = self.b.ins().load(types::I8, NOTRAP, addr, 0);
        let session = self.b.create_block();
        let variable = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, ty);
        self.b.ins().brif(on, session, &[], variable, &[]);
        self.b.switch_to_block(session);
        let name = self.jit.cstring(&f.to_string_escaped(true))?;
        let np = self.data_addr(name);
        let bits = self
            .c_call("slean_aot_session_const", &[types::I64], types::I64, &[np])
            .unwrap();
        let v = self.of_slot_bits(bits, ty);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(variable);
        let v = self.aot_constant_variable(f, t)?;
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        Ok(r)
    }

    /// The value of constant `f` in object code from its variable: this module's (through its
    /// once-cell when it has one), another module's of the library (through a lazy slot) or
    /// Lean's own.
    fn aot_constant_variable(&mut self, f: &Name, t: &IrType) -> Result<ir::Value, String> {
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
        // spec 015 FR13: another module's variable through a lazy slot, Lean's own through the
        // GOT.
        let addr = if self.jit.in_library(&sym) {
            self.lazy_addr(&sym)?
        } else {
            let data = self.jit.declare_data(&sym, Linkage::Import, 8, false)?;
            self.data_addr(data)
        };
        Ok(self.b.ins().load(ty, NOTRAP, addr, 0))
    }

    /// spec 015 FR48: whether `f` is a constant this object computes once (its once cell and
    /// initializer), whose read [`Translator::get`] defers to the variable's uses. Not one a
    /// library reads through the session ([`Self::aot_constant`]): its cell is the process's, and
    /// gave every session the first one's value (Mathlib's `ToAdditive.data` holds `[init]`
    /// environment extensions, whose indexes differ between the modules one `lake build` builds).
    pub(super) fn once_constant(&mut self, f: &Name) -> bool {
        self.jit.is_aot()
            && self
                .jit
                .unit()
                .consts
                .get(&intern(f))
                .is_some_and(|c| c.once.is_some())
            && (self.jit.executable() || !self.jit.read_in_session(f))
    }

    /// The value of `f`, a constant this object computes once ([`Self::once_constant`]), read
    /// here.
    pub(super) fn once_constant_value(&mut self, f: &Name) -> Option<ir::Value> {
        let c = self.jit.unit().consts.get(&intern(f)).cloned()?;
        let once = c.once?;
        Some(self.once_local(c.value, once, &c.ty))
    }

    /// The address of `sym`, which another module of the library defines, through this object's
    /// lazy slot for it (spec 015 FR13): `slean_aot_resolve` looks it up at its first use, as the
    /// dynamic loader would have bound it (in the process's global scope, so an overlay library's
    /// definition comes first, FR8), and the slot keeps it.
    pub(super) fn lazy_addr(&mut self, sym: &str) -> Result<ir::Value, String> {
        let slot = self.jit.lazy_slot(sym)?;
        let cell = self.data_addr(slot);
        let p = self.b.ins().load(types::I64, NOTRAP, cell, 0);
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(p, join, &[p.into()], slow, &[]);
        self.b.switch_to_block(slow);
        let name = self.jit.cstring(sym)?;
        let np = self.data_addr(name);
        let a = self
            .c_call("slean_aot_resolve", &[types::I64], types::I64, &[np])
            .unwrap();
        self.b.ins().store(NOTRAP, a, cell, 0);
        self.b.ins().jump(join, &[a.into()]);
        self.b.switch_to_block(join);
        Ok(r)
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

/// Statistics of a compiled module, and what its compilation read of other modules.
#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub functions: usize,
    pub constants: usize,
    /// spec 015 FR7: the object is up to date while its own module is unchanged and these hold.
    pub reads: Reads,
}

/// Compiles the IR of module `info` (declarations from `env`) to an object file of a workspace's
/// library at `out`.
pub fn compile_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
) -> Result<Stats, String> {
    compile_module_opts(env, info, out, None, false, Order::Interpreted)
}

/// spec 017 DEC-10: [`compile_module`] for an executable (`lean_exe`): the linker binds the
/// program's modules to each other, and the module defining Lean's `main` defines C's, as Lean's
/// C backend does (`emitMainFn`).
pub fn compile_executable_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
    order: Order<'_>,
) -> Result<Stats, String> {
    compile_module_opts(env, info, out, None, true, order)
}

/// What says the order in which a module's initializer runs its declarations (spec 015 FR82).
#[derive(Clone, Copy)]
pub enum Order<'a> {
    /// The module's C.
    C(&'a str),
    /// Its other files. They do not always: the module cannot be compiled then.
    Files,
    /// `lean`'s, which interprets the module: a workspace library's (FR4).
    Interpreted,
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
        if let Order::Interpreted = self {
            let run = |(decl, by, _): &&Init| Step::Run {
                decl: decl.clone(),
                by: by.clone(),
            };
            let computed = consts.into_iter().map(Step::Compute);
            return Ok(inits.iter().map(run).chain(computed).collect());
        }
        let impure = |c: &Name| init_order::impure(c, &|f| env.body(f), &|d| of_package(env, d));
        let at = env.places(&info.name)?;
        init_order::listed(&inits, consts, &at, &impure)
    }
}

/// [`compile_module`] with the escape summary of the batch it compiles in (spec 015 FR24), for an
/// executable or a shared library ([`Unit::executable`]), its initializer in the order `order` says.
fn compile_module_opts(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
    summary: Option<Arc<super::escape::Summary>>,
    executable: bool,
    order: Order<'_>,
) -> Result<Stats, String> {
    let own = info.decls.iter().cloned().collect();
    let rec = Arc::new(Recording::new(env, own));
    let mut stats = compile_module_with(rec.clone(), info, order, out, summary, executable)?;
    stats.reads = rec.reads();
    Ok(stats)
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

/// The object of module `info` at `out`. Its passes are given a [`Recording`], not an environment:
/// what they read of other modules is on record (spec 015 FR7).
fn compile_module_with(
    env: Arc<Recording>,
    info: Arc<ModuleInfo>,
    order: Order<'_>,
    out: &Path,
    batch_summary: Option<Arc<super::escape::Summary>>,
    executable: bool,
) -> Result<Stats, String> {
    let library = matches!(order, Order::Interpreted);
    let plan = order.plan(&*env, &info)?;
    let isa = super::host_isa(true)?;
    let mut builder = ObjectBuilder::new(isa, info.name.to_string(), default_libcall_names())
        .map_err(|e| e.to_string())?;
    // The `.eh_frame` is written by `write_eh_frame`, with PC-relative function addresses.
    builder.unwind_info(false);
    let module = ObjectModule::new(builder);
    let jit_env: Arc<dyn JitEnv> = env.clone();
    let mut jit = Jit {
        ctx: module.make_context(),
        backend: Backend::Aot(Box::new(Unit {
            module,
            executable,
            reuses_cells: executable && slean_base::tune("reuse-cells") == Some(1u32),
            library,
            consts: FxMap::default(),
            data: FxMap::default(),
            cstrings: FxMap::default(),
            lits: FxMap::default(),
            lit_values: Vec::new(),
            lits_once: None,
            reference_native: FxMap::default(),
            session_dependent: FxMap::default(),
            lazy: FxMap::default(),
            unwind: Vec::new(),
            #[cfg(windows)]
            win_unwind: Vec::new(),
        })),
        fctx: FunctionBuilderContext::new(),
        env: jit_env,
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
        cells: Default::default(),
    };
    let mut stats = Stats::default();
    // The declarations the module's initializers always set ([`init_fn`]).
    let builtin = |d: &Name| info.inits.iter().any(|(i, _, builtin)| *builtin && i == d);
    let set: crate::code::FxSet<&Name> = (plan.iter().flat_map(|(_, steps)| steps))
        .filter_map(|s| match s {
            Step::Run { decl, by } if !by.is_anonymous() => Some(decl),
            _ => None,
        })
        .filter(|d| !(library && builtin(d)))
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
    // The lazy slots, weak definitions in every object that uses them, are hidden: the library
    // links one per symbol, which it does not export (spec 015 FR13).
    for &id in unit.lazy.values() {
        let s = product.data_symbol(id);
        product.object.symbol_mut(s).scope = cranelift_object::object::SymbolScope::Linkage;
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

    /// Calls the module initializer `sym(builtin)`, returning its error if it fails: through a
    /// lazy slot when the module is a package's (`lazy`: another module of the library, spec 015
    /// FR13), so that an overlay library's initializer of that module runs, not the base's (FR8);
    /// directly in an executable's object, whose linker binds it (spec 017 DEC-10).
    fn call_init(&mut self, sym: &str, lazy: bool) -> Result<(), String> {
        let res = if lazy && !self.t.jit.executable() {
            let p = self.t.lazy_addr(sym)?;
            let mut sig = self.t.jit.m().make_signature();
            sig.params.push(AbiParam::new(types::I8).uext());
            sig.returns.push(AbiParam::new(types::I64));
            let sig = self.t.b.import_signature(sig);
            let c = self.t.b.ins().call_indirect(sig, p, &[self.builtin]);
            self.t.b.inst_results(c)[0]
        } else {
            let f = self.t.c_func(sym, &[types::I8], types::I64);
            let c = self.t.b.ins().call(f, &[self.builtin]);
            self.t.b.inst_results(c)[0]
        };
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
    // Imports of this phase, by their initializers' names, and whether they are a package's
    // (in the library: called through lazy slots, spec 015 FR13).
    let imports: Vec<(String, bool)> = info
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
            (module_init_fn_name(m, pkg.as_deref(), p), pkg.is_some())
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
            for (i, lazy) in &imports {
                f.call_init(i, *lazy)?;
            }
            // `emitDeclInit`. (A constant made as data needs no code, and one another way sets is
            // computed when that ran.)
            let library = f.t.jit.unit().library;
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
                // The interpreter runs no `[builtin_init]` declaration of an import: a library does
                // not either, unless it is initialized as builtin. C code always runs them.
                let builtin = info.inits.iter().any(|(i, _, b)| *b && i == d);
                let skip = if library && builtin {
                    let run = f.t.b.create_block();
                    let skip = f.t.b.create_block();
                    f.t.b.ins().brif(f.builtin, run, &[], skip, &[]);
                    f.t.b.switch_to_block(run);
                    Some(skip)
                } else {
                    None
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
                    // A library's `[builtin_init]` constant also has a once-cell (its body
                    // computes it when not initialized as builtin): mark it computed.
                    if c.once.is_some() {
                        let base = f.t.data_addr(c.value);
                        let one = f.t.b.ins().iconst(types::I32, 1);
                        f.t.b.ins().store(NOTRAP, one, base, ONCE_CELL);
                    }
                    f.t.dec(res, false);
                }
                if let Some(skip) = skip {
                    f.t.b.ins().jump(skip, &[]);
                    f.t.b.switch_to_block(skip);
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
    // Imports' initializers (a package's through lazy slots, spec 015 FR13), then the module's
    // own phases (this object's).
    let mut calls: Vec<(String, bool)> = info
        .imports
        .iter()
        .map(|(m, _, pkg)| {
            (
                module_init_fn_name(m, pkg.as_deref(), IrPhases::All),
                pkg.is_some(),
            )
        })
        .collect();
    calls.push((
        module_init_fn_name(&info.name, info.package.as_deref(), IrPhases::Runtime),
        false,
    ));
    calls.push((
        module_init_fn_name(&info.name, info.package.as_deref(), IrPhases::Comptime),
        false,
    ));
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
            for (c, lazy) in &calls {
                f.call_init(c, *lazy)?;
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

/// Compiles the modules `mods` of `env` into object files under `dir` (`<Module>.o`), on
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
                        compile_module_opts(env, m.clone(), &out, summary, false, Order::Files)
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

/// The prefix of the C symbols of packages' declarations (`mkPackageSymbolPrefix`: `lp_<pkg>_`),
/// which only an ahead-of-time library defines (spec 015 FR13).
const PACKAGE_SYMBOL_PREFIX: &str = "lp_";

/// Whether a package declares `d`, not Lean: the package of the module that declares it, as the
/// symbol of its name says (`JitEnv::symbol_stem`), not the symbol `@[export]` gives it. By that
/// one an exported constant, or one an exported function computes, counted as Lean's own, the
/// same for every session (spec 015 FR48).
fn of_package(env: &dyn JitEnv, d: &impl Callable) -> bool {
    env.symbol_stem(d.name()).starts_with(PACKAGE_SYMBOL_PREFIX)
}

/// Whether object code reaches the library's definition `sym` only through lazy slots (spec 015
/// FR13): a package's declaration, or a module initializer of any phase (a package module's:
/// Lake's modules' symbols stay preemptible whatever they are).
fn lazily_reached(sym: &str) -> bool {
    sym.starts_with(PACKAGE_SYMBOL_PREFIX)
        || ["", "runtime_", "meta_"].iter().any(|phase| {
            sym.strip_prefix(phase)
                .is_some_and(|s| s.starts_with("initialize_"))
        })
}

/// Links object files into the shared library `out` with the system C compiler driver (`cc`):
/// the runtime and Lean's libraries provide the undefined symbols when it is loaded. The
/// library is linked next to `out` and renamed into place: a process may have the old one
/// mapped.
///
/// spec 015 FR13: objects reach packages' declarations and initializers in other modules
/// through lazy slots, never by relocation, so each object's references to those of its own are
/// bound to them here, with no symbol lookup when the library loads (`--dynamic-list`: every
/// symbol stays exported for `dlsym`). Every other symbol stays preemptible, as before: those of
/// Lake's modules (slean's `lake` defines them too, and its own definitions interpose) and the
/// rest (`@[export]` names, the heartbeat switch).
///
/// spec 003 FR14: the library is sealed under this user's key ([`crate::jit::seal`]) as it is
/// renamed into place, since slean loads a cached library only with its seal.
pub fn link_shared(objs: &[PathBuf], out: &Path) -> Result<(), String> {
    let key = crate::jit::seal::key()?;
    link_shared_sealed(objs, out, &key)?;
    // The functions of Lean's own libraries it calls that this slean lacks natively: their shim
    // (spec 015 FR18), which the loader loads first.
    crate::jit::shim::note_shim_for_library(out, &key)
}

/// [`link_shared`], sealed under `key`.
pub fn link_shared_sealed(
    objs: &[PathBuf],
    out: &Path,
    key: &crate::jit::seal::Key,
) -> Result<(), String> {
    link_shared_sealed_with(objs, out, key, &[])
}

/// [`link_shared_sealed`] with the linker arguments `extra` too (an executable's shim's SONAME and
/// initializer alias, spec 035 FR10).
pub fn link_shared_sealed_with(
    objs: &[PathBuf],
    out: &Path,
    key: &crate::jit::seal::Key,
    extra: &[String],
) -> Result<(), String> {
    // The link's own files, named for this link alone: processes (Lake's jobs) and threads may link
    // the same library at once, and each removes its files when its link is done.
    let tag = unique_tag();
    // A response file: Mathlib has thousands of modules.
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
    let list = out.with_extension(format!("{tag}.dynlist"));
    let mut preemptible = Vec::new();
    for o in objs {
        if o.extension().is_none_or(|e| e != "o") {
            continue;
        }
        let lake_object = o
            .file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with("Lake."));
        for s in defined_symbols(o)? {
            if lake_object || !lazily_reached(&s) {
                preemptible.push(s);
            }
        }
    }
    // Every reference within the library binds to its definition (`-Bsymbolic`), but the
    // dynamic list's symbols (C symbols: no quoting; the heartbeat switch is in every object).
    preemptible.sort();
    preemptible.dedup();
    let bind = if preemptible.is_empty() || cfg!(target_vendor = "apple") || cfg!(windows) {
        "-Wl,-Bsymbolic".to_string()
    } else {
        let mut text = String::from("{\n");
        for s in &preemptible {
            text.push_str(&format!("  {s};\n"));
        }
        text.push_str("};\n");
        std::fs::write(&list, text).map_err(|e| format!("{}: {e}", list.display()))?;
        format!("-Wl,--dynamic-list={}", list.display())
    };
    let tmp = out.with_extension(format!("{tag}.tmp"));
    let mut cc = std::process::Command::new(if cfg!(windows) { "clang" } else { "cc" });
    if cfg!(target_vendor = "apple") {
        // Mach-O (spec 035 FR7): references to the host slean resolve when the library is
        // loaded, as `-shared` leaves them undefined on Linux; the two-level namespace already
        // binds the library's own references to its definitions (no `-Bsymbolic`), except the
        // interposable list's (Mach-O names: a leading underscore).
        cc.args(["-dynamiclib", "-Wl,-undefined,dynamic_lookup"]);
        if !preemptible.is_empty() {
            let text: String = preemptible.iter().map(|s| format!("_{s}\n")).collect();
            std::fs::write(&list, text).map_err(|e| format!("{}: {e}", list.display()))?;
            cc.arg(format!("-Wl,-interposable_list,{}", list.display()));
        }
    } else if cfg!(windows) {
        // Windows PE/COFF (spec 035 FR11): DLLs always bind intra-DLL references directly; export
        // every global definition so `GetProcAddress` finds all module symbols.
        cc.args(["-shared", "-Wl,--export-all-symbols"]);
    } else {
        cc.arg("-shared").arg(bind);
    }
    let status = cc
        .args(extra)
        .arg("-o")
        .arg(&tmp)
        .arg(format!("@{}", rsp.display()))
        .status()
        .map_err(|e| format!("cc: {e}"))?;
    let _ = std::fs::remove_file(&rsp);
    let _ = std::fs::remove_file(&list);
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

/// The global symbols the object file `path` defines and exports (not the hidden ones), by their C
/// names: an ELF object's as they are, a Mach-O object's without the leading underscore (spec 035
/// FR7).
fn defined_symbols(path: &Path) -> Result<Vec<String>, String> {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    use cranelift_object::object::{BinaryFormat, SymbolScope};
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let f = cranelift_object::object::File::parse(&*data)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let macho = f.format() == BinaryFormat::MachO;
    let coff = f.format() == BinaryFormat::Coff;
    Ok(f.symbols()
        .filter(|s| {
            s.is_global()
                && s.is_definition()
                && (s.scope() == SymbolScope::Dynamic
                    || (coff && s.scope() == SymbolScope::Linkage))
        })
        .filter_map(|s| s.name().ok())
        .map(|n| match n.strip_prefix('_') {
            Some(c) if macho => c.to_string(),
            _ => n.to_string(),
        })
        .collect())
}

/// spec 015 FR13: the address of the symbol `name` (a C string) for a library's lazy slot, at its
/// first use: from the libraries slean loaded, the first loaded first (an overlay's definitions
/// before its base's, FR8), as the dynamic loader binds a symbol only they define. An undefined
/// symbol raises the interpreter's error.
///
/// # Safety
/// `name` is a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_aot_resolve(name: *const std::ffi::c_char) -> usize {
    // SAFETY: a NUL-terminated symbol name in an object's read-only data.
    let name = unsafe { std::ffi::CStr::from_ptr(name) };
    let p = crate::abi::lookup_loaded_symbol(name);
    if p.is_null() {
        crate::interp::throw(format!(
            "ahead-of-time library: undefined symbol '{}'",
            name.to_string_lossy()
        ));
    }
    p as usize
}

/// The slean-ir version that produced an object (a hash of its sources, build.rs), for traces.
pub const VERSION: &str = env!("SLEAN_INTERNAL_IR_COMMIT");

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
/// a pack holds and no file on disk (spec 015 FR4, spec 017 FR54: the Lean core's `core.slean`, a
/// CDN package's `cdn.package.slean`, a module's own `.slean`, a package's compacted
/// `<Pkg>.package.slean`), Lake's hash of the part as the pack records it, else, in a pack
/// without Lake's records (the core's), the holding pack's identity, which changes with the module
/// (slean-pack's `held_ir_hash`, which looks the pack up once).
pub fn ir_hash(ir: &Path) -> Result<String, String> {
    // A module a pack holds: Lake's hash of its `.ir` part when it has one (the module system's
    // IR), else of the part `ir` names, as its `.hash` file would hold it, so the update and the
    // loader agree whichever path they name. It stays the same when the module pack is compacted
    // into its package pack, whose identity (for a pack without Lake's records) changes with each
    // of its modules.
    file_hash(ir, slean_pack::adapter::held_ir_hash)
}

/// spec 015 FR71: what tells an update whether a module changed at all since its object was found
/// current, before anything of it is read: the hashes of its IR and of its `.olean`, which holds
/// what the compiler reads and a module system's `.ir` lacks (export names, builtin initializers,
/// `meta` marks). `ir` is the file holding its IR, or its `.olean`, as [`ir_hash`]'s.
pub fn module_key(ir: &Path) -> Result<String, String> {
    let olean = file_hash(&ir.with_extension("olean"), |p| {
        let part = slean_pack::adapter::held_part_hash(p).map(|h| h.to_string());
        part.or_else(|| slean_pack::adapter::held_ir_hash(p))
    })?;
    Ok(format!("{} {olean}", ir_hash(ir)?))
}

/// Lake's hash of the file `path` (`<path>.hash`), else a hash of its bytes, else, with no file
/// there, what `held` says of the pack holding it.
fn file_hash(path: &Path, held: impl Fn(&Path) -> Option<String>) -> Result<String, String> {
    let mut h = path.as_os_str().to_owned();
    h.push(".hash");
    if let Ok(s) = std::fs::read_to_string(&h) {
        return Ok(s.trim().to_string());
    }
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => return held(path).ok_or_else(|| format!("{}: {e}", path.display())),
    };
    use std::hash::Hasher;
    let mut f = crate::code::FxHasher::default();
    f.write(&bytes);
    Ok(format!("fx{:016x}", f.finish()))
}

/// The manifest of an ahead-of-time library (`manifest.toml` next to it): the modules it was
/// compiled from, with their IR files and hashes. The library is loaded only while every one of
/// them is unchanged.
#[derive(Debug, Clone, Default)]
pub struct Manifest {
    pub lib: PathBuf,
    /// Module name, IR file, IR hash ([`ir_hash`]).
    pub modules: Vec<(String, PathBuf, String)>,
}

impl Manifest {
    pub fn write(&self, path: &Path) -> Result<(), String> {
        let mut t = toml::Table::new();
        t.insert(
            "lib".into(),
            toml::Value::String(self.lib.to_string_lossy().into_owned()),
        );
        let mods: Vec<toml::Value> = self
            .modules
            .iter()
            .map(|(name, ir, hash)| {
                let mut m = toml::Table::new();
                m.insert("name".into(), toml::Value::String(name.clone()));
                m.insert(
                    "ir".into(),
                    toml::Value::String(ir.to_string_lossy().into_owned()),
                );
                m.insert("hash".into(), toml::Value::String(hash.clone()));
                toml::Value::Table(m)
            })
            .collect();
        t.insert("module".into(), toml::Value::Array(mods));
        let s = format!(
            "# Native code of the modules below, compiled by `slean build --aot`; slean loads the\n# library only while every module's IR hash is unchanged.\n{}",
            toml::to_string(&t).map_err(|e| e.to_string())?
        );
        let tmp = path.with_extension(format!("tmp{}", unique_tag()));
        std::fs::write(&tmp, s).map_err(|e| format!("{}: {e}", tmp.display()))?;
        std::fs::rename(&tmp, path).map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn read(path: &Path) -> Result<Manifest, String> {
        let s = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let t: toml::Table = s.parse().map_err(|e| format!("{}: {e}", path.display()))?;
        let str_of = |v: &toml::Value| v.as_str().map(str::to_string);
        let lib = t
            .get("lib")
            .and_then(str_of)
            .ok_or_else(|| format!("{}: no lib", path.display()))?;
        let mut modules = Vec::new();
        for m in t
            .get("module")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let get = |k: &str| m.get(k).and_then(str_of);
            match (get("name"), get("ir"), get("hash")) {
                (Some(n), Some(ir), Some(h)) => modules.push((n, PathBuf::from(ir), h)),
                _ => return Err(format!("{}: malformed module entry", path.display())),
            }
        }
        Ok(Manifest {
            lib: PathBuf::from(lib),
            modules,
        })
    }

    /// Why the library is out of date, if it is: a module whose IR changed, or a missing file.
    pub fn stale(&self) -> Option<String> {
        if !self.lib.is_file() {
            return Some(format!("{} is missing", self.lib.display()));
        }
        for (name, ir, hash) in &self.modules {
            match ir_hash(ir) {
                Ok(h) if &h == hash => {}
                Ok(_) => return Some(format!("{name} changed since the library was built")),
                Err(e) => return Some(e),
            }
        }
        None
    }
}

/// The manifest an ahead-of-time library of the package whose Lean library directory is
/// `lib_dir` would have: `<pkg>/.lake/build/slean/manifest.toml` for
/// `<pkg>/.lake/build/lib/lean`.
pub fn manifest_for_lib_dir(lib_dir: &Path) -> Option<PathBuf> {
    let build = lib_dir.parent()?.parent()?;
    Some(build.join("slean").join("manifest.toml"))
}

/// The file next to each manifest that loading reads (once per directory, at the first import
/// from it): the library, the compiler that built it ([`compiler_key`]), then a line
/// `<module> <IR hash>` per module of this package in the library ([`LibraryIndex`]).
pub const LIBRARY_FILE: &str = "library";

/// The contents of a [`LIBRARY_FILE`].
#[derive(Debug, Clone, PartialEq, Default)]
pub struct LibraryIndex {
    pub lib: PathBuf,
    pub compiler: String,
    /// Module key ([`slean_base::modname`]) → the IR hash its object was compiled from.
    pub members: crate::code::FxMap<String, String>,
}

impl LibraryIndex {
    pub fn write(&self, path: &Path) -> Result<(), String> {
        let mut s = format!("{}\n{}\n", self.lib.display(), self.compiler);
        let mut members: Vec<_> = self.members.iter().collect();
        members.sort();
        for (m, h) in members {
            s.push_str(&format!("{m} {h}\n"));
        }
        let tmp = path.with_extension(format!("tmp{}", unique_tag()));
        std::fs::write(&tmp, s).map_err(|e| format!("{}: {e}", tmp.display()))?;
        std::fs::rename(&tmp, path).map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn read(path: &Path) -> Option<LibraryIndex> {
        let s = std::fs::read_to_string(path).ok()?;
        let mut lines = s.lines();
        let lib = PathBuf::from(lines.next()?);
        let compiler = lines.next()?.to_string();
        // (spec 017 FR45: each module by its key, [`slean_base::modname`]: the driver writes Lean's
        // escaped names, `ErdosProblems.«103»`, which the imports' keys spell `ErdosProblems.103`)
        let members = lines
            .filter_map(|l| {
                let (m, h) = l.split_once(' ')?;
                Some((
                    slean_base::modname::join(&slean_base::modname::split(m)),
                    h.to_string(),
                ))
            })
            .collect();
        Some(LibraryIndex {
            lib,
            compiler,
            members,
        })
    }
}

/// The file next to [`LIBRARY_FILE`], in its format, of the modules relinked since the base
/// library into a small overlay library (spec 015 FR8). An imported module whose IR hash is the
/// overlay's entry is the overlay's member; the overlay is loaded before the base so that its
/// symbols interpose.
pub const OVERLAY_FILE: &str = "library.overlay";

/// Whether an imported module's native code is the module as it is now, in what may load
/// ([`versions`]): with the overlay before the base, and with the base alone; or why not.
#[derive(Debug, PartialEq)]
pub struct Versions {
    /// Whether the overlay holds the module.
    pub overlaid: bool,
    pub pair: Result<(), String>,
    pub alone: Result<(), String>,
}

/// spec 015 FR8: the versions of `module` (its current IR hash `current`) that run. With the
/// overlay loaded before the base, the overlay's symbols interpose, so the overlay's version runs
/// when it holds one, whatever version that is, and the base's otherwise; with the base alone,
/// the base's (none when only the overlay has the module: it is interpreted then). `None` for a
/// module of neither library.
pub fn versions(
    module: &str,
    current: Option<&str>,
    base: Option<&LibraryIndex>,
    overlay: Option<&LibraryIndex>,
) -> Option<Versions> {
    let held = |ix: Option<&LibraryIndex>| ix.and_then(|ix| ix.members.get(module)).cloned();
    let (b, o) = (held(base), held(overlay));
    let verdict = |h: &Option<String>| {
        if h.is_none() || h.as_deref() == current {
            Ok(())
        } else {
            Err(format!("{module} changed since the library was built"))
        }
    };
    (b.is_some() || o.is_some()).then(|| Versions {
        overlaid: o.is_some(),
        pair: verdict(if o.is_some() { &o } else { &b }),
        alone: verdict(&b),
    })
}

/// A Lean library directory with an ahead-of-time library.
struct LazyDir {
    lib_dir: PathBuf,
    /// `lib_dir` as imported paths spell it.
    key: DirKey,
    slean_dir: PathBuf,
    /// Its [`LIBRARY_FILE`], read at the first import from this directory.
    index: Option<Option<LibraryIndex>>,
    /// Its [`OVERLAY_FILE`], read with the index.
    overlay: Option<Option<LibraryIndex>>,
}

impl LazyDir {
    /// The library directory `lib_dir`, when it has an ahead-of-time library.
    fn of(lib_dir: &Path) -> Option<LazyDir> {
        let m = manifest_for_lib_dir(lib_dir)?;
        m.is_file().then(|| LazyDir {
            lib_dir: lib_dir.to_path_buf(),
            key: DirKey::new(lib_dir),
            slean_dir: m.parent().unwrap().to_path_buf(),
            index: None,
            overlay: None,
        })
    }

    /// Its library's index and its overlay's, each read once.
    fn indexes(&mut self) -> (&Option<LibraryIndex>, &Option<LibraryIndex>) {
        let read = |file: &str| LibraryIndex::read(&self.slean_dir.join(file));
        (
            self.index.get_or_insert_with(|| read(LIBRARY_FILE)),
            self.overlay.get_or_insert_with(|| read(OVERLAY_FILE)),
        )
    }
}

/// A library file and the compiler that built it ([`compiler_key`]).
type LibraryId = (PathBuf, String);

/// spec 015 FR8: a workspace's library with an imported member, the base and the overlay decided
/// together: the overlay is linked against the base, so loading it loads the base, and its
/// symbols interpose on the base's. Checked apart, an overlay was loaded for a current module
/// while it held another one's older version, or loaded a base that did, and that module's code
/// before its last edit ran (Dec 21).
#[derive(Default)]
struct LazyLib {
    base: Option<LibraryId>,
    overlay: Option<LibraryId>,
    /// Whether a module imported so far lets it load ([`note_import`]).
    wanted: bool,
    /// Some module imported so far is in the overlay.
    overlaid: bool,
    /// The first module imported so far whose code is not current in the pair, and in the base
    /// alone ([`Versions`]).
    pair: Option<String>,
    alone: Option<String>,
    /// Once decided: what was loaded.
    loaded: Option<Loaded>,
}

/// What of a [`LazyLib`] was loaded.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Loaded {
    Neither,
    Base,
    /// The overlay, then the base.
    Pair,
}

impl LazyLib {
    /// Notes the versions `v` of an imported module.
    fn note(&mut self, v: Versions) {
        self.overlaid |= v.overlaid;
        self.pair = self.pair.take().or(v.pair.err());
        self.alone = self.alone.take().or(v.alone.err());
    }

    /// The files loaded, in the order they were.
    fn files(&self) -> Vec<PathBuf> {
        let file = |l: &Option<LibraryId>| l.as_ref().map(|(f, _)| f.clone());
        match self.loaded {
            Some(Loaded::Pair) => file(&self.overlay)
                .into_iter()
                .chain(file(&self.base))
                .collect(),
            Some(Loaded::Base) => file(&self.base).into_iter().collect(),
            _ => Vec::new(),
        }
    }

    /// What may load, given this slean's `compiler`: the pair when an imported module is in the
    /// overlay, else (or when the pair may not) the base alone; with why each that may not does
    /// not.
    fn decide(&self, compiler: &str) -> (Loaded, Vec<(PathBuf, String)>) {
        let refused = |lib: &Option<LibraryId>, stale: &Option<String>| match (lib, stale) {
            (None, _) => Some("its base library is unknown".to_string()),
            (_, Some(why)) => Some(why.clone()),
            (Some((_, by)), None) if by != compiler => {
                Some(format!("built by another slean ({by})"))
            }
            _ => None,
        };
        let mut not = Vec::new();
        if self.overlaid
            && let Some((overlay, _)) = &self.overlay
        {
            match refused(&self.overlay, &self.pair).or_else(|| refused(&self.base, &self.pair)) {
                None => return (Loaded::Pair, not),
                Some(why) => not.push((overlay.clone(), why)),
            }
        }
        match refused(&self.base, &self.alone) {
            None => (Loaded::Base, not),
            Some(why) => {
                if let Some((lib, _)) = &self.base {
                    not.push((lib.clone(), why));
                }
                (Loaded::Neither, not)
            }
        }
    }
}

/// Ahead-of-time libraries this process may load. Each is decided at the first use of native
/// code after one of its members was imported ([`note_import`]): imports are read before any
/// module initializer runs, so the decision sees every imported member.
#[derive(Default)]
struct Lazy {
    dirs: Vec<LazyDir>,
    libs: Vec<LazyLib>,
    /// The members imported that no library loads for, not checked yet ([`note_import`]).
    unchecked: crate::code::FxSet<(PathBuf, Option<String>)>,
}

static LAZY: slean_base::sync::Mutex<Option<Lazy>> = slean_base::sync::Mutex::new(None);
/// Some directory has a library ([`register`]).
static REGISTERED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Some library with an imported member is undecided.
static PENDING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// spec 015 FR4, spec 044 OQ1: a process running sessions retired a library it had loaded
/// ([`note_import`]).
static RETIRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 015 FR4, spec 044 OQ1: whether this process, running sessions, retired an ahead-of-time
/// library it had loaded because a module of it was rebuilt since: a long-lived process (the
/// session server) should end, so that the next runs start one that loads the library the next
/// update links.
pub fn retired_a_library() -> bool {
    RETIRED.load(std::sync::atomic::Ordering::Acquire)
}

/// At startup, when asked for ([`slean_base::env::aot_asked_for`]): notes the Lean library directories of `search_path`
/// that have an ahead-of-time library (one `stat` each). Nothing is read or loaded unless modules
/// from them are imported.
pub fn register(search_path: &[PathBuf]) {
    if !slean_base::env::aot_asked_for() {
        return;
    }
    let dirs: Vec<LazyDir> = search_path.iter().filter_map(|d| LazyDir::of(d)).collect();
    if dirs.is_empty() {
        return;
    }
    *LAZY.lock().unwrap() = Some(Lazy {
        dirs,
        ..Default::default()
    });
    REGISTERED.store(true, std::sync::atomic::Ordering::Release);
}

/// spec 015 FR4, spec 044 OQ1: notes, in a process running sessions, the Lean library directories
/// of a session's search path (a module build's, in `lake build`'s own process, whose environment
/// may lack them) that have an ahead-of-time library, beside those noted before, whose decisions
/// and libraries stay. None unless asked for ([`slean_base::env::aot_asked_for`]).
pub fn note_search_path(search_path: &[PathBuf]) {
    if !slean_base::env::aot_asked_for() {
        return;
    }
    let mut g = LAZY.lock().unwrap();
    let lazy = g.get_or_insert_with(Lazy::default);
    for d in search_path {
        if lazy.dirs.iter().any(|e| &e.lib_dir == d) {
            continue;
        }
        if let Some(d) = LazyDir::of(d) {
            lazy.dirs.push(d);
            REGISTERED.store(true, std::sync::atomic::Ordering::Release);
        }
    }
}

/// Whether the bytes of a path spell it as its components do: no empty and no `.` components,
/// which the comparison of components skips (`..` components it keeps, as bytes do), and no
/// trailing separator. One pass over the bytes.
fn spelled_as_components(b: &[u8]) -> bool {
    let mut start = 0;
    for i in 0..=b.len() {
        if i == b.len() || b[i] == b'/' {
            let c = &b[start..i];
            // An empty component is a doubled or trailing separator (not the root's).
            if (c.is_empty() && i > 0) || c == b"." {
                return false;
            }
            start = i + 1;
        }
    }
    true
}

/// A library directory as imported paths spell it ([`import_dir`]).
struct DirKey {
    /// Its bytes, without trailing separators (but the root's).
    bytes: Vec<u8>,
    /// Whether they spell it as its components do.
    spelled: bool,
}

impl DirKey {
    fn new(dir: &Path) -> DirKey {
        #[cfg(unix)]
        let b = {
            use std::os::unix::ffi::OsStrExt;
            dir.as_os_str().as_bytes()
        };
        #[cfg(not(unix))]
        let owned = dir.to_string_lossy().into_owned().into_bytes();
        #[cfg(not(unix))]
        let b = owned.as_slice();
        let mut b = b;
        while b.len() > 1 && b.ends_with(b"/") {
            b = &b[..b.len() - 1];
        }
        DirKey {
            bytes: b.to_vec(),
            spelled: cfg!(unix) && spelled_as_components(b),
        }
    }
}

/// The first of the library directories `dirs` that the imported `.olean` path `p` is under, and
/// its path there, as `Path::strip_prefix` says.
fn import_dir<'a, D>(
    p: &'a Path,
    dirs: &[D],
    key: impl Fn(&D) -> (&Path, &DirKey),
) -> Option<(usize, &'a Path)> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let pb = p.as_os_str().as_bytes();
        if !spelled_as_components(pb) || dirs.iter().any(|d| !key(d).1.spelled) {
            return dirs
                .iter()
                .enumerate()
                .find_map(|(i, d)| p.strip_prefix(key(d).0).ok().map(|rel| (i, rel)));
        }
        dirs.iter().enumerate().find_map(|(i, d)| {
            let k = key(d).1;
            let rest = pb.strip_prefix(&k.bytes[..])?;
            let rest = if k.bytes == b"/" || rest.is_empty() {
                rest
            } else {
                rest.strip_prefix(b"/")?
            };
            Some((i, Path::new(std::ffi::OsStr::from_bytes(rest))))
        })
    }
    #[cfg(not(unix))]
    {
        dirs.iter()
            .enumerate()
            .find_map(|(i, d)| p.strip_prefix(key(d).0).ok().map(|rel| (i, rel)))
    }
}

/// Called with each module an import reads, for its data or for its IR alone, before any module
/// initializer runs (`olean`: the path its `.olean` has or would have; `module`: its key, when the
/// reader knows it, else the path under its library directory says it): if the module belongs to
/// an ahead-of-time library, records whether its object is current (the IR hash it was compiled
/// from against the hash of what was read).
///
/// Without `loads`, no library loads for the module (one a setup file names, or read for its IR
/// alone), but one that loads for another must hold this one as it is now: it is checked when that
/// library is decided, and at once when one is loaded. Not told of them, a build with one
/// dependency in `.olean` files loaded the library for it and ran the workspace's own elaborators
/// as they were before their last edits, and wrote what they gave (Dec 21).
pub fn note_import(olean: &Path, module: Option<&str>, loads: bool) {
    if REGISTERED.load(std::sync::atomic::Ordering::Acquire)
        && let Some(lazy) = LAZY.lock().unwrap().as_mut()
    {
        lazy.note(olean, module, loads);
    }
}

impl Lazy {
    /// [`note_import`].
    fn note(&mut self, olean: &Path, module: Option<&str>, loads: bool) {
        if loads || self.libs.iter().any(|l| !l.files().is_empty()) {
            note_member(self, olean, module, loads);
        } else if member_dir(self, olean, module).is_some() {
            (self.unchecked).insert((olean.to_path_buf(), module.map(str::to_string)));
        }
    }
}

/// The library directory of [`note_import`]'s module and its key: the directory whose library
/// holds the module of the key given (a file it was read from may be elsewhere, in Lake's artifact
/// cache), else the one `olean` is under.
fn member_dir(lazy: &mut Lazy, olean: &Path, module: Option<&str>) -> Option<(usize, String)> {
    let Some(m) = module else {
        let (i, rel) = import_dir(olean, &lazy.dirs, |d| (&d.lib_dir, &d.key))?;
        return Some((i, slean_base::modname::of_path(&rel.with_extension(""))?));
    };
    let i = lazy.dirs.iter_mut().position(|d| {
        let (index, overlay) = d.indexes();
        let holds =
            |ix: &Option<LibraryIndex>| ix.as_ref().is_some_and(|ix| ix.members.contains_key(m));
        holds(index) || holds(overlay)
    })?;
    Some((i, m.to_string()))
}

/// [`note_import`] of the module of `olean`, checked now.
fn note_member(lazy: &mut Lazy, olean: &Path, module: Option<&str>, loads: bool) {
    let Some((i, module)) = member_dir(lazy, olean, module) else {
        return;
    };
    let (index, overlay) = lazy.dirs[i].indexes();
    // The module's current IR hash ([`ir_hash`] of what the build compiled): its `.ir.hash`,
    // else (not in the module system) its `.olean.hash`.
    let current = std::fs::read_to_string(olean.with_extension("ir.hash"))
        .map(|s| s.trim().to_string())
        .or_else(|_| ir_hash(olean));
    let Some(v) = versions(
        &module,
        current.as_deref().ok(),
        index.as_ref(),
        overlay.as_ref(),
    ) else {
        // Not a member: the libraries cannot refer to it.
        return;
    };
    let id =
        |ix: &Option<LibraryIndex>| ix.as_ref().map(|ix| (ix.lib.clone(), ix.compiler.clone()));
    let l = lazy_lib(&mut lazy.libs, id(index), id(overlay));
    let stale = match l.loaded {
        None => {
            l.note(v);
            l.wanted |= loads;
            if l.wanted {
                PENDING.store(true, std::sync::atomic::Ordering::Release);
            }
            return;
        }
        Some(Loaded::Neither) => return,
        // Imported after the library was loaded (a later import in the same process, whose files
        // may have changed since): the library cannot be unloaded.
        Some(Loaded::Pair) => v.pair,
        Some(Loaded::Base) => v.alone,
    };
    if let Err(why) = stale {
        retire(l, &why);
    }
}

/// The [`LazyLib`] of `libs` whose base is `base` or whose overlay is `overlay` (an index names
/// each package's members of the workspace's one library, and may lack either), made when there
/// is none.
fn lazy_lib(
    libs: &mut Vec<LazyLib>,
    base: Option<LibraryId>,
    overlay: Option<LibraryId>,
) -> &mut LazyLib {
    let same = |a: &Option<LibraryId>, b: &Option<LibraryId>| {
        a.is_some() && a.as_ref().map(|x| &x.0) == b.as_ref().map(|x| &x.0)
    };
    let i = libs
        .iter()
        .position(|l| same(&l.base, &base) || same(&l.overlay, &overlay))
        .unwrap_or_else(|| {
            libs.push(LazyLib::default());
            libs.len() - 1
        });
    let l = &mut libs[i];
    // (what is loaded stays what it was loaded as)
    if l.loaded.is_none() {
        l.base = l.base.take().or(base);
        l.overlay = l.overlay.take().or(overlay);
    }
    l
}

/// spec 015 FR4, spec 044 OQ1: the loaded library `l`, one of whose modules an import found changed
/// since it was built (a process that imports more than once: one running sessions, the REPL, a
/// program calling `importModules`), implements no declaration any more: its code is the module's
/// older version, and its other members' code may call that. What found it before keeps it (an
/// environment imported before, for which it is current), and what its initializers set.
fn retire(l: &mut LazyLib, why: &str) {
    let files = l.files();
    l.loaded = Some(Loaded::Neither);
    RETIRED.store(true, std::sync::atomic::Ordering::Release);
    for lib in files {
        withdraw(&lib);
        if let Some(t) = slean_base::log("aot") {
            t.write(&format!(
                "slean: retired: {} was loaded before an import found that {why}\n",
                lib.display()
            ));
        }
    }
}

/// Takes the loaded library `lib` out of the objects whose functions implement declarations.
fn withdraw(lib: &Path) {
    if crate::abi::retire_native_object(lib) {
        let file = std::fs::canonicalize(lib).unwrap_or_else(|_| lib.to_path_buf());
        crate::interp::forget_natives_in(&file);
    }
}

/// spec 043 FR10: a snapshot read with `--incr-load` stands for its run's import, so no module is
/// read and [`note_import`] decides nothing. The libraries among `files` (the snapshot's library
/// table: what the process that saved it had loaded, each the same file since, its identity
/// checked) that [`register`]'s directories name are taken as decided as that process decided
/// them, and load at the next [`ensure_loaded`] (overlays first), still checked for their compiler
/// and seal: the table vouches that the imported modules are the files that process found
/// current, and the snapshot's users key it by those modules (Lake's key: each import's trace).
pub fn note_libraries(files: &[&Path]) {
    if REGISTERED.load(std::sync::atomic::Ordering::Acquire)
        && let Some(lazy) = LAZY.lock().unwrap().as_mut()
    {
        lazy.note_libraries(files);
    }
}

impl Lazy {
    /// [`note_libraries`].
    fn note_libraries(&mut self, files: &[&Path]) {
        for d in &mut self.dirs {
            let (index, overlay) = d.indexes();
            let id = |ix: &LibraryIndex| (ix.lib.clone(), ix.compiler.clone());
            let saved = |ix: &&LibraryIndex| files.contains(&ix.lib.as_path());
            let over = overlay.as_ref().filter(saved).map(id);
            // The table names the libraries its closures are in: an overlay's base may not be
            // among them, and loads with it (it is linked against it).
            let overlaid = over.is_some();
            let base = index.as_ref().filter(|ix| overlaid || saved(ix)).map(id);
            if base.is_none() && over.is_none() {
                continue;
            }
            let l = lazy_lib(&mut self.libs, base, over);
            if l.loaded.is_none() {
                l.wanted = true;
                l.overlaid |= overlaid;
                PENDING.store(true, std::sync::atomic::Ordering::Release);
            }
        }
    }
}

/// Loads (`dlopen`, globally) the ahead-of-time library `lib` if its seal holds under this user's
/// key (spec 003 FR14), after the shim its note names (spec 015 FR18: the functions of Lean's own
/// libraries it calls that this slean lacks natively).
fn load_library(lib: &Path) -> Result<(), String> {
    let key = crate::jit::seal::key()?;
    crate::jit::seal::verify_with(&key, lib)?;
    load_verified(&key, lib)
}

/// [`load_library`] for a library whose seal was verified.
fn load_verified(key: &crate::jit::seal::Key, lib: &Path) -> Result<(), String> {
    if let Some(cache) = crate::jit::shim::cache_dir() {
        // What the library can bind: not the functions the JIT compiled and registered here, which
        // no symbol table holds (the shim compiles them again for it).
        let has = |s: &str| crate::abi::bindable(s);
        let search = crate::jit::shim::library_search_path();
        crate::jit::shim::load_library_shim(lib, &search, &cache, &has, key)?;
    }
    crate::abi::load_library(lib)
}

/// spec 015 FR8: the overlay, whose loading loads the base it was linked against, then the base
/// (for symbol lookups); both sealed (spec 003 FR14), checked before either is loaded.
fn load_pair(overlay: &Path, base: &Path) -> Result<(), String> {
    let key = crate::jit::seal::key()?;
    crate::jit::seal::verify_with(&key, base)?;
    crate::jit::seal::verify_with(&key, overlay)?;
    load_verified(&key, overlay)?;
    load_verified(&key, base).inspect_err(|_| withdraw(overlay))
}

/// At the first use of native code (a module initializer, or the interpreter looking up a native
/// symbol) after members were imported: loads each such library if every imported member is
/// current, this slean built it and its seal holds under this user's key (spec 003 FR14).
/// `SLEAN_LOG=aot` says what was decided on stderr, `SLEAN_LOG=aot=<file>` appends it to a file
/// (spec 007 FR4).
pub fn ensure_loaded() -> Vec<Result<PathBuf, String>> {
    if !PENDING.load(std::sync::atomic::Ordering::Acquire) {
        return Vec::new();
    }
    let mut g = LAZY.lock().unwrap();
    g.as_mut().map_or_else(Vec::new, Lazy::load)
}

impl Lazy {
    /// [`ensure_loaded`].
    fn load(&mut self) -> Vec<Result<PathBuf, String>> {
        // Every member imported, those that load nothing too, before anything is decided.
        for (olean, module) in std::mem::take(&mut self.unchecked) {
            note_member(self, &olean, module.as_deref(), false);
        }
        PENDING.store(false, std::sync::atomic::Ordering::Release);
        let compiler = compiler_key();
        let mut out = Vec::new();
        let undecided = |l: &&mut LazyLib| l.wanted && l.loaded.is_none();
        for l in self.libs.iter_mut().filter(undecided) {
            let (mut loaded, mut not) = l.decide(&compiler);
            if let (Loaded::Pair, Some((o, _)), Some((b, _))) = (loaded, &l.overlay, &l.base)
                && let Err(why) = load_pair(o, b)
            {
                // Neither: a module current only in the overlay is not in the base.
                not.push((o.clone(), why));
                loaded = Loaded::Neither;
            }
            if let (Loaded::Base, Some((b, _))) = (loaded, &l.base)
                && let Err(why) = load_library(b)
            {
                not.push((b.clone(), why));
                loaded = Loaded::Neither;
            }
            if !matches!(loaded, Loaded::Neither) {
                slean_base::natives::note_foreign_code();
            }
            l.loaded = Some(loaded);
            out.extend(l.files().into_iter().map(Ok));
            out.extend(
                not.into_iter()
                    .map(|(lib, why)| Err(format!("{}: not loaded: {why}", lib.display()))),
            );
        }
        // A log outside the program's output, to check that the library was used.
        if let Some(t) = slean_base::log("aot") {
            for r in &out {
                match r {
                    Ok(lib) => t.write(&format!("slean: loaded {}\n", lib.display())),
                    Err(e) => t.write(&format!("slean: {e}\n")),
                }
            }
        }
        out
    }
}

/// Loads (`dlopen`, globally) the ahead-of-time libraries whose manifests sit next to the Lean
/// library directories of `search_path`, when they are up to date and sealed under this user's
/// key (spec 003 FR14). Returns, per manifest found, the library loaded or why it was not.
pub fn load_libraries(search_path: &[PathBuf]) -> Vec<Result<PathBuf, String>> {
    let mut seen = crate::code::FxSet::default();
    let mut libs = crate::code::FxSet::default();
    let mut out = Vec::new();
    for dir in search_path {
        let Some(m) = manifest_for_lib_dir(dir) else {
            continue;
        };
        if !m.is_file() || !seen.insert(m.clone()) {
            continue;
        }
        let manifest = match Manifest::read(&m) {
            Ok(manifest) => manifest,
            Err(e) => {
                out.push(Err(e));
                continue;
            }
        };
        // Every package's manifest names the workspace's one library.
        if !libs.insert(manifest.lib.clone()) {
            continue;
        }
        out.push((|| {
            if let Some(why) = manifest.stale() {
                return Err(format!("{}: not loaded: {why}", manifest.lib.display()));
            }
            load_library(&manifest.lib)?;
            Ok(manifest.lib.clone())
        })());
    }
    out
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
                    (0..6).try_for_each(|_| super::link_shared_sealed(&[obj.clone()], &out, &key))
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

    /// spec 015 FR13: a Mach-O object's `.eh_frame` gives each FDE's function address as a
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

    /// spec 035 FR7: an object's exported definitions by their C names, from ELF and from Mach-O
    /// (whose symbols carry a leading underscore); hidden and undefined symbols are not listed.
    #[test]
    fn defined_symbols_are_c_names_in_elf_and_macho() {
        use cranelift_object::object::write::{Object, Symbol, SymbolSection};
        use cranelift_object::object::{
            Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind,
            SymbolScope,
        };
        let dir = std::env::temp_dir().join(format!("slean-ir-defsyms-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (format, arch) in [
            (BinaryFormat::Elf, Architecture::X86_64),
            (BinaryFormat::MachO, Architecture::Aarch64),
        ] {
            let mut o = Object::new(format, arch, Endianness::Little);
            let text = o.add_section(vec![], b"__text".to_vec(), SectionKind::Text);
            let off = o.append_section_data(text, &[0xc3; 16], 4);
            for (name, scope, defined) in [
                ("l_exported", SymbolScope::Dynamic, true),
                ("l_hidden", SymbolScope::Linkage, true),
                ("l_undefined", SymbolScope::Dynamic, false),
            ] {
                o.add_symbol(Symbol {
                    name: name.as_bytes().to_vec(),
                    value: if defined { off } else { 0 },
                    size: if defined { 4 } else { 0 },
                    kind: SymbolKind::Text,
                    scope,
                    weak: false,
                    section: if defined {
                        SymbolSection::Section(text)
                    } else {
                        SymbolSection::Undefined
                    },
                    flags: SymbolFlags::None,
                });
            }
            let path = dir.join(format!("{format:?}.o"));
            std::fs::write(&path, o.write().unwrap()).unwrap();
            assert_eq!(
                super::defined_symbols(&path).unwrap(),
                ["l_exported"],
                "{format:?}"
            );
        }
        let _ = std::fs::remove_dir_all(dir);
    }

    /// spec 015 FR8: an import is attributed to the first library directory it is under, with its
    /// path there, exactly as `Path::strip_prefix` says, whether bytes decide (paths spelled as
    /// their components) or components are compared (`.` components, doubled or trailing
    /// separators, the root).
    #[test]
    fn imports_are_attributed_to_their_library_directory() {
        use super::{DirKey, import_dir};
        use std::path::Path;
        let dir_lists: [&[&str]; 6] = [
            &["/w/a/.lake/build/lib/lean", "/w/pkg/.lake/build/lib/lean"],
            &["/w/pkg/.lake/build/lib/lean/", "/w/pkg/.lake/build/lib"],
            &["/w/pkg/.lake/build/lib", "/w/pkg/.lake/build/lib/lean"],
            &["/w/pkg/./lib/lean", "/w/pkg//lib/lean"],
            &["rel/lib/lean", "/"],
            &["/w/pkg/lib/lean"],
        ];
        let paths = [
            "/w/pkg/.lake/build/lib/lean/A/B.olean",
            "/w/pkg/.lake/build/lib/leanx/A.olean",
            "/w/a/.lake/build/lib/lean/A.olean",
            "/w/pkg//lib/lean/A.olean",
            "/w/pkg/./lib/lean/A.olean",
            "/w/pkg/lib/lean/A.olean",
            "/w/pkg/lib/../lib/lean/A.olean",
            "rel/lib/lean/A/B.olean",
            "/A/B.olean",
            "/w/pkg/lib/lean",
            "/toolchain/lib/lean/Init/Core.olean",
        ];
        for dirs in dir_lists {
            let keyed: Vec<(&Path, DirKey)> = dirs
                .iter()
                .map(|d| (Path::new(*d), DirKey::new(Path::new(*d))))
                .collect();
            for p in paths {
                let p = Path::new(p);
                let expected = dirs
                    .iter()
                    .enumerate()
                    .find_map(|(i, d)| p.strip_prefix(d).ok().map(|rel| (i, rel)));
                assert_eq!(
                    import_dir(p, &keyed, |(d, k)| (*d, k)),
                    expected,
                    "{} in {dirs:?}",
                    p.display()
                );
            }
        }
    }

    /// spec 015 FR8: the overlay and the base load as one. Each case: the modules' current
    /// hashes, and what loads. Before Dec 21 the libraries were checked apart: an overlay holding
    /// a module's previous version loaded for another module's sake (the 2nd and 4th cases), and
    /// one all current loaded the base it is linked against with an older module in it (the 3rd),
    /// so the code before the last edit ran.
    #[test]
    fn an_overlay_and_its_base_load_only_with_every_module_current() {
        let index = |lib: &str, members: &[(&str, &str)]| LibraryIndex {
            lib: PathBuf::from(lib),
            compiler: "k".into(),
            members: members
                .iter()
                .map(|(m, h)| (m.to_string(), h.to_string()))
                .collect(),
        };
        let base = index("base.so", &[("A", "a1"), ("B", "b1"), ("C", "c1")]);
        let overlay = index("overlay.so", &[("B", "b2"), ("C", "c2")]);
        let loads = |compiler: &str, now: &[(&str, &str)]| {
            let mut l = LazyLib {
                base: Some((base.lib.clone(), "k".into())),
                overlay: Some((overlay.lib.clone(), "k".into())),
                ..Default::default()
            };
            for (m, h) in now {
                if let Some(v) = versions(m, Some(h), Some(&base), Some(&overlay)) {
                    l.note(v);
                }
            }
            l.decide(compiler).0
        };
        let cases: &[(&[(&str, &str)], Loaded)] = &[
            // The overlay's modules as it holds them: the base's older versions are interposed on.
            (&[("A", "a1"), ("B", "b2"), ("C", "c2")], Loaded::Pair),
            // B edited since the overlay: its other module being current does not matter.
            (&[("A", "a1"), ("B", "b3"), ("C", "c2")], Loaded::Neither),
            // A, in the base alone, edited since: the overlay would load the base.
            (&[("A", "a2"), ("C", "c2")], Loaded::Neither),
            // B back to the base's version, the overlay's between them.
            (&[("B", "b1"), ("C", "c2")], Loaded::Neither),
            // Every module back to the base's: the base, without the overlay.
            (&[("A", "a1"), ("B", "b1"), ("C", "c1")], Loaded::Base),
            // No module of the overlay imported, and D in neither library.
            (&[("A", "a1"), ("D", "d1")], Loaded::Base),
        ];
        for (now, want) in cases {
            assert_eq!(loads("k", now), *want, "{now:?}");
            // Whatever order the modules are read in.
            let back: Vec<_> = now.iter().rev().copied().collect();
            assert_eq!(loads("k", &back), *want, "{back:?}");
        }
        assert_eq!(loads("other", cases[0].0), Loaded::Neither);
    }

    /// spec 015 FR8, spec 044 OQ1: a package's index may lack the overlay, or the base, and names
    /// the workspace's one library by the other.
    #[test]
    fn every_packages_index_names_the_one_library() {
        let id = |f: &str| Some((PathBuf::from(f), "k".to_string()));
        let mut libs = Vec::new();
        lazy_lib(&mut libs, id("base.so"), None);
        lazy_lib(&mut libs, id("base.so"), id("overlay.so"));
        let l = lazy_lib(&mut libs, None, id("overlay.so"));
        assert_eq!(
            (l.base.clone(), l.overlay.clone()),
            (id("base.so"), id("overlay.so"))
        );
        lazy_lib(&mut libs, id("other.so"), None);
        assert_eq!(libs.len(), 2);
    }
    use super::*;

    #[test]
    fn manifest_round_trip_and_staleness() {
        let dir = std::env::temp_dir().join(format!("slean-ir-manifest-{}", std::process::id()));
        let lib_dir = dir
            .join("pkg")
            .join(".lake")
            .join("build")
            .join("lib")
            .join("lean");
        std::fs::create_dir_all(lib_dir.join("A")).unwrap();
        let ir = lib_dir.join("A").join("B.ir");
        std::fs::write(&ir, b"ir").unwrap();
        std::fs::write(lib_dir.join("A").join("B.ir.hash"), "0123456789abcdef\n").unwrap();
        // A module without a `.hash` file is hashed by contents.
        let core = lib_dir.join("C.ir");
        std::fs::write(&core, b"core ir").unwrap();
        let lib = dir.join("lib.slean.so");
        std::fs::write(&lib, b"").unwrap();
        let m = Manifest {
            lib: lib.clone(),
            modules: vec![
                ("A.B".into(), ir.clone(), ir_hash(&ir).unwrap()),
                ("C".into(), core.clone(), ir_hash(&core).unwrap()),
            ],
        };
        assert_eq!(m.modules[0].2, "0123456789abcdef");
        let path = manifest_for_lib_dir(&lib_dir).unwrap();
        assert_eq!(
            path,
            dir.join("pkg")
                .join(".lake")
                .join("build")
                .join("slean")
                .join("manifest.toml")
        );
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        m.write(&path).unwrap();
        let r = Manifest::read(&path).unwrap();
        assert_eq!(r.lib, m.lib);
        assert_eq!(r.modules, m.modules);
        assert_eq!(r.stale(), None);
        std::fs::write(&core, b"changed").unwrap();
        assert!(r.stale().unwrap().contains("C changed"));
        std::fs::write(&core, b"core ir").unwrap();
        std::fs::write(lib_dir.join("A").join("B.ir.hash"), "fedcba9876543210").unwrap();
        assert!(r.stale().unwrap().contains("A.B changed"));
        std::fs::remove_file(&lib).unwrap();
        assert!(r.stale().unwrap().contains("missing"));
        // A stale library is reported, never loaded.
        let loaded = load_libraries(std::slice::from_ref(&lib_dir));
        assert_eq!(loaded.len(), 1);
        assert!(loaded[0].as_ref().unwrap_err().contains("not loaded"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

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

    /// The lazy path: a library is decided from the members actually imported.
    #[test]
    fn lazy_loading_decides_from_imports() {
        let dir = std::env::temp_dir().join(format!("slean-ir-lazy-{}", std::process::id()));
        let lib_dir = dir
            .join("pkg")
            .join(".lake")
            .join("build")
            .join("lib")
            .join("lean");
        let slean_dir = dir.join("pkg").join(".lake").join("build").join("slean");
        std::fs::create_dir_all(lib_dir.join("A")).unwrap();
        std::fs::create_dir_all(&slean_dir).unwrap();
        std::fs::write(slean_dir.join("manifest.toml"), "").unwrap();
        // Not a shared library, and not sealed.
        let lib = dir.join("libpkg.slean.so");
        std::fs::write(&lib, b"").unwrap();
        let library = |compiler: &str, hash: &str| {
            let index = LibraryIndex {
                lib: lib.clone(),
                compiler: compiler.to_string(),
                members: crate::code::FxMap::from_iter([("A.B".to_string(), hash.to_string())]),
            };
            let path = slean_dir.join(LIBRARY_FILE);
            index.write(&path).unwrap();
            assert_eq!(LibraryIndex::read(&path), Some(index));
        };
        std::fs::write(lib_dir.join("A").join("B.ir"), b"ir").unwrap();
        std::fs::write(lib_dir.join("A").join("B.ir.hash"), "0123456789abcdef").unwrap();
        let olean = lib_dir.join("A").join("B.olean");
        // (a value of the test's own: the process's is every test's)
        let lazy = || Lazy {
            dirs: vec![LazyDir::of(&lib_dir).unwrap()],
            ..Default::default()
        };
        let decide = |path: &Path| {
            let mut lazy = lazy();
            lazy.note(path, None, true);
            lazy.load()
        };
        // A current member: the library is loaded if its seal holds; this one has none, so it is
        // refused before any `dlopen` (spec 003 FR14), which shows it was attempted.
        library(&compiler_key(), "0123456789abcdef");
        let r = decide(&olean);
        assert_eq!(r.len(), 1);
        assert!(r[0].as_ref().unwrap_err().contains("not sealed"), "{r:?}");
        // A member that changed since: not loaded.
        library(&compiler_key(), "fedcba9876543210a");
        let r = decide(&olean);
        assert!(r[0].as_ref().unwrap_err().contains("A.B changed"), "{r:?}");
        // Another compiler built it: not loaded.
        library("another slean", "0123456789abcdef");
        let r = decide(&olean);
        assert!(
            r[0].as_ref().unwrap_err().contains("another slean"),
            "{r:?}"
        );
        // No member imported: nothing to decide.
        let r = decide(&lib_dir.join("A").join("Other.olean"));
        assert!(r.is_empty(), "{r:?}");
        // A member read from the pack its setup file names (`lake build`): nothing loads for it.
        let index = LibraryIndex {
            lib: lib.clone(),
            compiler: compiler_key(),
            members: [("A.B", "0123456789abcdef"), ("A.C", "older")]
                .into_iter()
                .map(|(m, h)| (m.to_string(), h.to_string()))
                .collect(),
        };
        index.write(&slean_dir.join(LIBRARY_FILE)).unwrap();
        let mut two = lazy();
        // (its file in Lake's artifact cache, as another build of it left it)
        let cached = dir.join("0011223344556677.olean");
        std::fs::write(cached.with_extension("ir.hash"), "newer").unwrap();
        two.note(&cached, Some("A.C"), false);
        assert!(two.load().is_empty());
        // Nor for another member, current: this one was edited since the library was built.
        two.note(&olean, None, true);
        let r = two.load();
        assert_eq!(r.len(), 1);
        assert!(r[0].as_ref().unwrap_err().contains("A.C changed"), "{r:?}");
        // A snapshot whose closures are all in the overlay names it alone: its base goes with it
        // (neither is sealed here, which is what refuses them).
        let over = dir.join("libpkg.overlay.slean.so");
        let overlay = LibraryIndex {
            lib: over.clone(),
            compiler: compiler_key(),
            members: Default::default(),
        };
        overlay.write(&slean_dir.join(OVERLAY_FILE)).unwrap();
        let mut snapshot = lazy();
        snapshot.note_libraries(&[&over]);
        let r = snapshot.load();
        assert_eq!(r.len(), 1);
        assert!(r[0].as_ref().unwrap_err().contains("not sealed"), "{r:?}");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
