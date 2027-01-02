//! Object code: a Lean module's IR becomes an object file of a program (`lean_exe`), of a shared
//! library with C code, or of a shim ([`super::shim`]), with the C symbols and module initialization
//! functions of Lean's C backend (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.36.0).
//!
//! Differences from the C backend, none visible to Lean code:
//! - Constants other than closed terms are computed at module initialization through a
//!   once-cell (`lean_obj_once_cold`, as the C backend computes closed terms): one used earlier
//!   (by an `[init]` function) is computed then.
//! - A constant made of literals is data ([`crate::ground`]) also where the C backend computes it: a small number by itself, say.

use crate::abi::Runtime::{self, *};
use crate::c_types::OfPackages;
use crate::code::FxMap;
use slean_base::name;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use cranelift_codegen::ir::{self, AbiParam, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use super::convention::{Convention, Target};
use super::escape::Promises;
use super::ir_dump;
use super::{
    Backend, Callee, Facts, Jit, JitEnv, NOTRAP, Translator, c_extern_entry, c_fn, cl_ty, inline,
    ops,
};
use crate::code::{Code, FnId, FxSet, intern};
use crate::conv::closure_spec::{self, CopyNames};
use crate::conv::of_others::{OfOthers, as_its_own, name_here};
use crate::conv::unmade;
use crate::fileenv::ModuleInfo;
use crate::ground::{self, Grounds};
use crate::init_order::{self, Init, Step};
use crate::name::{IrPhases, Name, module_init_fn_name};
use crate::native;
use crate::opt::judged::Judged;
use crate::opt::own::{self, Copied};
use crate::types::*;

/// The object file of one Lean module being compiled.
pub struct Unit {
    pub(super) module: ObjectModule,
    /// spec 017 DEC-10: an object that stands for a module's C file: a program's (`lean_exe`), whose
    /// module defining Lean's `main` also defines C's ([`main_fn`]), or a library's with C code. Any
    /// other is a shim's.
    executable: bool,
    /// spec 015 FR120: a module of Lean's library, as programs are linked with it and with slean's runtime.
    for_programs: bool,
    /// spec 003 FR26: the C functions of packages that it may call.
    of_packages: OfPackages,
    /// spec 046 FR7: the functions and constants of other modules that it may ask for by their symbols: those that the module's own code names, or its initializer runs, as its C does. `None`: any.
    asks_for: Option<FxSet<Name>>,
    /// Constants of this module that compiled code reads.
    consts: FxMap<FnId, LocalConst>,
    /// Data objects declared, by symbol.
    data: FxMap<String, DataId>,
    /// Read-only C strings (literals), by contents.
    cstrings: FxMap<String, DataId>,
    /// Unwind information of the functions defined.
    #[allow(dead_code)]
    pub(super) unwind: Vec<(FuncId, cranelift_codegen::isa::unwind::systemv::UnwindInfo)>,
    /// The same of an object for Windows, as it's in the object: of each function, how long it is, and its frame ([`frame_of`], [`NO_FRAME`]).
    pub(super) win_unwind: Vec<(FuncId, usize, Vec<u8>)>,
    /// spec 015 FR113: where each function defined begins.
    pub(super) begins: Vec<(FuncId, super::Begins)>,
    /// What the code of the functions defined takes the address of ([`by_address`]).
    pub(super) by_address: FxSet<ir::UserExternalName>,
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

/// spec 015 FR56: the value of a constant that's made of literals ([`crate::ground`]): `lean_box` of a number, or an object among the
/// unit's data, which is read by its address.
#[derive(Clone, Copy)]
enum Ground {
    Scalar(u64),
    Object(DataId),
}

/// The constants of a unit that are made of literals, and where their objects lie among the unit's data.
#[derive(Default)]
struct Laid {
    grounds: Grounds,
    /// Of the first of [`Grounds::objects`]: those that a constant asked for needed.
    ids: Vec<DataId>,
}

impl Laid {
    /// What the unit's constant `c` is, if it's made of literals, and of those constants that `with` says.
    fn of(
        &mut self,
        jit: &mut Jit,
        c: &Name,
        with: &dyn Fn(&Name) -> bool,
    ) -> Result<Option<Ground>, String> {
        /// What the unit's code is.
        struct Code<'a>(&'a mut Jit, &'a dyn Fn(&Name) -> bool);
        impl ground::Code for Code<'_> {
            fn constant(&mut self, c: &Name) -> Option<Arc<Decl>> {
                (self.1)(c).then(|| self.0.env.constant(c))?
            }
            fn closes(&mut self, f: &Name) -> bool {
                matches!(self.0.closed_over(f), Ok(Some(_)))
            }
            fn is_leans(&mut self, f: &Name) -> bool {
                self.0.env.stock_links(f)
            }
        }
        let value = self.grounds.of(c, &mut Code(jit, with));
        for k in self.ids.len()..self.grounds.objects.len() {
            let id = self.object(jit, k)?;
            self.ids.push(id);
        }
        Ok(value.map(|g| self.ground(g.value)))
    }

    /// `v`, whose object is laid out.
    fn ground(&self, v: ground::Value) -> Ground {
        match v {
            ground::Value::Tagged(n) => Ground::Scalar((n << 1) | 1),
            ground::Value::Object(o) => Ground::Object(self.ids[o]),
        }
    }

    /// Lays out the object at the place `k`: with the header that Lean's C gives such a one, whose count is 0, so that nothing counts or
    /// frees it, and with the addresses of those that it refers to.
    fn object(&self, jit: &mut Jit, k: usize) -> Result<DataId, String> {
        let (of, object) = &self.grounds.objects[k];
        let mut words;
        let (size, other, tag) = match object {
            ground::Object::Ctor {
                tag,
                fields,
                scalars,
            } => {
                words = Words::new(8 + 8 * fields.len() + scalars.len());
                for (i, f) in fields.iter().enumerate() {
                    words.value(8 + 8 * i, self.ground(*f));
                }
                words.bytes(8 + 8 * fields.len(), scalars);
                (words.bytes.len(), fields.len(), *tag)
            }
            ground::Object::Str(s) => {
                // (its size and its room, with the 0 at its end; Lean's C leaves the header's size 0)
                words = Words::new(32 + s.len() + 1);
                words.word(8, s.len() + 1);
                words.word(16, s.len() + 1);
                words.word(24, s.chars().count());
                words.bytes(32, s.as_bytes());
                (0, 0, crate::abi::LeanString)
            }
            ground::Object::Closure { of, fixed } => {
                let (func, arity) = jit
                    .closed_over(of)?
                    .ok_or_else(|| format!("{of}: no function to close over"))?;
                if fixed.is_empty() {
                    return jit.static_closure(func, arity);
                }
                words = Words::closure(func, arity, fixed.len());
                for (i, x) in fixed.iter().enumerate() {
                    words.value(24 + 8 * i, self.ground(*x));
                }
                (words.bytes.len(), 0, crate::abi::LeanClosure)
            }
            ground::Object::Array(all) => {
                words = Words::new(24 + 8 * all.len());
                words.word(8, all.len());
                words.word(16, all.len());
                for (i, x) in all.iter().enumerate() {
                    words.value(24 + 8 * i, self.ground(*x));
                }
                (words.bytes.len(), 0, crate::abi::LeanArray)
            }
            ground::Object::Bytes(all) => {
                words = Words::new(24 + all.len());
                words.word(8, all.len());
                words.word(16, all.len());
                words.bytes(24, all);
                (words.bytes.len(), 1, crate::abi::LeanScalarArray)
            }
        };
        words.header(size, other, tag);
        let of = jit
            .env
            .signature(of)
            .map_or(String::new(), |d| jit.c_name(&d));
        let sym = format!("_slean_ground_{of}_{k}");
        let id = jit.m().declare_data(&sym, Linkage::Local, true, false);
        let id = id.map_err(|e| format!("{sym}: {e}"))?;
        words.define(jit, id, &sym)?;
        Ok(id)
    }
}

/// The bytes of a data object, and the addresses in them.
pub(super) struct Words {
    bytes: Vec<u8>,
    objects: Vec<(usize, DataId)>,
    function: Option<(usize, FuncId)>,
}

impl Words {
    fn new(size: usize) -> Words {
        Words {
            bytes: vec![0; size],
            objects: Vec::new(),
            function: None,
        }
    }

    /// A closure of the function `func` of `arity` arguments, of which it has `fixed`: all but those.
    pub(super) fn closure(func: FuncId, arity: usize, fixed: usize) -> Words {
        let mut words = Words::new(24 + 8 * fixed);
        words.header(24 + 8 * fixed, 0, crate::abi::LeanClosure);
        words.function = Some((8, func));
        words.bytes(16, &(arity as u16).to_le_bytes());
        words.bytes(18, &(fixed as u16).to_le_bytes());
        words
    }

    fn bytes(&mut self, at: usize, bytes: &[u8]) {
        self.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    }

    fn word(&mut self, at: usize, word: usize) {
        self.bytes(at, &(word as u64).to_le_bytes());
    }

    fn value(&mut self, at: usize, value: Ground) {
        match value {
            Ground::Scalar(bits) => self.bytes(at, &bits.to_le_bytes()),
            Ground::Object(o) => self.objects.push((at, o)),
        }
    }

    /// `m_cs_sz`, `m_other` and `m_tag`; `m_rc` is 0.
    fn header(&mut self, size: usize, other: usize, tag: u8) {
        self.bytes(4, &(size as u16).to_le_bytes());
        self.bytes(6, &[other as u8, tag]);
    }

    /// Makes this the contents of `id`, whose symbol is `sym`.
    pub(super) fn define(self, jit: &mut Jit, id: DataId, sym: &str) -> Result<(), String> {
        let mut d = DataDescription::new();
        // (never zeros alone by `define_zeroinit`: those are in `.bss`, where an address among them is lost)
        d.define(self.bytes.into_boxed_slice());
        d.set_align(8);
        for (at, object) in self.objects {
            let object = jit.m().declare_data_in_data(object, &mut d);
            d.write_data_addr(at as u32, object, 0);
        }
        if let Some((at, func)) = self.function {
            let func = jit.m().declare_func_in_data(func, &mut d);
            d.write_function_addr(at as u32, func);
        }
        let done = jit.m().define_data(id, &d);
        done.map_err(|e| format!("{sym}: {e}"))
    }
}

/// Whether `f` has the name of a closed term (`_closed_<n>`, see `Lean.Compiler.ClosedTermCache`), as Lean's compiler
/// names what it takes out of a function; [`JitEnv::is_closed_term`] says whether it is one. That of a name with macro
/// scopes, an `initialize`'s, has them after it (`initFn._closed_0._@.M.1._hygCtx._hyg.2`); that of a function made for
/// one has them before (`each._at_.initFn._@.M.1._hygCtx._hyg.2._spec_1._closed_0`).
pub fn named_as_closed_term(f: &Name) -> bool {
    use slean_base::names::Part;
    let closed = |part| matches!(part, Some(Part::Str(s)) if s.starts_with("_closed"));
    let mut before_scopes = f.parts();
    let scoped = before_scopes.rfind(|part| *part == Part::Str("_@"));
    closed(f.last()) || scoped.is_some() && closed(before_scopes.next_back())
}

/// The bytes of a value of type `t` in a variable.
pub(super) fn size_of(t: &IrType) -> usize {
    match cl_ty(t) {
        types::I8 => 1,
        types::I16 => 2,
        types::I32 | types::F32 => 4,
        _ => 8,
    }
}

/// The runtime's once function for values of type `t` (`lean_obj_once_cold`, ...).
fn once_fn(t: &IrType) -> Runtime {
    match t {
        IrType::UInt8 => lean_uint8_once_cold,
        IrType::UInt16 => lean_uint16_once_cold,
        IrType::UInt32 => lean_uint32_once_cold,
        IrType::UInt64 => lean_uint64_once_cold,
        IrType::USize => lean_usize_once_cold,
        IrType::Float => lean_float_once_cold,
        IrType::Float32 => lean_float32_once_cold,
        _ => lean_obj_once_cold,
    }
}

impl Jit {
    fn unit(&mut self) -> &mut Unit {
        match &mut self.backend {
            Backend::Aot(u) => u,
            Backend::Jit { .. } => unreachable!("not compiling an object file"),
        }
    }

    /// spec 015 FR120: whether the code of a function may ask the runtime's for its answer ([`Unit::for_programs`]).
    pub(super) fn asks_the_runtime(&self) -> bool {
        matches!(&self.backend, Backend::Aot(u) if u.for_programs)
    }

    /// Whether this compiles an executable's object (spec 017 DEC-10, [`Unit::executable`]).
    pub(super) fn executable(&self) -> bool {
        matches!(&self.backend, Backend::Aot(u) if u.executable)
    }

    /// spec 046 FR7: an error where the module's C doesn't ask for `f`, another module's: what the linker finds here by that name can be C code of a user's, which nobody calls.
    fn may_ask_for(&mut self, f: &Name) -> Result<(), String> {
        let asks_for = self.unit().asks_for.as_ref();
        match asks_for.is_none_or(|named| named.contains(f)) {
            true => Ok(()),
            false => Err(format!(
                "the object would ask for {f}, which the module's C doesn't"
            )),
        }
    }

    /// How object code calls `f`, which this module does not define: by its C symbol, which
    /// the module defining it, the runtime or Lean's libraries provide when the code is loaded.
    pub(super) fn aot_callee(&mut self, f: &Name, decl: Signature) -> Result<Callee, String> {
        if let Some(ext) = decl.ext() {
            match c_extern_entry(ext) {
                Some(ExternEntry::Standard(_, sym)) => {
                    let executable = self.unit().executable;
                    let stem = self.env.symbol_stem(f);
                    let bsym = slean_base::symbol::boxed(&stem);
                    // As the interpreter's error when it is called (`call` in ir_interpreter.cpp).
                    let missing = format!(
                        "Could not find native implementation of external declaration '{f}' (symbols '{bsym}' or '{stem}').\nFor declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`."
                    );
                    // spec 003 FR26: a user's extern is C code, called with the types that it's declared with where
                    // its name means nothing else to the module's C.
                    if decl.is_a_packages_c() {
                        if !executable {
                            return Ok(Callee::Missing(missing));
                        }
                        if !self.unit().of_packages.has(sym) {
                            return Err(format!("the extern {f} is C code"));
                        }
                        let how = self.convention(&decl, true).jumped_to();
                        self.means(sym, true);
                        let func = self.declare_import(sym, how.sig())?;
                        return Ok(Callee::Direct { func, decl, how });
                    }
                    match native::c_function(&decl, None) {
                        Some((_, native::At::Inline(f))) => {
                            return Ok(Callee::Inline { f, decl });
                        }
                        // The runtime's, or one that Lean's library exports: no more than the module's C asks for that.
                        Some((_, native::At::Here(_))) => {
                            if !crate::abi::is_asked_for_apart(sym) {
                                self.may_ask_for(f)?;
                            }
                        }
                        // A static-inline function of `lean.h` without an inline lowering in `ops`: the boxed wrapper
                        // Lean's libraries compiled for the extern, else (Lake's own) the linker's to bind.
                        None => {
                            let wrapper =
                                |code: Arc<Code>| native::of(&*self.env, &code, None, "aot").boxed;
                            if self
                                .env
                                .given(f)
                                .is_some_and(|code| !wrapper(code).is_null())
                            {
                                self.may_ask_for(f)?;
                                let how = self.boxed_convention(decl.params().len());
                                self.means(&bsym, false);
                                let func = self.declare_import(&bsym, how.sig())?;
                                return Ok(Callee::Boxed { func, decl, how });
                            }
                            if !executable || sym.starts_with("lean_") {
                                return Ok(Callee::Missing(missing));
                            }
                        }
                    }
                    let how = self.convention(&decl, true);
                    self.means(sym, false);
                    let sym = self.asked_for(sym);
                    let func = self.declare_import(&sym, how.sig())?;
                    return Ok(Callee::Direct { func, decl, how });
                }
                _ => {
                    return Err(format!(
                        "extern {f}: no C implementation this compiler emits"
                    ));
                }
            }
        }
        self.may_ask_for(f)?;
        let sym = self.c_name(&decl);
        self.means_exported(f, &sym);
        let how = self.convention(&decl, false);
        let func = self.declare_import(&sym, how.sig())?;
        Ok(Callee::Direct { func, decl, how })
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
        if self.jit.env.is_closed_term(f) {
            return Err(format!("closed term {f} of another module"));
        }
        self.jit.may_ask_for(f)?;
        let sym = self.jit.c_name(&decl);
        let data = self.jit.declare_data(&sym, Linkage::Import, 8, false)?;
        let addr = self.data_addr(data);
        Ok(self.b.ins().load(ty, NOTRAP, addr, 0))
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
/// does (`emitMainFn`). It calls the C functions `of_packages` by their symbols, and no other C code of a package's (spec 003 FR26).
pub fn compile_executable_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
    order: Order<'_>,
    of_packages: OfPackages,
) -> Result<Stats, String> {
    compile_module(env, info, order, out, For::Itself(of_packages))
}

/// spec 035 FR50: compiles what slean's `libleanshared` lacks of the module `info`, one of Lean's own library's, to an object file at `out`,
/// which is linked into it: what has none of the symbols `there`, which are Rust's. Where Rust initializes the module, this object has
/// nothing to initialize.
pub fn compile_rest_of_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    out: &Path,
    there: &FxSet<String>,
) -> Result<Stats, String> {
    compile_module(env, info, Order::Files, out, For::OurLibrary(there))
}

/// What the object file of a module is for.
enum For<'a> {
    /// It stands for the module's C file, and calls no other C functions of packages than these.
    Itself(OfPackages),
    /// spec 035 FR50: slean's own library, where Rust has these symbols.
    OurLibrary(&'a FxSet<String>),
    /// It's one of a shim's: what the functions promise that are compiled together (spec 015 FR24), and whether it has what
    /// a program lacks of Lean's own library, whose constants nobody would compute (spec 035 FR10).
    AShim(Arc<Promises>, bool),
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
            !env.is_closed_term(d)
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
            let by = |d: &Name| {
                let of = info
                    .inits
                    .iter()
                    .find(|(of, by, _)| of == d && !by.is_anonymous());
                of.map(|(_, by, _)| by.clone())
            };
            let steps = init_order::named(&steps, &|s| decls.get(s).copied().cloned(), &by)?;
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

/// What the passes over an executable's closures ask for of other modules' code (spec 046 FR7, FR18). `own`: what the module declares; `others`: how another module's functions are in this object, without it as their
/// module has them.
struct CodeOf<'a> {
    env: &'a dyn JitEnv,
    own: &'a FxSet<Name>,
    others: Option<&'a OfOthers<'a>>,
}

impl CodeOf<'_> {
    /// (Which function a package's C name is to another module's code, that module's C says, by an option of its library's too; and it may be in no
    /// library that this object is linked with. So nothing that calls C is taken from another module: no function, no wrapper, no constant.)
    fn is_c(&self, f: &Name) -> bool {
        self.env.signature(f).is_some_and(|d| d.is_a_packages_c())
    }

    fn taken(&self, f: &Name, d: Arc<Decl>) -> Option<Arc<Decl>> {
        let calls_c = || match &*d {
            Decl::Fdecl { body, .. } => !body.all_callees(&|g, _| !self.is_c(g)),
            Decl::Extern { .. } => false,
        };
        (self.own.contains(f) || !self.is_c(f) && !calls_c()).then_some(d)
    }

    /// The function `f`, which this unit doesn't have so far.
    fn function(&self, f: &Name) -> Option<Arc<Decl>> {
        let of_others = |others: &OfOthers<'_>| Some(others.function(f)?.decl().clone());
        let Some(d) = self.env.body(f) else {
            return self.others.and_then(of_others);
        };
        let d = self.taken(f, d)?;
        match self.others.filter(|_| !self.own.contains(f)) {
            None => as_its_own(self.env, f).map_or(Some(d), |d| Some(d.decl().clone())),
            // (one that can't be here stays a call: how it's called is all that's known of it)
            Some(others) => of_others(others).or_else(|| Some(Arc::new(d.as_called()))),
        }
    }

    /// The function `f` of another module's, if it can be here.
    fn judged(&self, f: &Name) -> Option<Judged> {
        match self.others {
            Some(others) => others.function(f),
            None => as_its_own(self.env, f),
        }
    }

    /// What the function `f` of this object is called in its own module.
    fn of(&self, f: &Name) -> Name {
        self.others.map_or_else(|| f.clone(), |others| others.of(f))
    }

    fn constant(&self, c: &Name) -> Option<Arc<Decl>> {
        let d = self.taken(c, self.env.constant(c)?)?;
        match self.others.filter(|_| !self.own.contains(c)) {
            None => Some(d),
            Some(others) => others.constant(&d),
        }
    }
}

/// spec 046 FR18: `funcs` without the closures that needn't be made ([`unmade`]), where the check accepts that (spec 048 FR25), and behind them the copies that they call then, with what
/// else of other modules' these call.
fn closures_unmade(
    jit: &mut Jit,
    code: &CodeOf<'_>,
    funcs: &mut Vec<Judged>,
    names: &mut CopyNames,
) {
    let was = by_name(funcs);
    let decls: Vec<Arc<Decl>> = funcs.iter().map(|d| d.decl().clone()).collect();
    let asked = unmade::Asked {
        decl: &|f| {
            let here = was.get(f).map(|d| d.decl().clone());
            here.or_else(|| code.function(f))
        },
        is_local: &|f| was.contains_key(f),
        on_the_stack: &|ps| jit.on_the_stack(ps),
    };
    let plan = unmade::plan(&decls, &asked, names);
    if plan.changed.is_empty() {
        return;
    }
    let all: Vec<Copied> = plan.copies.iter().map(|(c, _)| c.clone()).collect();
    let mut made: Vec<Arc<Decl>> = (plan.copies.iter()).map(|(_, d)| d.new.clone()).collect();
    let used = (code.others).map_or(Vec::new(), |others| others.used_by(made.iter()));
    let used: FxMap<Name, Judged> = (used.into_iter())
        .map(|d| (d.decl().name().clone(), d))
        .filter(|(f, _)| !was.contains_key(f))
        .collect();
    made.extend(used.values().map(|d| d.decl().clone()));
    made.sort_by_cached_key(|d| d.name().to_string());
    let changes = (plan.copies.iter().map(|(c, d)| (Some(c), d)))
        .chain(plan.changed.iter().map(|d| (None, d)));
    // (each with the function that it was, calling others by the names that they have here)
    let before = |f: &Name, d: &unmade::Changed| {
        let old = was.get(f).cloned().or_else(|| code.judged(f))?;
        let before = Arc::new(d.before(old.decl()));
        match before == *old.decl() {
            true => Some(old),
            false => old.copied(before, &|f| code.of(f)).ok(),
        }
    };
    let changes: FxMap<Name, _> = changes
        .filter_map(|(copy, d)| {
            let f = d.new.name();
            let old = before(copy.map_or(f, |c| &c.of), d)?;
            Some((f.clone(), (copy, old, d.new.clone())))
        })
        .collect();
    let rewritten: FxMap<Name, Arc<Decl>> = (made.iter().cloned())
        .chain(plan.changed.iter().map(|d| d.new.clone()))
        .map(|d| (d.name().clone(), d))
        .collect();
    let env = jit.env.clone();
    let sigs = |f: &Name| {
        let made = || Some(Signature::new(rewritten.get(f)?.clone(), |_| false));
        Some(Rc::new(own::sig(&env.signature(f).or_else(made)?)))
    };
    // (what's accepted calls copies that are left, and would be accepted with these alone in `all`)
    let judge = |f: &Name, _: &Arc<Decl>| match (changes.get(f), used.get(f)) {
        (Some((copy, old, new)), _) => old.unmade(new.clone(), *copy, &all, &sigs),
        (None, Some(as_it_is)) => Ok(as_it_is.clone()),
        (None, None) => Err("no code".into()),
    };
    let kept = keep_judged(funcs, &rewritten, &made, &judge);
    jit.env = Arc::new(crate::opt::OverlayEnv::new(jit.env.clone(), kept));
    if let Some(log) = slean_base::log("ir-unmade") {
        let mut changes: Vec<_> = changes.into_iter().collect();
        changes.sort_by_cached_key(|(f, _)| f.to_string());
        for (_, (copy, old, new)) in changes {
            let codes = (&**old.decl(), &*new);
            let (path, env) = (jit.path(), &*jit.env);
            log.write(&ir_dump::damaged_unmade(
                codes, copy, &all, path, env, &sigs,
            ));
        }
    }
}

/// spec 046 FR7: the unit's calls passing a closure capturing nothing call copies of their
/// callees specialized on it ([`crate::conv::closure_spec`]), and the copies' own calls in turn (a
/// copy may close over another copy, capturing nothing now), a few rounds; `funcs` and `overlay`
/// take the rewritten functions and the copies, `copies` the copies.
fn closure_specialize(
    code: &CodeOf<'_>,
    funcs: &mut Vec<Arc<Decl>>,
    overlay: &mut FxMap<Name, Arc<Decl>>,
    copies: &mut Vec<Arc<Decl>>,
    names: &mut CopyNames,
) {
    let mut round: Vec<Arc<Decl>> = funcs.clone();
    // (a copy is made of what this object has of the module's own function, as [`as_its_own`] says of another one's)
    let now = funcs.iter().map(|d| (d.name().clone(), d.clone()));
    let now: FxMap<Name, Arc<Decl>> = now.collect();
    for _ in 0..3 {
        let here = |f: &Name| overlay.get(f).or_else(|| now.get(f)).cloned();
        let decl = |f: &Name| here(f).or_else(|| code.function(f));
        let spec = closure_spec::plan(&round, &decl, &|c| code.constant(c), names);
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
        let used = code.others.map(|others| others.used_by(funcs.iter()));
        for d in used.into_iter().flatten().map(|d| d.decl().clone()) {
            if !funcs.iter().any(|f| f.name() == d.name()) {
                overlay.insert(d.name().clone(), d.clone());
                funcs.push(d.clone());
                copies.push(d.clone());
                round.push(d);
            }
        }
    }
}

/// spec 015 FR23: the functions of imports whose code is to take the place of calls in `funcs`, with what these need, by the names that they have in this object ([`OfOthers::with_needed`]). These calls go to them
/// from here on. A function that is `meta` code gets none.
fn brought(
    env: &dyn JitEnv,
    of_others: &OfOthers<'_>,
    funcs: &mut [Judged],
    is_meta: &dyn Fn(&Name) -> bool,
) -> Result<Vec<Judged>, String> {
    let own: FxSet<&Name> = funcs.iter().map(|f| f.decl().name()).collect();
    let small = |f: &Name, most: usize| {
        env.body(f)
            .is_some_and(|d| inline::is_put_in_place(&d, most))
    };
    let wanted = |by: &Judged| {
        let mut calls = inline::calls_of(by.decl());
        let most = inline::largest(by.decl());
        calls.retain(|f| !own.contains(f) && !of_others.calls_no_symbol(f) && small(f, most));
        calls
    };
    let run: Vec<bool> = funcs.iter().map(|f| !is_meta(f.decl().name())).collect();
    let wanted: Vec<Vec<Name>> = (funcs.iter().zip(run))
        .map(|(f, is_run)| is_run.then(|| wanted(f)).unwrap_or_default())
        .collect();
    let mut seen: FxSet<&Name> = FxSet::default();
    let all = wanted.iter().flatten().filter(|f| seen.insert(f));
    let (here, n) = of_others.with_needed(all.cloned());
    let come: FxSet<&Name> = here[..n].iter().map(|d| d.decl().name()).collect();
    for (f, wanted) in funcs.iter_mut().zip(wanted) {
        let to =
            |g: &Name| Some(name_here(g)).filter(|here| wanted.contains(g) && come.contains(here));
        if wanted.iter().any(|g| to(g).is_some()) {
            let mut new = (**f.decl()).clone();
            new.map_callees(&|g, is_closure| {
                let to = (!is_closure).then(|| to(g)).flatten();
                to.unwrap_or_else(|| g.clone())
            });
            let wrong = |why| format!("{}: {why}", f.decl().name());
            *f = (f.copied(Arc::new(new), &|f| of_others.of(f))).map_err(wrong)?;
        }
    }
    Ok(here)
}

/// Of `all`, functions compiled together, those that the first `own` come to by their calls; these are among them.
fn called_by(own: usize, all: &[Judged]) -> Vec<bool> {
    let at = all.iter().enumerate().skip(own);
    let at: FxMap<&Name, usize> = at.map(|(i, d)| (d.decl().name(), i)).collect();
    let mut is_called: Vec<bool> = (0..all.len()).map(|i| i < own).collect();
    let mut todo: Vec<usize> = (0..own).collect();
    while let Some(i) = todo.pop() {
        for f in inline::calls_of(all[i].decl()) {
            if let Some(&k) = at.get(&f)
                && !std::mem::replace(&mut is_called[k], true)
            {
                todo.push(k);
            }
        }
    }
    is_called
}

/// Whether a package declares `d`, not Lean: the package of the module that declares it, as the
/// symbol of its name says (`mkPackageSymbolPrefix`: `lp_<pkg>_`), not the symbol `@[export]` gives it.
fn of_package(env: &dyn JitEnv, d: &impl Callable) -> bool {
    env.symbol_stem(d.name())
        .starts_with(slean_base::symbol::OF_A_PACKAGE)
}

/// These functions by their names.
fn by_name(funcs: &[Judged]) -> FxMap<Name, Judged> {
    let named = funcs.iter().map(|d| (d.decl().name().clone(), d.clone()));
    named.collect()
}

/// `new` in the place of the function `was`, or one that's made; where the first check says yes to it.
fn changed_or_made(
    was: Option<&Judged>,
    new: &Arc<Decl>,
    sigs: &own::Sigs,
) -> Result<Judged, String> {
    match was {
        Some(was) => was.changed(new.clone(), Default::default(), sigs),
        None => Judged::made(new.clone(), sigs),
    }
}

/// What the checks proved in Lean leave of `rewritten`, the functions that passes changed, and of the `copies` they
/// made, which are among them (spec 048 FR9): `funcs`, the module's functions as they were, get
/// the first in their place and the second behind them. A function that `judge` refuses stays as it was. A copy it
/// refuses is left out, and with it everything that calls it.
fn keep_judged(
    funcs: &mut Vec<Judged>,
    rewritten: &FxMap<Name, Arc<Decl>>,
    copies: &[Arc<Decl>],
    judge: &dyn Fn(&Name, &Arc<Decl>) -> Result<Judged, String>,
) -> FxMap<Name, Judged> {
    let mut kept: FxMap<Name, Judged> = FxMap::default();
    let refused = |f: &Name, why: &str| slean_base::logln!("jit", "as it was: {f}: {why}");
    for (f, d) in rewritten {
        match judge(f, d) {
            Ok(new) => drop(kept.insert(f.clone(), new)),
            Err(why) => refused(f, &why),
        }
    }
    let copied: FxSet<&Name> = copies.iter().map(|d| d.name()).collect();
    loop {
        let calls_none = |d: &Judged| {
            let mut called = Vec::new();
            if let Decl::Fdecl { body, .. } = &**d.decl() {
                body.callees(&mut called);
            }
            (called.iter()).any(|f| copied.contains(f) && !kept.contains_key(f))
        };
        let gone = kept.iter().filter(|(_, d)| calls_none(d));
        let gone: Vec<Name> = gone.map(|(f, _)| f.clone()).collect();
        if gone.is_empty() {
            break;
        }
        for f in &gone {
            refused(f, "it calls a copy that was refused");
            kept.remove(f);
        }
    }
    for f in funcs.iter_mut() {
        if let Some(new) = kept.get(f.decl().name()) {
            *f = new.clone();
        }
    }
    funcs.extend(copies.iter().filter_map(|d| kept.get(d.name()).cloned()));
    kept
}

/// The object of module `info` at `out`.
fn compile_module(
    env: Arc<dyn JitEnv>,
    info: Arc<ModuleInfo>,
    order: Order<'_>,
    out: &Path,
    what_for: For<'_>,
) -> Result<Stats, String> {
    let executable = !matches!(what_for, For::AShim(..));
    let stands_for_its_c = matches!(what_for, For::Itself(_));
    let there = match what_for {
        For::OurLibrary(there) => Some(there),
        For::Itself(_) | For::AShim(..) => None,
    };
    let lacks = |symbol: &str| there.is_none_or(|there| !there.contains(symbol));
    let (of_packages, batch, only_data) = match what_for {
        For::Itself(of_packages) => (of_packages, None, false),
        For::OurLibrary(_) => (OfPackages::default(), None, false),
        For::AShim(batch, only_data) => (OfPackages::default(), Some(batch), only_data),
    };
    // (whoever has one of a module's initializers has them all; and a shim's own module isn't one that anything imports)
    let phase = match info.is_module {
        true => IrPhases::Runtime,
        false => IrPhases::All,
    };
    let init = module_init_fn_name(&info.name, info.package.as_deref(), phase);
    let initializes = !only_data && lacks(&init);
    let plan = match initializes {
        true => order.plan(&*env, &info)?,
        false => Vec::new(),
    };
    let isa = super::host_isa(true)?;
    // spec 015 FR103 (a shim gives every function to whoever asks; a Mac's linker goes by symbols, and its objects stay as they are)
    let apart = executable && !is_for_windows(&*isa);
    let mut builder = ObjectBuilder::new(isa, info.name.to_string(), default_libcall_names())
        .map_err(|e| e.to_string())?;
    // The `.eh_frame` is written by `write_eh_frame`, with PC-relative function addresses.
    builder.unwind_info(false);
    builder.per_function_section(apart);
    builder.per_data_object_section(apart);
    let module = ObjectModule::new(builder);
    // (slean's own library is linked with no C code of a user's, and a shim asks for what the library has)
    let asks_for = stands_for_its_c.then(|| {
        let mut named: Vec<Name> = Vec::new();
        named.extend(info.inits.iter().map(init_order::action).cloned());
        for f in &info.decls {
            if let Some(Decl::Fdecl { body, .. }) = env.body(f).as_deref() {
                body.callees(&mut named);
            }
        }
        named.into_iter().collect()
    });
    let by_borrow = super::chooses_by_borrow(module.isa());
    let short_apart = super::divides_short_apart(module.isa());
    let mut jit = Jit {
        ctx: module.make_context(),
        backend: Backend::Aot(Box::new(Unit {
            module,
            executable,
            // (`Init` and `Std` have no module that isn't Lean's own)
            for_programs: executable
                && slean_base::env::SLEAN_INTERNAL_LIBRARY_FOR_PROGRAMS.is_set(),
            of_packages,
            asks_for,
            consts: FxMap::default(),
            data: FxMap::default(),
            cstrings: FxMap::default(),
            lits: FxMap::default(),
            lit_values: Vec::new(),
            lits_once: None,
            unwind: Vec::new(),
            win_unwind: Vec::new(),
            begins: Vec::new(),
            by_address: Default::default(),
        })),
        fctx: FunctionBuilderContext::new(),
        env: env.clone(),
        funcs: FxMap::default(),
        rt: FxMap::default(),
        defined: FxMap::default(),
        named: FxMap::default(),
        caller: None,
        inline_rc: true,
        by_borrow,
        short_apart,
        counts_runs: false,
        counter: None,
        hb_helper: None,
        throw_helper: None,
        static_closures: FxMap::default(),
        tells: Default::default(),
        mv: FxMap::default(),
        mv_returns: None,
        inner: FxMap::default(),
        stack_ctors: Default::default(),
        now: None,
        promises: Default::default(),
        alloc_charges: Default::default(),
        meant: Default::default(),
        two_meanings: None,
        agreed: Default::default(),
    };
    let mut stats = Stats::default();
    // The declarations the module's initializers always set ([`init_fn`]).
    let set: FxSet<&Name> = (info.inits.iter())
        .filter_map(|(decl, by, _)| (!by.is_anonymous()).then_some(decl))
        .collect();
    // Declarations first, so that bodies can refer to any of them.
    let mut funcs = Vec::new();
    let mut consts = Vec::new();
    // spec 015 FR57: the cold functions of the constants computed once, defined with their
    // initializers.
    let mut colds: Vec<(Name, DataId, Once, IrType, ir::Signature)> = Vec::new();
    let mut nullary = Vec::new();
    for n in &info.decls {
        let given =
            Judged::given(&*env, n).ok_or_else(|| format!("{}: no IR for {n}", info.name))?;
        let d = given.decl();
        if !matches!(&**d, Decl::Fdecl { .. }) {
            continue;
        }
        // spec 015 FR97 (the module is compiled from its C then)
        d.binds_once().map_err(|e| format!("{n}: {e}"))?;
        if d.params().is_empty() {
            nullary.push(given);
        } else if lacks(&jit.c_name(&**d)) {
            jit.declare_defined(d, Linkage::Export)?;
            funcs.push(given);
        }
    }
    let mut grounds = Laid::default();
    let own: FxSet<&Name> = nullary.iter().map(|d| d.decl().name()).collect();
    // (the modules of slean's own library are one build: another one's constant is what its module says)
    let with = |c: &Name| match there.is_some() || only_data {
        false => own.contains(c) && !set.contains(c),
        true => env.stock_links(c),
    };
    for given in &nullary {
        let d = given.decl();
        let n = d.name();
        let ty = d.result_type().clone();
        let sym = jit.c_name(&**d);
        let linkage = match env.is_closed_term(n) {
            true => Linkage::Local,
            false if !lacks(&sym) => continue,
            false => Linkage::Export,
        };
        if let Some(g) = grounds.of(&mut jit, n, &with)? {
            // Its variable, which other modules read, holds the value from the start.
            let value = jit.declare_data(&sym, linkage, size_of(&ty), false)?;
            let mut words = Words::new(8);
            words.value(0, g);
            words.define(&mut jit, value, &sym)?;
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
        if !initializes && linkage == Linkage::Export {
            let who = match only_data {
                true => {
                    "Nothing initializes a program's shim, and slean's library doesn't have it (spec 035 FR10)"
                }
                false => "Rust does that, and doesn't have it: its port has to (spec 035 FR50)",
            };
            return Err(format!(
                "{n}, a constant of {}, has to be computed as the module is initialized. {who}",
                info.name
            ));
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
            consts.push((given.clone(), init, sig.clone()));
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
    }
    // (of the code as Lean's compiler gives it: that's what the proof goes by, and what others get in the place of their calls)
    for f in &mut funcs {
        if let Some(new) = jit.taken_out(f, true) {
            *f = new;
        }
    }
    // spec 015 FR23: the small functions of imports that the module's own call are functions of this object's, too, and these calls go there: their code takes the place of the calls below. (What's there for
    // `meta` code alone runs while others are compiled, if at all. Macros are most of that, which would be four times as large.)
    let of_others = OfOthers::new(&*env);
    let is_meta = |f: &Name| {
        let its = |f: &Name| info.meta.contains(f);
        its(f) || f.made_for().is_some_and(|of| its(&of))
    };
    let its_own = funcs.len();
    if stands_for_its_c {
        let brought = brought(&*env, &of_others, &mut funcs, &is_meta)?;
        let by_name = brought.iter().map(|d| (d.decl().name().clone(), d.clone()));
        jit.env = Arc::new(crate::opt::OverlayEnv::new(
            jit.env.clone(),
            by_name.collect(),
        ));
        funcs.extend(brought);
    }
    for f in &mut funcs {
        if let Some(new) = jit.holding_more(f) {
            *f = new;
        }
    }
    // spec 046 FR7, FR18: in an executable, closures that needn't be made aren't, and a call passing one that captures nothing calls a copy of its callee specialized on it.
    let own: FxSet<Name> = info.decls.iter().cloned().collect();
    let code = CodeOf {
        env: &*env,
        own: &own,
        others: stands_for_its_c.then_some(&of_others),
    };
    let declared = |f: &Name| env.signature(f).is_some();
    let mut names = CopyNames::new(&declared);
    if executable {
        closures_unmade(&mut jit, &code, &mut funcs, &mut names);
    }
    // The functions the passes below rewrote or copied.
    let mut rewritten: FxMap<Name, Arc<Decl>> = FxMap::default();
    let mut decls: Vec<Arc<Decl>> = funcs.iter().map(|f| f.decl().clone()).collect();
    let mut closure_copies: Vec<Arc<Decl>> = Vec::new();
    if executable {
        let copies = &mut closure_copies;
        closure_specialize(&code, &mut decls, &mut rewritten, copies, &mut names);
    }
    // spec 046 FR11: a read of a constant whose value is a small scalar built from literals is
    // that literal. (In the copies, too.)
    for d in decls.iter_mut() {
        if let Some(rw) =
            crate::conv::scalar_const::fold(d, &|c| env.constant(c), &|f| env.signature(f))
        {
            *d = Arc::new(rw);
            rewritten.insert(d.name().clone(), d.clone());
        }
    }
    if !rewritten.is_empty() {
        // (a function that stays keeps its signature)
        let sigs = |f: &Name| {
            let made = || Some(Signature::new(rewritten.get(f)?.clone(), |_| false));
            let mut s = own::sig(&jit.env.signature(f).or_else(made)?);
            s.untouched = batch.as_ref().map_or(Vec::new(), |b| b.of_function(f));
            Some(Rc::new(s))
        };
        let was = by_name(&funcs);
        let judge = |f: &Name, d: &Arc<Decl>| changed_or_made(was.get(f), d, &sigs);
        let kept = keep_judged(&mut funcs, &rewritten, &closure_copies, &judge);
        // (for whoever asks for a function's body)
        jit.env = Arc::new(crate::opt::OverlayEnv::new(jit.env.clone(), kept));
    }
    // spec 015 FR24, FR25: which parameters of the functions compiled together leave what they are given
    // untouched, for the constructors given only to those, which are kept on the stack.
    jit.promises = batch.unwrap_or_else(|| {
        let decls: Vec<Arc<Decl>> = funcs.iter().map(|f| f.decl().clone()).collect();
        Arc::new(Promises::of(&decls, &|f| jit.called(f)))
    });
    // spec 048 FR9: each pass goes on from what the checks have accepted; what they refuse stays as it was before it.
    struct PreparedFn {
        now: Judged,
        alloc_charges: FxSet<VarId>,
    }
    // spec 046 FR13: in an executable, no counting of the unit's constants, persistent.
    let constants: FxSet<_> = jit.unit().consts.keys().copied().collect();
    let persistent = |c: &Name| constants.contains(&intern(c));
    let mut prepared: Vec<PreparedFn> = Vec::with_capacity(funcs.len());
    // spec 015 FR23: small callees inlined: each function's body as the passes above left it.
    let all = jit.all_inlined(&funcs, its_own).into_iter();
    let (all, charges): (Vec<Judged>, Vec<_>) = all.unzip();
    // (of the functions that only this object calls, those are compiled that something calls)
    let is_called = called_by(its_own, &all);
    for (d, _) in all
        .iter()
        .zip(&is_called)
        .skip(its_own)
        .filter(|(_, is)| **is)
    {
        jit.declare_defined(d.decl(), Linkage::Local)?;
    }
    let all = all.into_iter().zip(charges).zip(is_called);
    for (now, alloc_charges) in all.filter_map(|(d, is)| is.then_some(d)) {
        let mut pf = PreparedFn { now, alloc_charges };
        if executable && let Some(new) = jit.fewer_counts(&pf.now, &persistent) {
            pf.now = new;
        }
        // After it: it copies join points, and an object of a copy has a number of its own.
        if let Some((d, frame)) = super::stack_alloc::plan(pf.now.decl(), &jit.promises)
            && let Some(new) = jit.judge(&pf.now, Arc::new(d), frame)
        {
            pf.now = new;
        }
        prepared.push(pf);
    }

    // spec 046 FR15: the small loops calling nothing that the unit's functions call, inlined as
    // loops (after the reference-count passes, none of which takes a join point jumping to itself).
    // (A shim counts heartbeats. Those for objects that a function doesn't make any more go by variables of its own, numbers that nobody
    // asks for: a loop that has some stays a call, and what takes out such numbers leaves a function with some alone.)
    let counts = |pf: &PreparedFn| !executable && !pf.alloc_charges.is_empty();
    let at: FxMap<Name, Arc<Decl>> = prepared
        .iter()
        .filter(|pf| !counts(pf))
        .map(|pf| (pf.now.decl().name().clone(), pf.now.decl().clone()))
        .collect();
    let inline = |g: &Name| c_fn(&*jit.env, g).is_some_and(ops::has_machine_code);
    let callee = |f: &Name| {
        let d = at.get(f)?;
        let Decl::Fdecl { body, .. } = &**d else {
            return None;
        };
        (inline::is_loop(f, body) && inline::calls_nothing(f, body, &inline)).then(|| d.clone())
    };
    for pf in &mut prepared {
        if let Some(d) = inline::inline_loops(pf.now.decl(), &callee)
            && let Some(new) = jit.judge(&pf.now, Arc::new(d), pf.now.frame().clone())
        {
            pf.now = new;
            if !counts(pf)
                && let Some(new) = jit.answers_threaded(&pf.now)
            {
                pf.now = new;
            }
        }
    }
    // spec 046 FR3: in an executable, the functions returning a constructor in registers, from
    // the bodies as they are compiled.
    if executable {
        let decls: Vec<&Decl> = prepared.iter().map(|pf| &**pf.now.decl()).collect();
        let constant = |c: &Name| crate::conv::mv::constant_ctor(&*env.constant(c)?);
        let plans = crate::conv::mv::plans(&decls, &|d| jit.mv_eligible(d), &constant);
        jit.declare_mv(plans)?;
    }
    // spec 046 FR10: and those that take fewer words of the stack than another one of the circle in which they call each other.
    let decls: Vec<&Decl> = prepared.iter().map(|pf| &**pf.now.decl()).collect();
    jit.declare_inner(&decls)?;
    for pf in &prepared {
        jit.alloc_charges.clone_from(&pf.alloc_charges);
        let r = jit.define_planned(&pf.now);
        jit.alloc_charges.clear();
        r?;
        stats.functions += 1;
    }
    for (d, init, sig) in &consts {
        jit.define_as(d, *init, Convention::of_constant(sig.clone()))?;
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
    define_literal_init(&mut jit, &info)?;
    let mut late = Vec::new();
    for (phases, steps) in &plan {
        late.extend(init_fn(&mut jit, &info, steps, *phases)?);
    }
    if info.is_module && initializes {
        legacy_init_fn(&mut jit, &info)?;
    }
    if executable && info.decls.contains(&Name::from(name!("main"))) {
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
    let win_unwind = unit.win_unwind;
    if is_for_windows(unit.module.isa()) {
        has_room(unit.by_address.len()).map_err(|e| format!("{}: {e}", info.name))?;
    }
    let mut product = unit.module.finish();
    for (func, super::Begins(behind)) in unit.begins {
        let s = product.function_symbol(func);
        let s = product.object.symbol_mut(s);
        s.value += u64::from(behind);
        s.size -= u64::from(behind);
    }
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
    // spec 023 FR120: the initializers of the modules that it begins beside its imports, weakly: a link can leave such a module out
    // ([`crate::late_modules`]). The other initializers of the object may call one by the same name, and without asking whether it's
    // there: the last of them asks for the same module's by a name that isn't weak ([`legacy_init_fn`]).
    for id in late {
        let s = product.function_symbol(id);
        product.object.symbol_mut(s).weak = true;
    }
    if let Some(cie) = cie {
        write_eh_frame(&mut product, cie, &unwind).map_err(|e| format!("{}: {e}", info.name))?;
    }
    write_win_unwind(&mut product, &win_unwind).map_err(|e| format!("{}: {e}", info.name))?;
    let mut bytes = product.emit().map_err(|e| format!("{}: {e}", info.name))?;
    let_addresses_be_computed(&mut bytes).map_err(|e| format!("{}: {e}", info.name))?;
    slean_base::replace::replace_file(out, &bytes)
        .map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(stats)
}

/// spec 015 FR41: marks each instruction of the ELF object `bytes` for x86-64 that loads an address from the global offset table as one that a
/// linker may change into one that computes it, as it does where it knows how far away that address is. Cranelift's objects have the relocation
/// without that mark: GNU's linker changes such an instruction all the same, and `lld`, which links slean's own library, doesn't.
fn let_addresses_be_computed(bytes: &mut [u8]) -> Result<(), String> {
    use cranelift_object::object::read::elf::{FileHeader as _, Rela as _, SectionHeader as _};
    use cranelift_object::object::{LittleEndian as LE, elf};
    if !bytes.starts_with(&elf::ELFMAG) {
        return Ok(());
    }
    let failed = |e: cranelift_object::object::Error| e.to_string();
    let data = &*bytes;
    let header = elf::FileHeader64::<LE>::parse(data).map_err(failed)?;
    if header.e_machine(LE) != elf::EM_X86_64 {
        return Ok(());
    }
    let sections = header.sections(LE, data).map_err(failed)?;
    let mut marked = Vec::new();
    for section in sections.iter() {
        let Some((loads, _)) = section.rela(LE, data).map_err(failed)? else {
            continue;
        };
        let code = sections.section(section.info_link(LE)).map_err(failed)?;
        let code = code.data(LE, data).map_err(failed)?;
        for (i, load) in loads.iter().enumerate() {
            // `mov address(%rip), register`, whose last four bytes are the relocation's
            let at = load.r_offset(LE) as usize;
            let is_a_load = |c: &[u8]| matches!(c, [0x48 | 0x4c, 0x8b, m] if m & 0xc7 == 5);
            let before = at.checked_sub(3).and_then(|from| code.get(from..at));
            if load.r_type(LE, false) == elf::R_X86_64_GOTPCREL
                && load.r_addend(LE) == -4
                && before.is_some_and(is_a_load)
            {
                let info =
                    section.sh_offset(LE) as usize + i * std::mem::size_of::<elf::Rela64<LE>>() + 8;
                let symbol = u64::from(load.r_sym(LE, false)) << 32;
                marked.push((info, symbol | u64::from(elf::R_X86_64_REX_GOTPCRELX.0)));
            }
        }
    }
    for (at, info) in marked {
        bytes[at..at + 8].copy_from_slice(&info.to_le_bytes());
    }
    Ok(())
}

/// The functions and constants whose address the machine code of `ctx` reads from memory. An object for Windows has that of each
/// in a section of its own (`.refptr.<name>`).
pub(super) fn by_address(
    ctx: &cranelift_codegen::Context,
) -> impl Iterator<Item = ir::UserExternalName> + '_ {
    use cranelift_codegen::RelocTarget::ExternalName;
    use cranelift_codegen::binemit::Reloc;
    let relocs = ctx.compiled_code().map_or(&[][..], |c| c.buffer.relocs());
    relocs.iter().filter_map(|r| match (&r.kind, &r.target) {
        (Reloc::X86GOTPCRel4, ExternalName(ir::ExternalName::User(of))) => {
            Some(ctx.func.params.user_named_funcs()[*of].clone())
        }
        _ => None,
    })
}

/// Whether `isa`'s objects are for Windows.
fn is_for_windows(isa: &dyn cranelift_codegen::isa::TargetIsa) -> bool {
    isa.default_call_conv() == cranelift_codegen::isa::CallConv::WindowsFastcall
}

/// spec 015 FR103: whether an object for Windows can say how many sections it has, with one for each of `by_address` functions and
/// constants ([`by_address`]) beside its few others (its own, and one for each function that Cranelift calls by itself). It counts to
/// 65,279, and what writes it cuts a larger number off without a word.
fn has_room(by_address: usize) -> Result<(), String> {
    const MOST: usize = 65_279 - 64;
    match by_address > MOST {
        true => Err(format!(
            "its code takes the addresses of {by_address} functions and constants, and an object for Windows has room for {MOST}"
        )),
        false => Ok(()),
    }
}

/// `info` as Windows reads it (`UNWIND_INFO`).
pub(super) fn frame_of(info: &cranelift_codegen::isa::unwind::winx64::UnwindInfo) -> Vec<u8> {
    let mut buf = vec![0; info.emit_size()];
    info.emit(&mut buf);
    buf
}

/// [`frame_of`] a function that has nothing on the stack but where it returns to: version 1, and no more said.
pub(super) const NO_FRAME: [u8; 4] = [1, 0, 0, 0];

/// Emits COFF `.xdata` (`UNWIND_INFO`) and `.pdata` (`RUNTIME_FUNCTION`) sections for Windows x64
/// AOT objects (spec 035 FR11), using `IMAGE_REL_AMD64_ADDR32NB` image-relative relocations.
fn write_win_unwind(
    product: &mut cranelift_object::ObjectProduct,
    funcs: &[(FuncId, usize, Vec<u8>)],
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
    for (func, code_len, frame) in funcs {
        if *code_len == 0 {
            continue;
        }
        let Some((func_sym, _)) = product.functions[*func] else {
            continue;
        };
        let xdata_off = product.object.append_section_data(xdata, frame, 4);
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
    /// `lean_io_result_mk_ok(lean_box(0))`, which is among the unit's data: a program begins with some eight thousand of these, one for each
    /// module's initializer and each call of one. It isn't counted, so that whoever drops it does nothing.
    fn ok_unit(&mut self) -> Result<ir::Value, String> {
        let sym = "_slean_ok";
        let ok = match self.t.jit.unit().data.get(sym) {
            Some(&ok) => ok,
            None => {
                let ok = self.t.jit.declare_data(sym, Linkage::Local, 16, false)?;
                let mut words = Words::new(16);
                words.header(16, 1, 0);
                words.value(8, Ground::Scalar(1));
                words.define(self.t.jit, ok, sym)?;
                ok
            }
        };
        Ok(self.t.data_addr(ok))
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
        let f = self.t.linked_func(sym, &[types::I8], types::I64);
        let c = self.t.b.ins().call(f, &[self.builtin]);
        let res = self.t.b.inst_results(c)[0];
        self.check(res);
        self.t.dec(res, false);
        Ok(())
    }

    /// [`InitFn::call_init`] where the program has `sym`, whose name has to be weak.
    fn call_init_that_is_there(&mut self, sym: &str) -> FuncId {
        let f = self.t.linked_func(sym, &[types::I8], types::I64);
        let sig = self.t.b.func.dfg.ext_funcs[f].signature;
        let addr = self.t.b.ins().func_addr(types::I64, f);
        let there = self.t.b.create_block();
        let after = self.t.b.create_block();
        self.t.b.ins().brif(addr, there, &[], after, &[]);
        self.t.b.switch_to_block(there);
        let c = self.t.b.ins().call_indirect(sig, addr, &[self.builtin]);
        let res = self.t.b.inst_results(c)[0];
        self.check(res);
        self.t.dec(res, false);
        self.t.b.ins().jump(after, &[]);
        self.t.b.switch_to_block(after);
        self.t.jit.funcs[sym]
    }

    /// Calls the IO function `f` (an `[init]` initializer, no C parameters) for its result.
    fn call_io(&mut self, f: &Name) -> Result<ir::Value, String> {
        let decl = self
            .t
            .jit
            .env
            .signature(f)
            .ok_or_else(|| format!("unknown initializer '{f}'"))?;
        if !decl.params().iter().all(|p| matches!(p.ty, IrType::Void)) {
            return Err(format!("initializer {f} takes parameters"));
        }
        let res = self.t.full_app(None, f, &[], decl.result_type())?;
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
            asks: Default::default(),
            reads: Default::default(),
            right_to_look: Default::default(),
            its_own: None,
            tells_numbers: Default::default(),
            anew: Default::default(),
            asked: None,
            facts: Facts::default(),
            hb: 0,
            versioned: 0,
            slow_counts: Vec::new(),
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            given: None,
            incomplete: None,
            places: FxMap::default(),
            gvs: FxMap::default(),
            frefs: FxMap::default(),
        };
        let r = body(&mut t, &params);
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    if let Some(log) = slean_base::log("code") {
        log.write(&super::ir_dump::code(&name.to_string(), &ctx.func));
    }
    jit.define_code(func, &mut ctx, name)?;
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
    let main = Name::from(name!("main"));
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
            let Callee::Direct { func, how, .. } = t.callee(&main)? else {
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
                    .linked_call("lean_mk_string", &[types::I64], types::I64, &[arg])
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
            let args = t.pass(&how, args);
            let c = t.call_as(&how, Target::Function(main_ref), &args);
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
            .linked_call(
                "lean_setup_args",
                &[types::I32, types::I64],
                types::I64,
                &[argc, argv],
            )
            .ok_or("lean_setup_args returns nothing")?;
        let builtin = t.b.ins().iconst(types::I8, 1);
        let res = t
            .linked_call(&init, &[types::I8], types::I64, &[builtin])
            .ok_or("the module's initializer returns nothing")?;
        t.linked_call("lean_io_mark_end_initialization", &[], types::INVALID, &[]);
        let ran = t.b.create_block();
        let joined = t.b.create_block();
        t.b.append_block_param(joined, types::I64);
        let ok = is_ok(t, res);
        t.b.ins().brif(ok, ran, &[], joined, &[res.into()]);
        t.b.switch_to_block(ran);
        t.dec(res, false);
        t.linked_call("lean_init_task_manager", &[], types::INVALID, &[]);
        let run_ref = t.func_ref(run);
        let run_addr = t.b.ins().func_addr(types::I64, run_ref);
        let res = t
            .linked_call(
                "lean_run_main",
                &[types::I64, types::I32, types::I64],
                types::I64,
                &[run_addr, argc, argv],
            )
            .ok_or("lean_run_main returns nothing")?;
        t.b.ins().jump(joined, &[res.into()]);
        t.b.switch_to_block(joined);
        let res = t.b.block_params(joined)[0];
        t.linked_call("lean_finalize_task_manager", &[], types::INVALID, &[]);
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
            lean_io_result_show_error,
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

/// Emits `initialize_<phase><pkg>_<Module>` (`emitInitFn`), which does `steps` after the imports'. It gives the initializers that it calls
/// only where they're there: their names have to be weak.
fn init_fn(
    jit: &mut Jit,
    info: &ModuleInfo,
    steps: &[Step],
    phases: IrPhases,
) -> Result<Vec<FuncId>, String> {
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
    // Imports of this phase, by their initializers' names, and what the run-time one initializes beside them.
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
    let beside = info.beside.iter().filter(|_| phases == IrPhases::Runtime);
    let beside = beside.map(|(m, pkg)| module_init_fn_name(m, pkg.as_deref(), phases));
    let mut late = Vec::new();
    let lean_init = if phases == IrPhases::Comptime {
        None
    } else if info.uses_lean && !Name::from(name!("Lean")).is_prefix_of(&info.name) {
        Some("lean_initialize")
    } else {
        Some(lean_initialize_runtime_module.name())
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
            asks: Default::default(),
            reads: Default::default(),
            right_to_look: Default::default(),
            its_own: None,
            tells_numbers: Default::default(),
            anew: Default::default(),
            asked: None,
            facts: Facts::default(),
            hb: 0,
            versioned: 0,
            slow_counts: Vec::new(),
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            given: None,
            incomplete: None,
            places: FxMap::default(),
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
            let ok = f.ok_unit()?;
            f.t.b.ins().return_(&[ok]);
            f.t.b.switch_to_block(first);
            let one = f.t.b.ins().iconst(types::I8, 1);
            f.t.b.ins().store(NOTRAP, one, flag_addr, 0);
            if let Some(init) = lean_init {
                f.t.linked_call(init, &[], types::INVALID, &[]);
            }
            // This module's literals, before any of its code runs.
            if f.t.jit.unit().lits_once.is_some() {
                f.t.literals_built()?;
            }
            for i in &imports {
                f.call_init(i)?;
            }
            for i in beside {
                late.push(f.call_init_that_is_there(&i));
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
                        f.t.c_call(lean_mark_persistent, &[types::I64], types::INVALID, &[v]);
                    }
                    f.t.dec(res, false);
                }
            }
            let ok = f.ok_unit()?;
            f.t.b.ins().return_(&[ok]);
            Ok(())
        })();
        let InitFn { t, .. } = f;
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.define_code(func, &mut ctx, sym)?;

    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(late)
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
            asks: Default::default(),
            reads: Default::default(),
            right_to_look: Default::default(),
            its_own: None,
            tells_numbers: Default::default(),
            anew: Default::default(),
            asked: None,
            facts: Facts::default(),
            hb: 0,
            versioned: 0,
            slow_counts: Vec::new(),
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            given: None,
            incomplete: None,
            places: FxMap::default(),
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
        let ok = f.ok_unit()?;
        f.t.b.ins().return_(&[ok]);
        f.t.b.switch_to_block(first);
        let one = f.t.b.ins().iconst(types::I8, 1);
        f.t.b.ins().store(NOTRAP, one, flag_addr, 0);
        let r = (|| -> Result<(), String> {
            for c in &calls {
                f.call_init(c)?;
            }
            let ok = f.ok_unit()?;
            f.t.b.ins().return_(&[ok]);
            Ok(())
        })();
        let InitFn { t, .. } = f;
        let Translator { mut b, .. } = t;
        r?;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.define_code(func, &mut ctx, sym)?;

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
            asks: Default::default(),
            reads: Default::default(),
            right_to_look: Default::default(),
            its_own: None,
            tells_numbers: Default::default(),
            anew: Default::default(),
            asked: None,
            facts: Facts::default(),
            hb: 0,
            versioned: 0,
            slow_counts: Vec::new(),
            virt: Default::default(),
            multi: FxMap::default(),
            jumps: Vec::new(),
            given: None,
            incomplete: None,
            places: FxMap::default(),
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
                        lean_mk_string_unchecked,
                        &[types::I64, types::I64, types::I64],
                        types::I64,
                        &[p, sz, len],
                    )
                    .unwrap()
                }
                LitVal::Num(n) => {
                    let data = t.jit.cstring(&n.to_decimal())?;
                    let p = t.data_addr(data);
                    t.c_call(lean_cstr_to_nat, &[types::I64], types::I64, &[p])
                        .unwrap()
                }
            };
            t.c_call(lean_mark_persistent, &[types::I64], types::INVALID, &[o]);
            let addr = t.data_addr(*slot);
            t.b.ins().store(NOTRAP, o, addr, 0);
        }
        let built = t.b.ins().iconst(types::I8, 1);
        t.b.ins().return_(&[built]);
        let Translator { mut b, .. } = t;
        b.seal_all_blocks();
        b.finalize(target);
    }
    jit.define_code(func, &mut ctx, "_slean_literals_init")?;
    jit.m().clear_context(&mut ctx);
    jit.ctx = ctx;
    jit.fctx = fctx;
    Ok(())
}

/// Compiles the modules `mods` of `env` into a shim's object files under `dir` (`<Module>.o`).
/// Returns the object files, in the order of `mods`, and the total statistics. (`of_leans`: the last of
/// `mods` has what a program lacks of Lean's own library, and nobody runs its initializer.)
pub fn compile_modules(
    env: Arc<dyn JitEnv>,
    mods: &[Arc<ModuleInfo>],
    dir: &Path,
    of_leans: bool,
) -> Result<(Vec<PathBuf>, Stats), String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // spec 015 FR24: one summary for every function the modules compile together, so a constructor
    // passed to another module's function of the batch can stay on the stack too.
    let promises = Arc::new({
        let mut fns = vec![];
        for m in mods {
            for n in &m.decls {
                if let Some(d) = env.body(n)
                    && matches!(&*d, Decl::Fdecl { .. })
                    && !d.params().is_empty()
                {
                    fns.push(d);
                }
            }
        }
        Promises::of(&fns, &|f| env.signature(f).map(|d| Rc::new(own::sig(&d))))
    });
    let results = slean_base::desks::each(mods.len(), |i| {
        let out = dir.join(format!("{}.o", mods[i].name));
        let r = slean_base::panic::catching(|| {
            let only_data = of_leans && i + 1 == mods.len();
            let (env, m) = (env.clone(), mods[i].clone());
            let of_a_shim = For::AShim(promises.clone(), only_data);
            compile_module(env, m, Order::Files, &out, of_a_shim)
        })
        .unwrap_or_else(|p| {
            Err(p
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "panic".into()))
        });
        (out, r)
    });
    let mut total = Stats::default();
    let mut objs = Vec::new();
    let mut errors = Vec::new();
    for (m, (out, r)) in mods.iter().zip(results) {
        match r {
            Ok(s) => {
                total.functions += s.functions;
                total.constants += s.constants;
                objs.push(out);
            }
            Err(e) => errors.push(format!("{}: {e}", m.name)),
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

/// Links object files into the shared library `out` with the system C compiler driver (`cc`) and
/// the linker arguments `extra` (an executable's shim's SONAME and initializer alias, spec 035
/// FR10): the runtime and Lean's libraries provide the undefined symbols when it is loaded, and its
/// own references are bound to its own definitions. The library is linked next to `out` and renamed
/// into place: a process may have the old one mapped.
pub fn link_shared(objs: &[PathBuf], out: &Path, extra: &[String]) -> Result<(), String> {
    let linked = slean_base::replace::replace_with(out, |part| {
        link_as(objs, part, extra).map_err(std::io::Error::other)
    });
    linked.map_err(|e| format!("{}: {e}", out.display()))
}

/// [`link_shared`] straight into the file `out`, whose name lld writes into a DLL: for a directory of this link's alone.
pub(crate) fn link_as(objs: &[PathBuf], out: &Path, extra: &[String]) -> Result<(), String> {
    // The link's own files, named for this link alone: processes (Lake's jobs) and threads may link
    // the same library at once, and each removes its files when its link is done.
    let tag = unique_tag();
    // A response file: a shim can have thousands of modules.
    let rsp = out.with_extension(format!("{tag}.rsp"));
    let mut files: Vec<String> = objs.iter().map(|o| o.display().to_string()).collect();
    let names = out.with_extension(format!("{tag}.def"));
    if cfg!(windows) {
        std::fs::write(&names, names_for_others(objs)?)
            .map_err(|e| format!("{}: {e}", names.display()))?;
        files.push(names.display().to_string());
    }
    let args = slean_base::response::text(files.into_iter());
    std::fs::write(&rsp, args).map_err(|e| format!("{}: {e}", rsp.display()))?;
    let mut cc = std::process::Command::new(if cfg!(windows) { "clang" } else { "cc" });
    if cfg!(target_vendor = "apple") {
        // Mach-O (spec 035 FR7): references to the host slean resolve when the library is
        // loaded, as `-shared` leaves them undefined on Linux; the two-level namespace already
        // binds the library's own references to its definitions (no `-Bsymbolic`).
        cc.args(["-dynamiclib", "-Wl,-undefined,dynamic_lookup"]);
    } else if cfg!(windows) {
        // Windows PE/COFF (spec 035 FR11): DLLs always bind intra-DLL references directly; every global definition is
        // exported, by a list ([`names_for_others`]), so that `GetProcAddress` finds all module symbols.
        cc.arg("-shared");
    } else {
        cc.args(["-shared", "-Wl,-Bsymbolic"]);
    }
    cc.args(extra);
    let link = cc.arg("-o").arg(out).arg(format!("@{}", rsp.display()));
    let status = slean_base::starts::status(link).map_err(|e| format!("cc: {e}"));
    let _ = std::fs::remove_file(&rsp);
    if cfg!(windows) {
        let _ = std::fs::remove_file(&names);
    }
    match status? {
        status if status.success() => Ok(()),
        status => Err(format!("cc -shared failed: {status}")),
    }
}

/// spec 035 FR10 on Windows: every name that the objects `objs` define for others, as the linker reads a list of what a DLL exports (`.def`): a function by its name, and a variable with
/// `DATA` behind it, by which its import library has no function of that name. (`--export-all-symbols` leaves out what a library of the link has by the same name, and Lean's have all of
/// Lean's: a program's shim had none of its functions for the program then, Dec 31, 2026.) Where there's none, the linker would take it for no list: that's an error.
fn names_for_others(objs: &[PathBuf]) -> Result<String, String> {
    use object::read::{Object as _, ObjectSection as _, ObjectSymbol as _};
    let mut lines = std::collections::BTreeSet::new();
    for obj in objs {
        let of = |why: &dyn std::fmt::Display| format!("{}: {why}", obj.display());
        let data = std::fs::read(obj).map_err(|e| of(&e))?;
        let file = object::File::parse(&*data).map_err(|e| of(&e))?;
        for symbol in file
            .symbols()
            .filter(|s| s.is_global() && s.is_definition())
        {
            let name = symbol.name().map_err(|e| of(&e))?;
            let section = symbol.section_index().map(|i| file.section_by_index(i));
            let is_code =
                section.is_some_and(|s| s.is_ok_and(|s| s.kind() == object::SectionKind::Text));
            lines.insert(format!("  {name}{}\n", if is_code { "" } else { " DATA" }));
        }
    }
    let lines: String = lines.into_iter().collect();
    match lines.is_empty() {
        true => Err(format!("no name for others in {objs:?}")),
        false => Ok(format!("EXPORTS\n{lines}")),
    }
}

/// A tag no other link or seal of this process or of another running one uses: the process id and
/// a count within it.
pub(crate) fn unique_tag() -> String {
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    format!("{}.{n}", std::process::id())
}

/// The build id of the running executable ([`slean_os::objects::build_id`]), as hex: the same for copies of one build
/// (`target/slean-toolchain/bin/lean` is a copy of slean).
fn exe_build_id() -> Option<String> {
    let id = slean_os::objects::build_id()?;
    Some(id.iter().map(|b| format!("{b:02x}")).collect())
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
                format!(
                    "blake3 {}",
                    slean_base::hash::hex(&slean_base::hash::digest(&bytes))
                )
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
    ID.get_or_init(|| {
        let digest = slean_base::hash::digest(compiler_key().as_bytes());
        slean_base::hash::hex(&digest)[..16].to_string()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 048 FR9: a copy of a function that the check refuses is left out, with every function that calls it,
    /// through other copies too: those stay as Lean's compiler gave them.
    #[test]
    fn what_calls_a_refused_copy_stays_as_it_was() {
        let name = Name::from_dotted;
        let one = || Param {
            x: 1,
            borrow: true,
            ty: IrType::Object,
        };
        // (calls `g`, else gives back its parameter, which it only borrows: wrong without the count before)
        let f = |f: &str, g: Option<&str>, right: bool| {
            let mut instrs = Vec::new();
            let mut ret = 1;
            if let Some(g) = g {
                let call = Expr::Fap(name(g), vec![Arg::Var(1)]);
                instrs.push(Instr::Vdecl(2, IrType::Object, call));
                ret = 2;
            } else if right {
                instrs.push(Instr::Inc {
                    x: 1,
                    n: 1,
                    check: true,
                    persistent: false,
                });
            }
            let term = Terminal::Ret(Arg::Var(ret));
            Arc::new(Decl::Fdecl {
                name: name(f),
                params: vec![one()],
                ty: IrType::Object,
                body: FnBody { instrs, term },
                info: DeclInfo::default(),
            })
        };
        let sigs = |_: &Name| {
            Some(Rc::new(own::Sig {
                params: vec![one()],
                untouched: Vec::new(),
                c: false,
                ret: IrType::Object,
                held: Vec::new(),
                held_ret: false,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let was: Vec<Arc<Decl>> = ["M.f", "M.g", "M.h"]
            .iter()
            .map(|n| f(n, None, true))
            .collect();
        let copies = [
            f("wrong", None, false),
            f("calls_wrong", Some("wrong"), true),
            f("right", None, true),
        ];
        let new = [
            f("M.f", Some("wrong"), true),
            f("M.g", Some("calls_wrong"), true),
            f("M.h", Some("right"), true),
        ];
        let rewritten = (copies.iter().chain(&new)).map(|d| (d.name().clone(), d.clone()));
        let mut funcs: Vec<Judged> = was.iter().map(|d| Judged::test(d.clone())).collect();
        let was_judged = by_name(&funcs);
        let judge = |f: &Name, d: &Arc<Decl>| changed_or_made(was_judged.get(f), d, &sigs);
        let kept = keep_judged(&mut funcs, &rewritten.collect(), &copies, &judge);
        let mut names: Vec<String> = kept.keys().map(|f| f.to_string()).collect();
        names.sort_unstable();
        assert_eq!(names, ["M.h", "right"]);
        let left: Vec<&Decl> = funcs.iter().map(|f| &**f.decl()).collect();
        assert_eq!(left, [&*was[0], &*was[1], &*new[2], &*copies[2]]);
    }

    /// spec 015 FR82: a closed term is one whatever macro scopes its name has: its own, or those of the
    /// function it is of.
    #[test]
    fn closed_terms_with_macro_scopes_are_known() {
        use crate::name::Name;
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
            assert_eq!(
                super::named_as_closed_term(&Name::printed(n)),
                closed,
                "{n}"
            );
        }
    }

    /// spec 035 FR10: links of one library at once (two programs of a package that need the same shim beside them)
    /// each use files of their own: 8 threads link the same objects into the
    /// same library 6 times each, overlapping, and every link succeeds, leaving no file behind. With the response file
    /// and dynamic list named for the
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
        // staggered and repeated, so that links start while others finish (and remove their files)
        let links: Vec<_> = (0..8u64)
            .map(|t| {
                let (obj, out) = (obj.clone(), out.clone());
                slean_base::thread::spawn(move || {
                    std::thread::sleep(std::time::Duration::from_millis(3 * t));
                    (0..6).try_for_each(|_| super::link_shared(&[obj.clone()], &out, &[]))
                })
            })
            .collect();
        for l in links {
            l.join().unwrap().expect("every link succeeds");
        }
        let left: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|n| n != "T.o" && n != "libT.so")
            .collect();
        assert!(left.is_empty(), "no link's files left behind: {left:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The functions `functions`, each giving its number there, and the variables `variables`, compiled for this system.
    fn object_of(functions: &[&str], variables: &[&str]) -> Vec<u8> {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_module::{DataDescription, Linkage, Module, default_libcall_names};
        use cranelift_object::{ObjectBuilder, ObjectModule};
        let isa = super::super::host_isa(true).unwrap();
        let mut module =
            ObjectModule::new(ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap());
        for (n, name) in functions.iter().enumerate() {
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
            let v = b.ins().iconst(types::I64, n as i64);
            b.ins().return_(&[v]);
            b.finalize(module.target_config());
            module.define_function(id, &mut ctx).unwrap();
        }
        for name in variables {
            let id = module
                .declare_data(name, Linkage::Export, true, false)
                .unwrap();
            let mut data = DataDescription::new();
            data.define(Box::new([7; 8]));
            module.define_data(id, &data).unwrap();
        }
        module.finish().emit().unwrap()
    }

    /// spec 035 FR10: a library that slean links has each of its names for others, also those that another library of the link has: a program's shim on Windows has
    /// what slean has no native code for, and Lean's libraries have these names, too.
    #[test]
    fn a_library_has_its_names_though_another_one_has_them() {
        let dir = std::env::temp_dir().join(format!("slean-link-names-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let link = |name: &str, functions: &[&str], variables: &[&str], with: &[String]| {
            let object = dir.join(format!("{name}.o"));
            std::fs::write(&object, object_of(functions, variables)).unwrap();
            let library = dir.join(format!("{name}{}", std::env::consts::DLL_SUFFIX));
            let mut extra = with.to_vec();
            let mut linked = library.display().to_string();
            if cfg!(windows) {
                linked += ".a";
                extra.push(format!("-Wl,--out-implib,{linked}"));
            }
            super::link_as(&[object], &library, &extra).unwrap();
            (library, linked)
        };
        let (_, other) = link(
            "other",
            &["l_slean_both", "l_slean_other"],
            &["l_slean_data"],
            &[],
        );
        let (one, _) = link(
            "one",
            &["l_slean_both", "l_slean_one"],
            &["l_slean_data"],
            &[other],
        );
        let is_its = |name: &str| name.starts_with("l_slean_");
        let mut names = crate::jit::shim::defined_symbols(&one, is_its).unwrap();
        names.sort();
        assert_eq!(names, ["l_slean_both", "l_slean_data", "l_slean_one"]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR10: the list of what a DLL has for others tells a variable from a function, whose names C code calls by a jump of the import library's; and there's no DLL without any.
    #[test]
    fn a_dll_s_names_are_listed_by_what_they_are() {
        let file = std::env::temp_dir().join(format!("slean-names-{}.o", std::process::id()));
        // (an object for Windows on every machine: slean's own compiler makes objects for the machine's processor alone)
        let of = |functions: &[&str], variables: &[&str]| {
            use cranelift_object::object::write::{Object, StandardSection, Symbol, SymbolSection};
            use cranelift_object::object::{Architecture, BinaryFormat, Endianness};
            use cranelift_object::object::{SymbolFlags, SymbolKind, SymbolScope};
            let mut object =
                Object::new(BinaryFormat::Coff, Architecture::X86_64, Endianness::Little);
            for (names, section, kind) in [
                (functions, StandardSection::Text, SymbolKind::Text),
                (variables, StandardSection::Data, SymbolKind::Data),
            ] {
                let section = object.section_id(section);
                for name in names {
                    let value = object.append_section_data(section, &[0xc3; 8], 8);
                    object.add_symbol(Symbol {
                        name: name.as_bytes().to_vec(),
                        value,
                        size: 8,
                        kind,
                        scope: SymbolScope::Dynamic,
                        weak: false,
                        section: SymbolSection::Section(section),
                        flags: SymbolFlags::None,
                    });
                }
            }
            std::fs::write(&file, object.write().unwrap()).unwrap();
            super::names_for_others(std::slice::from_ref(&file))
        };
        let names = of(&["l_f", "initialize_M"], &["l_c"]).unwrap();
        assert_eq!(names, "EXPORTS\n  initialize_M\n  l_c DATA\n  l_f\n");
        assert!(
            of(&[], &[])
                .unwrap_err()
                .starts_with("no name for others in")
        );
        std::fs::remove_file(&file).unwrap();
        assert!(super::names_for_others(&[file]).is_err());
    }

    /// spec 015 FR103: what counts the sections of an object for Windows counts them right, and one with more than such an object
    /// has room for isn't written.
    #[test]
    fn an_object_for_windows_counts_its_sections() {
        use cranelift_codegen::settings::{self, Configurable as _};
        use object::read::{Object as _, ObjectSymbol as _};
        let mut flags = settings::builder();
        flags.set("is_pic", "true").unwrap();
        // (the one processor that slean's objects for Windows are for)
        let Ok(isa) = cranelift_codegen::isa::lookup("x86_64-pc-windows-gnu".parse().unwrap())
        else {
            return;
        };
        let isa = isa.finish(settings::Flags::new(flags)).unwrap();
        assert!(is_for_windows(&*isa));
        let builder = ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap();
        let mut module = ObjectModule::new(builder);
        let mut fctx = FunctionBuilderContext::new();
        let mut taken = FxSet::default();
        // Three functions, each of which takes the addresses of two functions and a constant more than the one before it, and calls
        // another one.
        for of in 1..4 {
            let mut ctx = module.make_context();
            ctx.func.signature.returns.push(AbiParam::new(types::I64));
            let id = module
                .declare_function(&format!("f{of}"), Linkage::Export, &ctx.func.signature)
                .unwrap();
            let sig = module.make_signature();
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.switch_to_block(entry);
            b.seal_block(entry);
            let mut sum = b.ins().iconst(types::I64, 0);
            for i in 0..2 * of {
                let other = module.declare_function(&format!("g{i}"), Linkage::Import, &sig);
                let other = module.declare_func_in_func(other.unwrap(), b.func);
                let at = b.ins().func_addr(types::I64, other);
                sum = b.ins().iadd(sum, at);
            }
            for i in 0..of {
                let constant = module.declare_data(&format!("c{i}"), Linkage::Import, true, false);
                let constant = module.declare_data_in_func(constant.unwrap(), b.func);
                let at = b.ins().symbol_value(types::I64, constant);
                sum = b.ins().iadd(sum, at);
            }
            let called = module.declare_function("called", Linkage::Import, &sig);
            let called = module.declare_func_in_func(called.unwrap(), b.func);
            b.func.dfg.ext_funcs[called].colocated = true;
            b.ins().call(called, &[]);
            b.ins().return_(&[sum]);
            b.finalize(module.target_config());
            module.define_function(id, &mut ctx).unwrap();
            taken.extend(by_address(&ctx));
        }
        let bytes = module.finish().emit().unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let named: Vec<_> = (file.symbols().filter_map(|s| s.name().ok()))
            .filter(|n| n.starts_with(".refptr."))
            .collect();
        assert_eq!((named.len(), taken.len()), (9, 9), "{named:?}");
        assert_eq!(has_room(65_000), Ok(()));
        let why = has_room(70_000).unwrap_err();
        assert!(why.contains("70000"), "{why}");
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

    #[test]
    fn build_id_is_read() {
        // spec 031 FR128: the one name of the build, made from what tells the program from others.
        let (key, name) = (compiler_key(), build_id());
        let is_hex = |id: &str| id.chars().all(|c| c.is_ascii_hexdigit());
        assert!(name.len() == 16 && is_hex(name), "{name}");
        let id = exe_build_id();
        // (A test's executable is linked as slean's is on Linux and macOS, with an id of the linker's. On Windows a linker writes one where it's asked to, as slean's link does: without it the program
        // is known by its bytes.)
        assert!(id.is_some() || cfg!(windows));
        match id {
            Some(id) => {
                assert!(id.len() >= 16 && is_hex(&id), "{id}");
                assert!(key.starts_with(&format!("build-id {id} ")), "{key}");
            }
            None => assert!(key.starts_with("blake3 "), "{key}"),
        }
    }
}
