//! Native code for IR declarations with Cranelift (milestone I2).
//!
//! Each declaration becomes a function with the C ABI that Lean's C backend gives it
//! (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.36.0): parameters of their C types with `void`
//! parameters omitted, a `lean_object**` array for boxed functions of more than 16 parameters,
//! and the IR's `_boxed` declarations for closures and the boxed ABI. Compiled functions call
//! functions with native code (Lean's compiled libraries, or functions compiled here) directly
//! and reach functions that only the interpreter can run through a trampoline, so a module can be
//! compiled on its own. The fast paths of `lean.h` (reference counting, boxing, constructor
//! fields) are inlined; everything else calls the runtime.
//!
//! [`Jit`] compiles into the running process and registers the functions under their C
//! symbols, where the interpreter's native lookup finds them.

use crate::code::FxMap;
use slean_base::name;
use std::sync::Arc;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, UserFuncName,
    condcodes::IntCC, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};

use crate::abi::{self, Obj};
use crate::code::{FnId, Scope, intern, intern_in, name_of};
use crate::interp::{self, Env, Named, SharedEnv};
use crate::name::{Name, mangled_boxed_name};
use crate::native::{self, Kind};
use crate::opt::reuse::{Outcome, Reused};
use crate::types::*;

pub mod aot;
mod damage;
pub(crate) mod escape;
mod inline;
mod ir_dump;
pub(crate) mod ops;
mod perf_map;
pub mod shim;
mod stack_alloc;

/// What the compiler needs to know about the declarations it compiles and calls.
/// spec 003 FR21: `Send + Sync`: compiled batches and their compile threads keep it, so an
/// environment over a thread's objects is no `JitEnv` (a shared copy of it is: [`Env::shared`]).
pub trait JitEnv: Env + Send + Sync {
    /// The IR declaration of `f`, its body included.
    fn body(&self, f: &Name) -> Option<Arc<Decl>>;

    /// The IR declaration of `f` but its body.
    fn signature(&self, f: &Name) -> Option<Signature> {
        let linked = |d: &Decl| self.stock_links(d.name());
        self.body(f).map(|d| Signature::new(d, linked))
    }

    /// spec 015 FR74, FR78: the id by which compiled code calls `f` back in the interpreter, whatever
    /// environment it runs in then: for a function that is Lean's library's here, or a precompiled
    /// module's, that one's ([`Scope`]).
    fn id(&self, f: &Name) -> FnId {
        intern(f)
    }

    /// The declaration that this environment gives `f`, without waiting for one (spec 015 FR75).
    fn given(&self, f: &Name) -> Option<Arc<crate::code::Code>> {
        interp::given(self, self.id(f))
    }

    /// Whether the code of `d` may be compiled here: not when a name in its body gives a function its
    /// module cannot mean: for a declaration of Lean's library or of a precompiled module, another than
    /// it was compiled with (spec 015 FR74, FR78); for any other imported one, one of the module being
    /// elaborated, or none (FR73).
    fn compiles(&self, d: &Decl) -> bool {
        let _ = d;
        true
    }

    /// spec 015 FR82: whether `f` is a closed term, which Lean's compiler took out of a function: local to its module and
    /// computed when it is first used, where a constant of the program's is the module's initializer's to compute.
    fn is_closed_term(&self, f: &Name) -> bool {
        aot::named_as_closed_term(f)
    }

    /// spec 015 FR82: where the declarations of module `m` start in its source; none for an
    /// environment that reads no modules.
    fn places(&self, m: &Name) -> Result<crate::init_order::Places, String> {
        let _ = m;
        Ok(Default::default())
    }
}

/// The most functions compiled in one batch ([`compile_hot`]).
const HOT_BATCH_MAX: usize = 4096;

/// spec 015 FR15: the C functions just-in-time and object code imports by name — resolved with
/// `dlsym` when a batch is compiled (Cranelift's symbol lookup), and dynamic relocations of a
/// shim — besides the declarations its IR calls (their own symbols, looked up
/// as the IR names them): the runtime's slow paths and allocators, the inline primitives'
/// big-number fallbacks, the module-initialization entry points, and slean-ir's own exports. Every
/// binary running compiled code must export each one; `cargo xtask byname-check` lists them (spec
/// 040 FR37).
pub const JIT_RUNTIME_IMPORTS: &[&str] = &[
    "lean_alloc_object",
    "lean_alloc_small_object_core",
    "lean_apply_n",
    "lean_array_get_panic",
    "lean_array_set_panic",
    "lean_big_int64_to_int",
    "lean_big_usize_to_nat",
    "lean_byte_array_push",
    "lean_copy_expand_array_nonlinear",
    "lean_copy_sarray",
    "lean_cstr_to_nat",
    "lean_dec_ref_cold",
    "lean_float32_once_cold",
    "lean_float_once_cold",
    "lean_free_object",
    "lean_inc_heartbeat",
    "lean_initialize",
    "lean_initialize_runtime_module",
    "lean_int_big_add",
    "lean_int_big_eq",
    "lean_int_big_le",
    "lean_int_big_lt",
    "lean_int_big_mul",
    "lean_int_big_neg",
    "lean_int_big_sub",
    "lean_internal_panic",
    "lean_mark_persistent",
    "lean_mk_string_unchecked",
    "lean_nat_big_add",
    "lean_nat_big_div",
    "lean_nat_big_eq",
    "lean_nat_big_le",
    "lean_nat_big_lt",
    "lean_nat_big_mod",
    "lean_nat_big_mul",
    "lean_nat_big_sub",
    "lean_nat_overflow_mul",
    "lean_obj_once_cold",
    "lean_sarray_ensure_capacity",
    "lean_string_eq_cold",
    "lean_string_utf8_get_fast_cold",
    "lean_string_utf8_next_fast_cold",
    "lean_uint16_of_big_nat",
    "lean_uint16_once_cold",
    "lean_uint32_of_big_nat",
    "lean_uint32_once_cold",
    "lean_uint64_of_big_nat",
    "lean_uint64_once_cold",
    "lean_uint8_of_big_nat",
    "lean_uint8_once_cold",
    "lean_usize_once_cold",
    "slean_ir_add_heartbeats",
    "slean_ir_rt_stack_escape",
];

/// The functions that batches of hot code compile now, on any thread: a batch leaves out those
/// another batch holds (calling them through their entry slots, patched once they are compiled),
/// so that threads running the same code never compile a function twice (spec 015 FR10).
fn claimed() -> &'static slean_base::sync::Mutex<crate::code::FxSet<FnId>> {
    static C: slean_base::sync::OnceLock<slean_base::sync::Mutex<crate::code::FxSet<FnId>>> =
        slean_base::sync::OnceLock::new();
    C.get_or_init(Default::default)
}

/// A batch's hold on the functions it compiles ([`claimed`]), released when it is done.
struct Claims(Vec<FnId>);

impl Claims {
    /// Holds all of `fs` for this batch, unless another batch holds one of them.
    fn take(&mut self, fs: &[FnId]) -> bool {
        let mut c = claimed().lock().unwrap();
        if fs.iter().any(|f| c.contains(f)) {
            return false;
        }
        c.extend(fs.iter().copied());
        self.0.extend_from_slice(fs);
        true
    }
}

impl Drop for Claims {
    fn drop(&mut self) {
        let mut c = claimed().lock().unwrap();
        for f in &self.0 {
            c.remove(f);
        }
    }
}

/// The native entry of a function that compiled code calls while it still runs in the
/// interpreter: 0 until the function is compiled in turn, then its native code (its C signature).
/// Compiled callers read it at each call (spec 015 FR10).
struct EntrySlot {
    /// The code whose entry this is, kept alive so that no other code takes its address (the
    /// slots' key).
    _code: Arc<crate::code::Code>,
    /// The first environment that compiled the code, or code that calls it ([`entry_slot`]).
    env: rt::HandleEnv,
    addr: std::sync::atomic::AtomicUsize,
}

impl EntrySlot {
    /// The address of the entry, which compiled code reads: the slot's own, and so its code's.
    fn key(&'static self) -> usize {
        self.addr.as_ptr() as usize
    }
}

/// The entry slots, by the address of their code; never freed (compiled code refers to them).
fn entry_slots() -> &'static slean_base::sync::Mutex<crate::code::FxMap<usize, &'static EntrySlot>>
{
    static S: slean_base::sync::OnceLock<
        slean_base::sync::Mutex<crate::code::FxMap<usize, &'static EntrySlot>>,
    > = slean_base::sync::OnceLock::new();
    S.get_or_init(Default::default)
}

/// The entry slot of `code`, for code that `env` compiles: it holds the native code of `code` once that is compiled.
///
/// spec 015 FR75: compiled code of a function of the file is one, whoever runs it, and means by the names in its body what
/// the first environment does that compiled it or a caller of it. For one that means something else by one of them
/// there is no slot: it neither compiles the function nor calls the compiled code, but the interpreter.
fn entry_slot(
    code: &Arc<crate::code::Code>,
    env: &rt::HandleEnv,
    agreed: &mut interp::Agreed,
) -> Option<&'static EntrySlot> {
    let slot: &'static EntrySlot = {
        let mut slots = entry_slots().lock().unwrap();
        slots.entry(Arc::as_ptr(code) as usize).or_insert_with(|| {
            Box::leak(Box::new(EntrySlot {
                _code: code.clone(),
                env: env.clone(),
                addr: std::sync::atomic::AtomicUsize::new(0),
            }))
        })
    };
    let mut agrees = || Some(agreed.on(&*env.own()?, &*slot.env.own()?, code));
    (!code.is_the_files() || agrees() == Some(true)).then_some(slot)
}

/// A function compiled just in time, and the environment its code calls back into ([`rt::Handle`]).
type Compiled = (Arc<crate::code::Code>, rt::HandleEnv);

/// The functions compiled just in time, by each entry their code has had ([`note_compiled`]): the code stays
/// in memory as long as the process does.
fn compiled() -> &'static slean_base::sync::RwLock<crate::code::FxMap<usize, Compiled>> {
    static C: slean_base::sync::OnceLock<
        slean_base::sync::RwLock<crate::code::FxMap<usize, Compiled>>,
    > = slean_base::sync::OnceLock::new();
    C.get_or_init(Default::default)
}

/// The function whose code, compiled just in time, starts at `addr`, and the environment that compiled it,
/// while that lives.
pub(crate) fn compiled_at(addr: usize) -> Option<(Arc<crate::code::Code>, Option<Arc<SharedEnv>>)> {
    let compiled = compiled().read().unwrap();
    let (code, env) = compiled.get(&addr)?;
    Some((code.clone(), env.own()))
}

/// Notes that `addr` is the entry of `code`, compiled by `jit` ([`compiled_at`]).
fn note_compiled(jit: &Jit, code: &Arc<crate::code::Code>, addr: usize) {
    if let Backend::Jit { handle, .. } = &jit.backend {
        // SAFETY: the handle that the code refers to, alive as long as the code.
        let env = unsafe { (**handle).env.clone() };
        let of = (code.clone(), env);
        compiled().write().unwrap().insert(addr, of);
    }
}

/// Makes `addr`, the native code that `jit` just compiled for `code` (before or after its [`Code::jit`] is set), the entry
/// that compiled callers call, where it is `code`'s ([`entry_slot`]): the slot.
///
/// [`Code::jit`]: crate::code::Code::jit
fn publish(jit: &Jit, code: &Arc<crate::code::Code>, addr: usize) -> Option<&'static EntrySlot> {
    let slot = jit.entry_slot(code)?;
    note_compiled(jit, code, addr);
    slot.addr.store(addr, std::sync::atomic::Ordering::Release);
    Some(slot)
}

/// Compiles `code`, which ran often in the interpreter (the JIT, on unless `SLEAN_JIT=0`), and,
/// transitively, the functions it calls that the interpreter ran (no native code, not compiled
/// yet), with the boxed versions the interpreter calls, into one module; sets their
/// [`Code::jit`](crate::code::Code::jit). A callee the interpreter never ran is not compiled with
/// them: compiled code calls it through its entry slot, in the interpreter until it is compiled
/// in turn (spec 015 FR10). The code is never compiled twice, even on failure.
/// `SLEAN_LOG=jit` reports each batch on stderr, `SLEAN_LOG=jit=<file>` appends it to a file (spec
/// 007 FR4).
pub fn compile_hot(
    env: Arc<dyn JitEnv>,
    code: &crate::code::Code,
    known: &crate::interp::KnownCodes,
) {
    let start = std::time::Instant::now();
    let r = hot_batch(&env, code, known);
    // Its declaration not given now (the module being elaborated, spec 015 FR10): counted
    // again from zero, compiled once the environment gives it.
    if matches!(r, Ok(None)) {
        code.calls.store(0, std::sync::atomic::Ordering::Relaxed);
        return;
    }
    let ms = start.elapsed().as_secs_f64() * 1e3;
    let line = match &r {
        Ok(Some((n, size))) => format!(
            "slean-ir jit: {} ({ms:.2} ms, {size} instructions, {n} functions)",
            code.name
        ),
        Ok(None) => unreachable!(),
        Err(e) => format!("slean-ir jit: {}: {e}", code.name),
    };
    jit_log(&line);
    let _ = code.jit.set(None);
}

/// Reports a compilation where `SLEAN_LOG=jit` says (stderr, or a file: spec 007 FR4), a log
/// outside the program's output, to check that compilation happened.
fn jit_log(line: &str) {
    if let Some(t) = slean_base::log("jit") {
        t.write(&format!("{line}\n"));
    }
}

/// The number of IR instructions of `b`, nested bodies included.
fn ir_size(b: &FnBody) -> usize {
    let mut n = b.instrs.len() + 1;
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, v) = i {
            n += ir_size(v);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        n += alts.iter().map(|a| ir_size(a.body())).sum::<usize>();
    }
    n
}

/// spec 015 FR79: whether running `f` is an error: an extern that nothing runs for, or no function at all (spec 015
/// FR77: a name in a precompiled library that nothing says whose it is).
fn runs_nothing(env: &dyn JitEnv, f: &Name) -> bool {
    env.why_missing(intern(f)).is_some()
        || env
            .signature(f)
            .filter(|d| d.ext().is_some())
            .is_some_and(|d| {
                let code = env.given(f);
                code.is_some_and(|code| native::runs_nothing(env, &d, &code))
            })
}

/// Compiles the batch of [`compile_hot`]: the number of functions compiled and their IR size, or
/// `None` when the environment does not give the declaration of `code` now.
fn hot_batch(
    env: &Arc<dyn JitEnv>,
    code: &crate::code::Code,
    known: &crate::interp::KnownCodes,
) -> Result<Option<(usize, usize)>, String> {
    let mut names: Vec<Name> = Vec::new();
    let mut size = 0;
    let mut seen = crate::code::FxSet::default();
    let mut claims = Claims(Vec::new());
    let mut in_batch = crate::code::FxSet::default();
    // Each name, and the id its caller's body has for it.
    let mut work = vec![(code.name.clone(), code.id)];
    let shared: Arc<SharedEnv> = env.clone();
    let own = interp::kept_env(&shared, code.id, code);
    let own = rt::HandleEnv::of(own);
    let mut agreed = interp::Agreed::default();
    while let Some((n, used)) = work.pop() {
        if names.len() >= HOT_BATCH_MAX || !seen.insert(n.clone()) {
            continue;
        }
        // Only functions the interpreter resolved (spec 015 FR10): one it never resolved is
        // reached through the interpreter, so that no lookup here waits for environment state
        // the running code has yet to produce. A callee it never ran (resolved for a closure,
        // say) is reached through its entry slot.
        let id = intern(&n);
        let mut scope = code.scope;
        if id != code.id {
            let Some((c, native)) = known.get(&used) else {
                continue;
            };
            scope = c.scope;
            // Native code already (Lean's libraries, a plugin's): called directly.
            if *native || c.calls.load(std::sync::atomic::Ordering::Relaxed) == 0 {
                continue;
            }
            if c.jit.get().is_some() {
                continue;
            }
        }
        let Some(d) = env.body(&n) else {
            if id == code.id {
                return Ok(None);
            }
            continue;
        };
        let Decl::Fdecl { params, body, .. } = &*d else {
            continue;
        };
        if params.is_empty() {
            continue;
        }
        // Left to the interpreter where compiled code of it means something else ([`entry_slot`]).
        let its = match known.get(&used) {
            Some((c, _)) if id != code.id => Some(c.clone()),
            _ => env.given(&n),
        };
        if its.is_none_or(|c| entry_slot(&c, &own, &mut agreed).is_none()) {
            if id == code.id {
                return Ok(None);
            }
            continue;
        }
        // spec 015 FR74, FR78: `d` is another function of the name (every other one of the batch is
        // what its caller's body means: `compiles`).
        if id == code.id && !env.gives(code.scope, &n) {
            return Err("its name is another module's here".into());
        }
        // spec 015 FR74, FR78: left to the interpreter, which tells the library's function from
        // another of its name.
        if !env.compiles(&d) {
            if id == code.id {
                return Err("a name in its body is another module's here".into());
            }
            continue;
        }
        // spec 015 FR79: evaluating an extern without native code is an error, which goes back
        // through the interpreter's frames to its handler and cannot through compiled ones.
        let mut called = Vec::new();
        body.callees(&mut called);
        if let Some(f) = called.iter().find(|f| runs_nothing(&**env, f)) {
            if id == code.id {
                return Err(format!("{f} has no native code"));
            }
            continue;
        }
        // Its boxed wrapper, which the interpreter's calls of native code enter (all arguments
        // boxed), compiled with it whatever the walk saw of it: declared with it, so looked up
        // safely once it is.
        let b = n.str("_boxed");
        let bid = intern(&b);
        let with_boxed = !in_batch.contains(&bid) && boxed_version(&**env, &n).is_some();
        // Compiled by another batch now (or its boxed wrapper): left to it (the root too,
        // counted again from zero).
        let ids: &[FnId] = if with_boxed { &[id, bid] } else { &[id] };
        if !claims.take(ids) {
            if id == code.id {
                return Ok(None);
            }
            continue;
        }
        // Compiled by a batch that finished since it was looked at.
        if id != code.id && known.get(&used).is_some_and(|(c, _)| c.jit.get().is_some()) {
            continue;
        }
        names.push(n.clone());
        in_batch.insert(id);
        size += ir_size(body);
        if with_boxed {
            seen.insert(b.clone());
            names.push(b);
            in_batch.insert(bid);
        }
        let mut callees = Vec::new();
        body.callees(&mut callees);
        work.extend(callees.into_iter().map(|n| {
            let used = intern_in(scope, &n);
            (n, used)
        }));
    }
    if names.is_empty() {
        return Ok(Some((0, 0)));
    }
    let quick = tier2_runs() > 0;
    let compiled = compile_batch(env, &names, size, quick);
    let (jit, compiled) = match compiled {
        Ok(x) => x,
        Err(e) => {
            // Not again for any of them.
            for n in &names {
                if let Some(c) = env.code(intern(n)) {
                    let _ = c.jit.set(None);
                }
            }
            return Err(e);
        }
    };
    let addr: FxMap<Name, usize> = compiled.into_iter().collect();
    // Every entry slot first: quick code calls its own batch through them, and none of it runs
    // before its `Code::jit` is set below.
    let mut published = Vec::new();
    for n in &names {
        if let (Some(&unboxed), Some(c)) = (addr.get(n), env.code(intern(n)))
            && let Some(slot) = publish(&jit, &c, unboxed)
        {
            published.push((n, c, unboxed, slot.key()));
        }
    }
    // Functions compiled, a function and its boxed version counting once.
    let mut n_compiled = 0;
    for &(n, ref c, unboxed, _) in &published {
        if !is_boxed_name(n) || !addr.contains_key(&n.prefix()) {
            n_compiled += 1;
        }
        // (a boxed wrapper's own entry takes and returns objects: the interpreter runs it so, for
        // stub closures, which run the boxed version of a function)
        let boxed = boxed_version(&**env, n).and_then(|b| addr.get(&b).copied());
        let _ = c.jit.set(Some(crate::code::JitCode { unboxed, boxed }));
    }
    if quick {
        let batch = Arc::new(QuickBatch {
            env: BatchEnv::of(&env),
            names: names.clone(),
            size,
            started: std::sync::atomic::AtomicBool::new(false),
        });
        let mut batches = quick_batches().lock().unwrap();
        for (.., slot) in &published {
            batches.insert(*slot, batch.clone());
        }
    }
    keep(jit);
    Ok(Some((n_compiled, size)))
}

/// Keeps `jit`, and so the code it compiled, as long as the process.
fn keep(jit: Jit) {
    // Only the code and its handle: the compiler's environment is not kept (spec 044 OQ2: in a
    // process running sessions it is a session's, which ends).
    static LIVE: slean_base::sync::Mutex<Vec<Backend>> = slean_base::sync::Mutex::new(Vec::new());
    LIVE.lock().unwrap().push(jit.backend);
}

/// Whether this process has the C function `sym`: `lean.h`'s inline one as compiled code writes it, or one
/// slean's own program or a loaded library defines.
pub fn has_c_function(sym: &str) -> bool {
    ops::has_inline(sym) || !abi::lookup_native(sym).is_null()
}

/// The boxed version of `extern` declaration `code` (`X._boxed`, which Lean's `ExplicitBoxing`
/// adds for every extern), compiled just in time and not registered: what the interpreter calls
/// for an extern this process has neither a boxed wrapper nor an own symbol of (the all-Rust
/// binary links no compiled Init or Std, spec 002 FR30). Its call of the extern goes to the C
/// function as Lean's C backend calls it (`emitSimpleExternalCall`: the irrelevant parameters
/// dropped, scalars passed and returned unboxed), or to its `lean.h` lowering ([`Jit::callee`]),
/// so it never calls itself. `None` for an extern without a C function this process has, or
/// without a boxed version.
pub fn compile_extern_boxed(env: Arc<dyn JitEnv>, code: &crate::code::Code) -> Option<usize> {
    // spec 015 FR78: what is compiled is the function this environment gives the name, `code` itself.
    if code.scope != Scope::Env && !env.gives(code.scope, &code.name) {
        return None;
    }
    native::c_function(&env.signature(&code.name)?, code.scope)?;
    let b = boxed_version(&*env, &code.name)?;
    let compiled = slean_base::panic::catching(|| {
        let interp_env: Arc<SharedEnv> = env.clone();
        let interp_env = interp::kept_env(&interp_env, code.id, code);
        Jit::new_tier(env.clone(), interp_env, false).and_then(|mut jit| {
            let addr = jit.compile_one_unregistered(&b)?;
            Ok((jit, addr))
        })
    });
    match compiled {
        Ok(Ok((jit, addr))) => {
            // spec 015 FR86: what a closure over it stands for
            if let Some(boxed) = env.code_boxed(code.id) {
                note_compiled(&jit, &boxed, addr);
            }
            keep(jit);
            Some(addr)
        }
        Ok(Err(e)) => {
            jit_log(&format!("slean-ir jit: {b}: {e}"));
            None
        }
        Err(_) => {
            jit_log(&format!("slean-ir jit: {b}: the compiler panicked"));
            None
        }
    }
}

/// A batch compiled with the quick register allocator (spec 015 FR12's first tier): what
/// compiling it again thoroughly needs.
struct QuickBatch {
    env: BatchEnv,
    names: Vec<Name>,
    size: usize,
    /// Whether it is being or was compiled again (once, by the first of its functions to get hot).
    started: std::sync::atomic::AtomicBool,
}

/// The environment a quick batch was compiled in, to compile it again: held outside sessions; in
/// a process running sessions only referenced (spec 044 OQ2: the batch lives as long as the
/// process and keeps no session's environment alive), the batch left as it is once that session
/// ended.
enum BatchEnv {
    Held(Arc<dyn JitEnv>),
    Referenced(std::sync::Weak<dyn JitEnv>),
}

impl BatchEnv {
    fn of(env: &Arc<dyn JitEnv>) -> BatchEnv {
        if abi::session_hooks().is_some() {
            BatchEnv::Referenced(Arc::downgrade(env))
        } else {
            BatchEnv::Held(env.clone())
        }
    }

    fn get(&self) -> Option<Arc<dyn JitEnv>> {
        match self {
            BatchEnv::Held(env) => Some(env.clone()),
            BatchEnv::Referenced(weak) => weak.upgrade(),
        }
    }
}

/// The batches compiled quickly, by the entry slot ([`EntrySlot::key`]) of each of their
/// functions: a function's name alone would answer another version of its module, or of one it
/// imports, with this one's batch (spec 015 FR73).
fn quick_batches() -> &'static slean_base::sync::Mutex<crate::code::FxMap<usize, Arc<QuickBatch>>> {
    static B: slean_base::sync::OnceLock<
        slean_base::sync::Mutex<crate::code::FxMap<usize, Arc<QuickBatch>>>,
    > = slean_base::sync::OnceLock::new();
    B.get_or_init(Default::default)
}

/// spec 015 FR12: compiles the batch of `f`, whose entry slot is `slot` and which ran
/// [`tier2_runs`] times in code compiled quickly, again with the thorough register allocator, once;
/// its functions' callers use the new code from then on (their entry slots, and
/// [`Code::jit_code`](crate::code::Code::jit_code) for interpreters resolving them), while running
/// frames finish in the old (kept, like all compiled code). A failure leaves the quick code in
/// place. Logged as `tier 2: <f> (...)` like [`compile_hot`]'s batches. Returns whether `f` has its
/// thorough code now.
fn tier_up(slot: usize, f: FnId) -> bool {
    let Some(batch) = quick_batches().lock().unwrap().get(&slot).cloned() else {
        return false;
    };
    let Some(env) = batch.env.get() else {
        return false;
    };
    let thorough = || env.code(f).is_some_and(|c| c.tier2.get().is_some());
    if batch
        .started
        .swap(true, std::sync::atomic::Ordering::AcqRel)
    {
        return thorough();
    }
    let start = std::time::Instant::now();
    let env = &env;
    let r = compile_batch(env, &batch.names, batch.size, false);
    let line = match r {
        Ok((jit, compiled)) => {
            let addr: FxMap<Name, usize> = compiled.into_iter().collect();
            for n in &batch.names {
                let (Some(&unboxed), Some(c)) = (addr.get(n), env.code(intern(n))) else {
                    continue;
                };
                let boxed = boxed_version(&**env, n).and_then(|b| addr.get(&b).copied());
                if publish(&jit, &c, unboxed).is_some() {
                    let _ = c.tier2.set(crate::code::JitCode { unboxed, boxed });
                }
            }
            keep(jit);
            format!(
                "slean-ir jit: tier 2: {} ({:.2} ms, {} functions)",
                name_of(f),
                start.elapsed().as_secs_f64() * 1e3,
                addr.len()
            )
        }
        Err(e) => format!("slean-ir jit: tier 2: {}: {e}", name_of(f)),
    };
    jit_log(&line);
    thorough()
}

/// Runtime entry points of compiled code that slean-ir implements.
mod rt {
    use super::*;

    /// The interpreter environment of the code compiled by a [`Jit`](super::Jit), and the values
    /// of the constants that code loaded (persistent).
    pub struct Handle {
        pub env: HandleEnv,
        /// That environment's address ([`Env::identity`]).
        pub compiler: usize,
        /// The loaded library whose code it is ([`Env::library`]), 0 for none: its calls back run on
        /// the library's own interpreter (spec 015 FR77).
        pub library: u32,
        pub consts: slean_base::sync::RwLock<crate::code::FxMap<u32, u64>>,
    }

    /// The environment the code was compiled in: held outside sessions; in a session only
    /// referenced (spec 044 OQ1, OQ2): the code lives as long as the process and runs in every
    /// session, so it keeps no session's environment alive, which that session does itself until it
    /// ends ([`interp::kept_env`]).
    #[derive(Clone)]
    pub enum HandleEnv {
        Held(Arc<SharedEnv>),
        Referenced(std::sync::Weak<SharedEnv>),
    }

    impl HandleEnv {
        /// The handle's environment for `env`, compiled code's in this process ([`interp::kept_env`]).
        pub fn of(env: Arc<SharedEnv>) -> HandleEnv {
            if abi::session_id() != 0 {
                HandleEnv::Referenced(Arc::downgrade(&env))
            } else {
                HandleEnv::Held(env)
            }
        }

        /// The environment, while it lives.
        pub fn own(&self) -> Option<Arc<SharedEnv>> {
            match self {
                HandleEnv::Held(env) => Some(env.clone()),
                HandleEnv::Referenced(weak) => weak.upgrade(),
            }
        }
    }

    /// The environment compiled code's call back starts from, when no interpreter is active on the
    /// thread, if any: the code's own, else (code every session runs) the bound session's, the one
    /// it was compiled in while that lives, or the one a session recorded last.
    unsafe fn env_of(h: *const Handle) -> Option<Arc<SharedEnv>> {
        // SAFETY: `h` is the handle compiled code was built with, alive as long as that code.
        match unsafe { &(*h).env } {
            HandleEnv::Held(env) => Some(env.clone()),
            HandleEnv::Referenced(weak) => interp::session_env()
                .or_else(|| weak.upgrade())
                .or_else(interp::any_session_env),
        }
    }

    /// The environment the code with handle `h` was compiled in ([`interp::kept_env`]), while it
    /// lives.
    unsafe fn own_env(h: *const Handle) -> Option<Arc<SharedEnv>> {
        // SAFETY: as `env_of`'s.
        unsafe { &(*h).env }.own()
    }

    /// spec 044 FR27, FR33, spec 015 FR75: `run` on an interpreter whose environment gives the
    /// declaration `d` that the compiled code with handle `h` names
    /// ([`interp::with_interpreter_giving`]). The environment a session recorded last is another
    /// module's, whose imports may lack the declaration (`Real.termπ._closed_2`, read by a
    /// notation's compiled parser): its interpreter raised, which no release build can unwind through
    /// compiled code, and the process ended with every session it ran.
    unsafe fn with_interpreter_for<R>(
        h: *const Handle,
        d: &Named,
        run: impl FnOnce(&interp::Interp) -> R,
    ) -> R {
        // SAFETY: `h` is the handle compiled code was built with, alive as long as that code.
        let library = unsafe { (*h).library };
        if library != 0 {
            return interp::with_library(library, run);
        }
        // SAFETY: as above.
        let (own, start) = unsafe { (|| own_env(h), || env_of(h)) };
        interp::with_interpreter_giving(d, "compiled code's call back", own, start, run)
    }

    /// Calls `d`, which has no native code, with its arguments as slot values.
    pub unsafe extern "C-unwind" fn call(
        h: *const Handle,
        d: *const Named,
        args: *const u64,
    ) -> u64 {
        // SAFETY: called by compiled code with its handle, a declaration it names (never freed) and
        // that declaration's `arity` slot values.
        unsafe {
            let d = &*d;
            with_interpreter_for(h, d, |i| {
                let n = i.arity(d.f);
                i.call_values(d.f, std::slice::from_raw_parts(args, n))
            })
        }
    }

    /// The value of the nullary function `d`, which has no native code (borrowed, as the
    /// interpreter's constants are: IR increments a constant before any owned use), also stored
    /// into the calling code's `cell` (`[initialized, value]`). The handle's cache holds a
    /// reference of its own, so the value outlives the interpreter that computed it, and the value
    /// is marked multi-threaded, since compiled code on any thread reads it through `cell`. It is
    /// not marked persistent: that would wait for every task the value holds (`lean_task_get`),
    /// a deadlock when one is still pending.
    pub unsafe extern "C-unwind" fn load(h: *const Handle, d: *const Named, cell: *mut u64) -> u64 {
        // SAFETY: called by compiled code with its handle, a constant it names (never freed) and
        // that constant's two-word cell (aligned for atomic access); the cached value holds a
        // reference of its own.
        unsafe {
            let d = &*d;
            let f = d.f;
            let cached = (*h).consts.read().unwrap().get(&f).copied();
            let v = match cached {
                Some(v) => v,
                None => {
                    let v = with_interpreter_for(h, d, |i| {
                        let v = i.load_const(f);
                        if i.returns_obj(f) && !abi::lean_is_scalar(v as Obj) {
                            abi::lean_inc(v as Obj);
                            abi::lean_mark_mt(v as Obj);
                        }
                        v
                    });
                    (*h).consts.write().unwrap().insert(f, v);
                    v
                }
            };
            use std::sync::atomic::{AtomicU64, Ordering};
            (*(cell.add(1) as *const AtomicU64)).store(v, Ordering::Release);
            (*(cell as *const AtomicU64)).store(1, Ordering::Release);
            v
        }
    }

    /// The value of the nullary function `d`, which has no native code, for the bound session
    /// (spec 044 OQ1: in a process running sessions, where compiled code reads its constants
    /// through this rather than through a cell of its own): computed by the interpreter the first
    /// time each session reads it ([`interp::session_constant`]), borrowed as [`load`]'s, marked
    /// multi-threaded, and held by the session, which releases it when it ends.
    pub unsafe extern "C-unwind" fn session_load(h: *const Handle, d: *const Named) -> u64 {
        // SAFETY: called by compiled code with its handle and a constant it names (never freed).
        unsafe {
            if (*h).library != 0 {
                return interp::with_library((*h).library, |i| i.load_const((*d).f));
            }
            let site = "a session's constant read by compiled code";
            interp::session_constant(&*d, (*h).compiler, site, || own_env(h), || env_of(h))
        }
    }

    /// A partial application of `d`, which has no native code, to `n` (owned) arguments.
    pub unsafe extern "C-unwind" fn pap(
        h: *const Handle,
        d: *const Named,
        args: *mut Obj,
        n: u32,
    ) -> Obj {
        // SAFETY: called by compiled code with its handle, a declaration it names (never freed) and
        // `n` owned arguments.
        unsafe {
            let d = &*d;
            with_interpreter_for(h, d, |i| {
                i.pap(d.f, std::slice::from_raw_parts_mut(args, n as usize))
            })
        }
    }

    pub unsafe extern "C-unwind" fn unreachable() -> ! {
        interp::throw("unreachable code")
    }

    pub unsafe extern "C-unwind" fn incomplete_case() -> ! {
        interp::throw("incomplete case")
    }

    /// Raises the interpreter error `msg` (`len` bytes of UTF-8).
    pub unsafe extern "C-unwind" fn throw(msg: *const u8, len: usize) -> ! {
        // SAFETY: the caller's bytes.
        unsafe { interp::slean_ir_throw(msg, len) }
    }

    /// Compiles the batch of `f`, which ran often in code compiled quickly, again thoroughly (spec
    /// 015 FR12), once; 1 if `f` has its thorough code now.
    pub extern "C-unwind" fn tier_up(slot: u64, f: u32) -> u32 {
        u32::from(super::tier_up(slot as usize, f))
    }

    /// Symbol names and addresses of the entry points.
    pub fn symbols() -> Vec<(&'static str, *const u8)> {
        vec![
            ("slean_ir_rt_call", call as *const u8),
            ("slean_ir_rt_load", load as *const u8),
            ("slean_ir_rt_session_load", session_load as *const u8),
            ("slean_ir_rt_pap", pap as *const u8),
            ("slean_ir_rt_unreachable", unreachable as *const u8),
            ("slean_ir_rt_incomplete_case", incomplete_case as *const u8),
            ("slean_ir_rt_throw", throw as *const u8),
            ("slean_ir_rt_tier_up", tier_up as *const u8),
            (
                "slean_ir_rt_field_read",
                crate::field_reads::tell as *const u8,
            ),
        ]
    }
}

/// spec 046 FR12: the most range checks a case's dispatch chains; more runs of tags make a
/// `Switch` (a table, or a search tree).
const MAX_RANGE_CHECKS: usize = 3;

/// The runs of a case's tags going to one block, in tag order: each run's last tag and its block,
/// the tags no alternative names going to `otherwise`, the last run taking every tag after it.
fn tag_runs<'a>(
    entries: impl IntoIterator<Item = (&'a u128, &'a ir::Block)>,
    otherwise: ir::Block,
) -> Vec<(u128, ir::Block)> {
    let mut keys: Vec<(u128, ir::Block)> = entries.into_iter().map(|(&k, &b)| (k, b)).collect();
    keys.sort_by_key(|&(k, _)| k);
    let mut runs: Vec<(u128, ir::Block)> = Vec::new();
    let push = |runs: &mut Vec<(u128, ir::Block)>, last: u128, blk: ir::Block| match runs.last_mut()
    {
        Some((l, b)) if *b == blk => *l = last,
        _ => runs.push((last, blk)),
    };
    let mut next = 0u128;
    for (k, b) in keys {
        if k > next {
            push(&mut runs, k - 1, otherwise);
        }
        push(&mut runs, k, b);
        next = k + 1;
    }
    push(&mut runs, u128::MAX, otherwise);
    runs
}

/// The Cranelift type of a value of IR type `t`.
fn cl_ty(t: &IrType) -> ir::Type {
    match t {
        IrType::Float => types::F64,
        IrType::Float32 => types::F32,
        IrType::UInt8 => types::I8,
        IrType::UInt16 => types::I16,
        IrType::UInt32 => types::I32,
        IrType::UInt64 | IrType::USize => types::I64,
        _ => types::I64,
    }
}

/// The ABI parameter or result for a value of IR type `t`. C compilers expect the caller to
/// extend 8- and 16-bit integers to 32 bits (clang relies on it), and Lean's are unsigned.
fn abi_param(t: &IrType) -> AbiParam {
    let ty = cl_ty(t);
    if ty == types::I8 || ty == types::I16 {
        AbiParam::new(ty).uext()
    } else {
        AbiParam::new(ty)
    }
}

/// The entry of an `extern` declaration for the C backend (`getExternEntryFor _ `c`: the first
/// entry for `c` or for all backends).
pub fn c_extern_entry(ext: &[ExternEntry]) -> Option<&ExternEntry> {
    ext.iter().find(|e| match e {
        ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _) => {
            let s = b.to_string();
            s == "c" || s == "all"
        }
        ExternEntry::Opaque => false,
    })
}

fn is_boxed_name(n: &Name) -> bool {
    n.last_str() == Some("_boxed")
}

/// spec 015 FR10: the boxed version of the function `f`, by its name, where Lean's compiler makes one and `env` still has
/// it under that name ([`boxes`]). Only its code is entered in the place of `f`'s.
fn boxed_version(env: &dyn JitEnv, f: &Name) -> Option<Name> {
    let d = env.body(f)?;
    if !has_boxed_version(d.params(), d.result_type(), d.ext()) {
        return None;
    }
    let b = f.str("_boxed");
    let version = env.body(&b)?;
    boxes(&version, &d).then_some(b)
}

/// Whether the function `b` is what `ExplicitBoxing.mkBoxedVersion` makes of the function `g`: it takes objects that it
/// owns, as the interpreter gives them to it (compiled code hasn't got a `void` parameter), calls `g` with them, each
/// unboxed where `g` takes a scalar, and returns what that returns, boxed where it is one. (The counts are its
/// compiler's, and balance.) Its name says nothing: a program may declare a function `g._boxed` too, in the place of the
/// one that Lean's compiler made.
fn boxes(b: &Decl, g: &Decl) -> bool {
    let Decl::Fdecl { params, body, .. } = b else {
        return false;
    };
    let is_object = |t: &IrType| !t.is_scalar();
    let owned = |p: &Param| is_object(&p.ty) && !matches!(p.ty, IrType::Void) && !p.borrow;
    let takes = params.len() == g.params().len() && params.iter().all(owned);
    if !takes || !is_object(b.result_type()) {
        return false;
    }
    // The parameters unboxed, by their variables, with the type; and what `g` returned, once it is an object.
    let mut unboxed: FxMap<VarId, (VarId, &IrType)> = FxMap::default();
    let (mut called, mut result) = (None, None);
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, t, Expr::Unbox(p)) if called.is_none() => {
                unboxed.insert(*x, (*p, t));
            }
            Instr::Vdecl(x, t, Expr::Fap(f, args)) if called.is_none() && f == g.name() => {
                let mut each = params.iter().zip(g.params()).zip(args);
                let passes = each.all(|((p, of), a)| match a {
                    Arg::Var(a) if of.ty.is_scalar() => unboxed.get(a) == Some(&(p.x, &of.ty)),
                    Arg::Var(a) => *a == p.x,
                    Arg::Erased => matches!(of.ty, IrType::Erased | IrType::Void),
                });
                if !passes || args.len() != params.len() || t != g.result_type() {
                    return false;
                }
                called = Some(*x);
                result = called.filter(|_| is_object(t));
            }
            Instr::Vdecl(x, _, Expr::Box(t, r)) if called == Some(*r) && result.is_none() => {
                if t != g.result_type() {
                    return false;
                }
                result = Some(*x);
            }
            Instr::Inc { .. } | Instr::Dec { .. } => {}
            _ => return false,
        }
    }
    matches!(body.term, Terminal::Ret(Arg::Var(x)) if result == Some(x))
}

#[cfg(test)]
mod boxes_tests {
    use super::*;

    /// spec 015 FR10: every function `f._boxed` of `Init`, as stock Lean compiled it, is the boxed version of the `f`
    /// beside it, and of no other function; and the functions that have one are those that [`has_boxed_version`] says.
    #[test]
    fn leans_boxed_versions_are_their_functions() {
        // (some functions' bodies are deep)
        let checks = std::thread::Builder::new().stack_size(1 << 30);
        let checked = checks.spawn(check_the_library).unwrap().join().unwrap();
        assert!(checked > 5_000, "{checked}");
    }

    fn check_the_library() -> usize {
        let stock = slean_base::toolchain::Toolchain::loaded().expect("stock Lean's toolchain");
        let (mut dirs, mut checked) = (vec![stock.lib_dir().join("Init")], 0);
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else if path.extension().is_some_and(|e| e == "ir") {
                    checked += check(&crate::load::read_ir_file(&path).unwrap().decls);
                }
            }
        }
        checked
    }

    /// The functions with a boxed version among the declarations `decls` of a module, all checked.
    fn check(decls: &[Decl]) -> usize {
        let by_name = decls.iter().map(|d| (d.name().clone(), d));
        let by_name: FxMap<Name, &Decl> = by_name.collect();
        let boxed = decls.iter().filter(|d| is_boxed_name(d.name()));
        let pairs = boxed.filter_map(|b| Some((b, *by_name.get(&b.name().prefix())?)));
        let pairs: Vec<(&Decl, &Decl)> = pairs.collect();
        for (i, (b, g)) in pairs.iter().enumerate() {
            assert!(boxes(b, g), "{}", b.name());
            let another = pairs[(i + 1) % pairs.len()].1;
            assert!(pairs.len() < 2 || !boxes(b, another), "{}", b.name());
        }
        // Lean makes one of these functions, and of no other.
        for d in decls.iter().filter(|d| !is_boxed_name(d.name())) {
            let has = by_name.contains_key(&d.name().str("_boxed"));
            let says = has_boxed_version(d.params(), d.result_type(), d.ext());
            assert_eq!(says, has, "{}", d.name());
        }
        pairs.len()
    }
}

/// The C parameters of a function: its parameters without `void` ones (and, for `extern`
/// functions, without erased ones).
fn c_params(ps: &[Param], extern_c: bool) -> Vec<&Param> {
    ps.iter()
        .filter(|p| !matches!(p.ty, IrType::Void))
        .filter(|p| !(extern_c && matches!(p.ty, IrType::Erased)))
        .collect()
}

/// Whether the code of the function `d` can be a closure's: `lean_apply_<n>` passes it an object for each parameter, which
/// it owns, and more than 16 of them as one array ([`takes_array`]). A boxed version's can, and that of a function that
/// needs none.
fn is_a_closures(d: &impl Callable) -> bool {
    let object = |t: &IrType| !t.is_scalar() && !matches!(t, IrType::Void);
    let owned = |p: &Param| object(&p.ty) && !p.borrow;
    let n = d.params().len();
    object(d.result_type())
        && d.params().iter().all(owned)
        && takes_array(d.name(), n) == (n > abi::LEAN_CLOSURE_MAX_ARGS)
}

/// Whether a function of this name and C parameters takes them as one `lean_object**` array.
pub(crate) fn takes_array(name: &Name, n: usize) -> bool {
    n > abi::LEAN_CLOSURE_MAX_ARGS && is_boxed_name(name)
}

/// How generated code calls a function.
#[derive(Clone)]
enum Callee {
    /// A function of this module or a native one, by symbol, with its declaration.
    Direct {
        func: FuncId,
        decl: Signature,
        extern_c: bool,
    },
    /// A native function reached through its boxed wrapper (`f._boxed`, every parameter an
    /// owned object), as the interpreter calls native code.
    Boxed { func: FuncId, decl: Signature },
    /// An `extern` whose C function `lean.h` defines inline, emitted inline ([`ops`]).
    Inline { cname: String, decl: Signature },
    /// A function only the interpreter can run.
    Interp(Signature),
    /// A function compiled just in time earlier, at this address (its C signature), or, when it may
    /// be compiled again (spec 015 FR12's two tiers), at the address its entry slot holds then;
    /// a function of the batch being compiled through its slot, or `direct` while the slot is
    /// still empty. A slot read as empty falls back to `addr` or `direct`: never a call of 0.
    Absolute {
        addr: usize,
        decl: Signature,
        slot: Option<usize>,
        direct: Option<FuncId>,
    },
    /// An `extern` without an implementation, in object code: a call raises the interpreter's
    /// error with this message (`slean_ir_throw`).
    Missing(String),
    /// A function no environment declares, in object code: a call or partial application raises
    /// the interpreter's error with this message (`get_decl` in `lookup_symbol`).
    Unknown(String),
    /// In a batch of hot code, a function the interpreter has not resolved: called through the
    /// interpreter, by id, without looking its declaration up (spec 015 FR10).
    Unresolved,
}

/// Where compiled code goes.
enum Backend {
    /// Into the running process.
    Jit {
        module: Box<JITModule>,
        handle: *const rt::Handle,
        /// Unwind information of functions not yet registered.
        #[cfg(not(windows))]
        unwind: Vec<(FuncId, cranelift_codegen::isa::unwind::systemv::UnwindInfo)>,
        #[cfg(windows)]
        unwind: Vec<(
            FuncId,
            usize,
            cranelift_codegen::isa::unwind::winx64::UnwindInfo,
        )>,
        /// spec 015 FR35 (`SLEAN_DEBUG=perf-map`): the functions defined whose perf map entries
        /// wait for their address: each one's code size and name.
        perf: Vec<(FuncId, usize, String)>,
    },
    /// Into an object file ([`aot`]).
    Aot(Box<aot::Unit>),
}

/// A compiler of IR declarations to native code, just in time ([`Jit::new`]) or ahead of time
/// ([`aot::compile_executable_module`]).
pub struct Jit {
    backend: Backend,
    ctx: Context,
    fctx: FunctionBuilderContext,
    env: Arc<dyn JitEnv>,
    /// Functions declared in the module, by symbol.
    funcs: FxMap<String, FuncId>,
    rt: FxMap<&'static str, FuncId>,
    /// Functions defined by this compiler, with their symbols and declarations.
    defined: FxMap<FnId, (FuncId, String)>,
    /// The declarations the code names to the runtime (just in time only).
    named: FxMap<FnId, &'static Named>,
    /// The first function of a batch, by its id: what its code names belongs to ([`Named`]).
    caller: Option<(FnId, Arc<crate::code::Code>)>,
    /// Whether reference counting is compiled inline, as in object code, rather than as calls
    /// of the shared helpers ([`rc_inline_for`]: large JIT batches).
    inline_rc: bool,
    /// Whether each function counts its runs, and has its batch compiled again thoroughly once it
    /// ran [`tier2_runs`] times (spec 015 FR12's first tier, compiled quickly).
    counts_runs: bool,
    /// The run count of the function being defined, when it counts them: never freed, as compiled
    /// code is not.
    counter: Option<&'static std::sync::atomic::AtomicU32>,
    /// spec 015 FR2: an object's helper charging several heartbeats ([`Jit::heartbeats_helper`]),
    /// once a function needs it, and whether defined yet.
    hb_helper: Option<(FuncId, bool)>,
    /// spec 015 FR54: an object's helper raising an interpreter error ([`Jit::throw_helper`]),
    /// once a function needs it, and whether defined yet.
    throw_helper: Option<(FuncId, bool)>,
    /// spec 046 FR10: the unit's helpers applying a closure in tail position, by argument count:
    /// declared where a function first needs one, and whether defined yet.
    tail_helpers: FxMap<usize, (FuncId, bool)>,
    /// spec 046 FR3: the unit's functions returning a constructor in registers: their internal
    /// entries and layouts.
    mv: FxMap<FnId, (FuncId, Arc<crate::conv::mv::Layout>)>,
    /// spec 046 FR3: the layout the function being defined returns in registers (it is an internal
    /// entry), if any.
    mv_returns: Option<Arc<crate::conv::mv::Layout>>,
    /// spec 046 FR7: the unit's persistent closures capturing nothing, by function.
    static_closures: FxMap<FuncId, DataId>,
    /// spec 015 FR25: the constructors of the function being defined that live in its stack frame.
    stack_ctors: crate::code::FxSet<VarId>,
    /// spec 015 FR25 under `SLEAN_DEBUG=stack-sentinel`: those constructors, allocated as usual and
    /// checked exclusive where they die.
    stack_checks: crate::code::FxSet<VarId>,
    /// spec 015 FR23: the placeholders of the constructors scalar replacement removed, where the
    /// allocation's heartbeat is still charged (as `lean_alloc_small` counts one per object).
    alloc_charges: crate::code::FxSet<VarId>,
    /// The variables of the function in hand made in a cell it had emptied, where it allocated
    /// (spec 048 FR5).
    cells: crate::code::FxSet<VarId>,
    /// spec 015 FR80: the C functions this object names, and whether each is one a declaration of the
    /// user's is exported as, or one of Lean's ([`Jit::means`]).
    meant: FxMap<String, bool>,
    /// The first that is both.
    two_meanings: Option<String>,
    /// What is known of the environments that compiled the functions called here ([`Jit::entry_slot`]).
    agreed: std::cell::RefCell<interp::Agreed>,
}

// SAFETY: the compiler is used by one thread at a time; the handle is immutable.
unsafe impl Send for Jit {}

// SAFETY: a kept backend is never used again but to stay alive (its code runs on any thread and
// reads only its immutable handle).
unsafe impl Send for Backend {}

/// spec 015 FR61: the second half of a constructor object's header (`lean_object`'s bytes 4-7,
/// little-endian): `m_cs_sz` `size`, `m_other` `objs`, `m_tag` `tag`.
pub(crate) fn constructor_header_rest(tag: u32, objs: u32, size: usize) -> u32 {
    (size as u32 & 0xffff) | ((objs & 0xff) << 16) | ((tag & 0xff) << 24)
}

/// Whether Cranelift's IR verifier checks each function compiled: in debug builds (so `cargo
/// test` checks every function the tests compile) and with `SLEAN_DEBUG=cranelift-verify`. It checks
/// the code without changing it, so object files do not depend on it.
fn verify_ir() -> bool {
    cfg!(debug_assertions) || slean_base::debug("cranelift-verify")
}

/// The Cranelift settings of [`host_isa`] (spec 015 FR11): frame pointers and unwind information
/// always; position-independent code optimized for speed in object files (`pic`, compiled once
/// per library), unoptimized code just in time, where compilation time counts against the
/// interpreter time it saves (Cranelift's optimizations gain little on Lean's IR, which Lean's
/// compiler optimized already); the IR verifier only when `verify`.
///
/// spec 015 FR95: a function touches each page of its frame, from the top down, before it uses any of it
/// (`enable_probestack`, in the function itself). Below a thread's stack lies one page that nobody may touch, and a
/// recursion without an end is stopped there. A frame larger than that page stepped over it, and the function wrote
/// into whatever lay below.
fn cranelift_settings(pic: bool, verify: bool) -> [(&'static str, &'static str); 8] {
    let b = |x: bool| if x { "true" } else { "false" };
    [
        ("use_colocated_libcalls", "false"),
        ("is_pic", b(pic)),
        ("opt_level", if pic { "speed" } else { "none" }),
        ("unwind_info", "true"),
        ("preserve_frame_pointers", "true"),
        ("enable_probestack", "true"),
        ("probestack_strategy", "inline"),
        ("enable_verifier", b(verify)),
    ]
}

/// The Cranelift ISA for the host ([`cranelift_settings`]): position-independent code for objects (`pic`), else code
/// for this process.
pub(crate) fn host_isa(pic: bool) -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
    isa_of(pic, false)
}

/// The ISA of code compiled just in time: [`host_isa`]'s, with Cranelift's single-pass register
/// allocator when `quick` (spec 015 FR12's first tier: compiled cheaply, run until it is hot).
fn jit_isa(quick: bool) -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
    isa_of(false, quick)
}

fn isa_of(pic: bool, quick: bool) -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
    let mut flags = settings::builder();
    let algorithm = quick.then_some(("regalloc_algorithm", "single_pass"));
    for (k, v) in cranelift_settings(pic, verify_ir())
        .into_iter()
        .chain(algorithm)
    {
        flags
            .set(k, v)
            .map_err(|e| format!("cranelift flag {k}: {e}"))?;
    }
    // spec 015 FR94: this CPU's own instructions are for code that runs here and nowhere else.
    cranelift_native::builder_with_options(!pic)
        .map_err(|e| format!("host not supported by cranelift: {e}"))?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

/// spec 015 FR12: the runs (calls and loop iterations) of a function compiled with the quick
/// register allocator ([`jit_isa`]) before its batch is compiled again with the thorough one
/// (`SLEAN_TUNE=jit-tier2=<runs>`, default 16384; 0 compiles thoroughly from the start, in one
/// tier).
pub(crate) fn tier2_runs() -> u32 {
    static T: slean_base::sync::OnceLock<u32> = slean_base::sync::OnceLock::new();
    *T.get_or_init(|| slean_base::tune::<u32>("jit-tier2").unwrap_or(16384))
}

/// The amount of a reference count increment: a constant at an IR `inc`, a parameter in the
/// shared helper.
#[derive(Clone, Copy)]
enum RcAmount {
    Const(u32),
    Var(ir::Value),
}

/// `lean_inc_n` (`check`: `o` may be a tagged scalar), as `lean.h`'s `lean_inc_ref_n`:
/// single-threaded counts are incremented (wrapping into the sticky range on overflow),
/// thread-shared counts above `LEAN_RC_STICKY` atomically decremented, persistent and
/// stuck ones left alone.
fn emit_inc(b: &mut FunctionBuilder, o: ir::Value, n: RcAmount, check: bool) {
    let done = b.create_block();
    if check {
        let obj_blk = b.create_block();
        let scalar = b.ins().band_imm_u(o, 1);
        b.ins().brif(scalar, done, &[], obj_blk, &[]);
        b.switch_to_block(obj_blk);
    }
    let rc = b.ins().load(types::I32, NOTRAP, o, 0);
    let st = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, rc, 0);
    let fast = b.create_block();
    let slow = b.create_block();
    let atomic = b.create_block();
    // spec 015 FR62: only the thread-shared count is cold. A persistent object's (`m_rc` 0, a
    // constant's value, what a module's initializer built) takes `slow` at every increment in a
    // program reading its constants, and the register allocator places its moves in cold blocks.
    b.set_cold_block(atomic);
    b.ins().brif(st, fast, &[], slow, &[]);
    b.switch_to_block(fast);
    let rc2 = match n {
        RcAmount::Const(n) => b.ins().iadd_imm_s(rc, n as i64),
        RcAmount::Var(n) => b.ins().iadd(rc, n),
    };
    b.ins().store(NOTRAP, rc2, o, 0);
    b.ins().jump(done, &[]);
    b.switch_to_block(slow);
    let unstuck = b.ins().icmp_imm_u(
        IntCC::UnsignedGreaterThan,
        rc,
        abi::LEAN_RC_STICKY as u32 as i64,
    );
    b.ins().brif(unstuck, atomic, &[], done, &[]);
    b.switch_to_block(atomic);
    let nv = match n {
        RcAmount::Const(n) => b.ins().iconst(types::I32, n as i64),
        RcAmount::Var(n) => n,
    };
    b.ins()
        .atomic_rmw(types::I32, NOTRAP, ir::AtomicRmwOp::Sub, o, nv);
    b.ins().jump(done, &[]);
    b.switch_to_block(done);
}

/// `lean_dec` (`check`: `o` may be a tagged scalar), calling `cold` (`lean_dec_ref_cold`) for a
/// last reference or a thread-shared one.
fn emit_dec(b: &mut FunctionBuilder, o: ir::Value, check: bool, cold: ir::FuncRef) {
    let done = b.create_block();
    if check {
        let obj_blk = b.create_block();
        let scalar = b.ins().band_imm_u(o, 1);
        b.ins().brif(scalar, done, &[], obj_blk, &[]);
        b.switch_to_block(obj_blk);
    }
    let rc = b.ins().load(types::I32, NOTRAP, o, 0);
    let shared = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, rc, 1);
    let fast = b.create_block();
    let other = b.create_block();
    let cold_blk = b.create_block();
    b.set_cold_block(cold_blk);
    b.ins().brif(shared, fast, &[], other, &[]);
    b.switch_to_block(fast);
    let rc2 = b.ins().iadd_imm_s(rc, -1);
    b.ins().store(NOTRAP, rc2, o, 0);
    b.ins().jump(done, &[]);
    b.switch_to_block(other);
    let persistent = b.ins().icmp_imm_s(IntCC::Equal, rc, 0);
    b.ins().brif(persistent, done, &[], cold_blk, &[]);
    b.switch_to_block(cold_blk);
    b.ins().call(cold, &[o]);
    b.ins().jump(done, &[]);
    b.switch_to_block(done);
}

/// The signature of the shared reference counting helpers: `(o, n)` for an increment, `(o)` for
/// a decrement.
fn rc_signature(m: &dyn Module, inc: bool) -> ir::Signature {
    let mut sig = m.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    if inc {
        sig.params.push(AbiParam::new(types::I32));
    }
    sig
}

/// The reference counting helpers JIT code calls (spec 015 FR11), compiled once per process:
/// `lean_inc_n` and `lean_dec`, each with and without the tagged scalar check.
struct RcHelpers {
    inc: usize,
    inc_checked: usize,
    dec: usize,
    dec_checked: usize,
}

/// The [`RcHelpers`], compiled at the first use.
fn rc_helpers() -> Option<&'static RcHelpers> {
    static H: slean_base::sync::OnceLock<Option<RcHelpers>> = slean_base::sync::OnceLock::new();
    H.get_or_init(|| build_rc_helpers().ok()).as_ref()
}

/// Whether a JIT batch of `size` IR instructions counts references inline (spec 015 FR11):
/// inline code runs a few percent faster than calls of the shared helpers, but Cranelift then
/// compiles several times the instructions, which only pays for small batches, the hot loops
/// and recursions of `#eval` programs among them. `SLEAN_TUNE=jit-rc-inline-max=<n>` moves the size
/// bound (default 64; 0 counts through the helpers in every batch).
fn rc_inline_for(size: usize) -> bool {
    static M: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    size <= *M.get_or_init(|| slean_base::tune::<usize>("jit-rc-inline-max").unwrap_or(64))
}

/// What separates the symbol of an import from its address ([`Jit::declare_import_at`]).
const AT: char = '\0';

fn build_rc_helpers() -> Result<RcHelpers, String> {
    let mut builder = JITBuilder::with_isa(host_isa(false)?, default_libcall_names());
    builder.symbol_lookup_fn(Box::new(|name| {
        let p = abi::lookup_symbol(name);
        (!p.is_null()).then_some(p as *const u8)
    }));
    let mut module = JITModule::new(builder);
    let mut ctx = module.make_context();
    let mut fctx = FunctionBuilderContext::new();
    let mut cold_sig = module.make_signature();
    cold_sig.params.push(AbiParam::new(types::I64));
    let cold = module
        .declare_function("lean_dec_ref_cold", Linkage::Import, &cold_sig)
        .map_err(|e| e.to_string())?;
    // `lean_dec_ref_cold` from a function of its own, which the decrement helper calls for a
    // last or thread-shared reference: measured faster than the helper calling it directly
    // (core/interpreter counting through the helpers: 13.6 G instructions instead of 15.4 G).
    let slow_sig = rc_signature(&module, false);
    let slow = module
        .declare_function("slean_jit_rc_dec_slow", Linkage::Local, &slow_sig)
        .map_err(|e| e.to_string())?;
    {
        ctx.func.signature = slow_sig;
        let cold_ref = module.declare_func_in_func(cold, &mut ctx.func);
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let o = b.block_params(entry)[0];
        b.ins().call(cold_ref, &[o]);
        b.ins().return_(&[]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
        far_references(&mut ctx.func);
        module
            .define_function(slow, &mut ctx)
            .map_err(|e| format!("dec_slow: {e:?}"))?;
        module.clear_context(&mut ctx);
    }
    let mut ids = Vec::new();
    for (name, inc, check) in [
        ("inc", true, false),
        ("inc_checked", true, true),
        ("dec", false, false),
        ("dec_checked", false, true),
    ] {
        let sig = rc_signature(&module, inc);
        let id = module
            .declare_function(&format!("slean_jit_rc_{name}"), Linkage::Local, &sig)
            .map_err(|e| e.to_string())?;
        ctx.func.signature = sig;
        let slow_ref = module.declare_func_in_func(slow, &mut ctx.func);
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let o = b.block_params(entry)[0];
        if inc {
            let n = b.block_params(entry)[1];
            emit_inc(&mut b, o, RcAmount::Var(n), check);
        } else {
            emit_dec(&mut b, o, check, slow_ref);
        }
        b.ins().return_(&[]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
        far_references(&mut ctx.func);
        module
            .define_function(id, &mut ctx)
            .map_err(|e| format!("{name}: {e:?}"))?;
        module.clear_context(&mut ctx);
        ids.push(id);
    }
    module.finalize_definitions().map_err(|e| e.to_string())?;
    let addr = |i: usize| module.get_finalized_function(ids[i]) as usize;
    let h = RcHelpers {
        inc: addr(0),
        inc_checked: addr(1),
        dec: addr(2),
        dec_checked: addr(3),
    };
    // The helpers live as long as the process.
    std::mem::forget(module);
    Ok(h)
}

impl Jit {
    pub fn new(env: Arc<dyn JitEnv>, interp_env: Arc<SharedEnv>) -> Result<Jit, String> {
        Jit::new_tier(env, interp_env, false)
    }

    /// [`Jit::new`], compiling with the quick register allocator when `quick` (spec 015 FR12's
    /// first tier), in which case each function counts its runs and has its batch compiled again
    /// thoroughly once one ran [`tier2_runs`] times.
    pub fn new_tier(
        env: Arc<dyn JitEnv>,
        interp_env: Arc<SharedEnv>,
        quick: bool,
    ) -> Result<Jit, String> {
        let isa = jit_isa(quick)?;
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        for (name, p) in rt::symbols() {
            builder.symbol(name, p);
        }
        builder.symbol_lookup_fn(Box::new(|name| {
            let p = match name.split_once(AT) {
                Some((_, at)) => {
                    std::ptr::with_exposed_provenance_mut(usize::from_str_radix(at, 16).ok()?)
                }
                None => abi::lookup_symbol(name),
            };
            (!p.is_null()).then_some(p as *const u8)
        }));
        let module = JITModule::new(builder);
        let handle = Box::into_raw(Box::new(rt::Handle {
            library: interp_env.library(),
            compiler: interp_env.identity().0,
            env: rt::HandleEnv::of(interp_env),
            consts: Default::default(),
        }));
        let mut jit = Jit {
            ctx: module.make_context(),
            backend: Backend::Jit {
                module: Box::new(module),
                handle,
                unwind: Vec::new(),
                perf: Vec::new(),
            },
            fctx: FunctionBuilderContext::new(),
            env,
            funcs: FxMap::default(),
            rt: FxMap::default(),
            defined: FxMap::default(),
            named: FxMap::default(),
            caller: None,
            inline_rc: true,
            counts_runs: quick,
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
            agreed: Default::default(),
            cells: Default::default(),
        };
        jit.declare_runtime()?;
        Ok(jit)
    }

    /// The Cranelift module code goes into.
    fn m(&mut self) -> &mut dyn Module {
        match &mut self.backend {
            Backend::Jit { module, .. } => module.as_mut(),
            Backend::Aot(u) => &mut u.module,
        }
    }

    fn m_ref(&self) -> &dyn Module {
        match &self.backend {
            Backend::Jit { module, .. } => module.as_ref(),
            Backend::Aot(u) => &u.module,
        }
    }

    fn is_aot(&self) -> bool {
        matches!(self.backend, Backend::Aot(_))
    }

    fn declare_runtime(&mut self) -> Result<(), String> {
        use types::{I32, I64};
        let sigs: &[(&'static str, &[ir::Type], &[ir::Type])] = &[
            ("slean_ir_rt_call", &[I64, I64, I64], &[I64]),
            ("slean_ir_rt_load", &[I64, I64, I64], &[I64]),
            ("slean_ir_rt_session_load", &[I64, I64], &[I64]),
            ("slean_ir_rt_pap", &[I64, I64, I64, I32], &[I64]),
            ("slean_ir_rt_unreachable", &[], &[]),
            ("slean_ir_rt_incomplete_case", &[], &[]),
            ("slean_ir_rt_throw", &[I64, I64], &[]),
            ("slean_ir_rt_tier_up", &[I64, I32], &[I32]),
            ("slean_ir_rt_field_read", &[I64, I32], &[]),
        ];
        for (name, ps, rs) in sigs {
            let mut s = self.m().make_signature();
            s.params.extend(ps.iter().map(|t| AbiParam::new(*t)));
            s.returns.extend(rs.iter().map(|t| AbiParam::new(*t)));
            let id = self
                .m()
                .declare_function(name, Linkage::Import, &s)
                .map_err(|e| e.to_string())?;
            self.rt.insert(name, id);
        }
        Ok(())
    }

    fn signature(&self, d: &impl Callable, extern_c: bool) -> ir::Signature {
        let mut s = self.m_ref().make_signature();
        let ps = c_params(d.params(), extern_c);
        if takes_array(d.name(), ps.len()) {
            s.params.push(AbiParam::new(types::I64));
        } else {
            s.params.extend(ps.iter().map(|p| abi_param(&p.ty)));
        }
        s.returns.push(abi_param(d.result_type()));
        if !extern_c && self.tail_compatible(&s) {
            s.call_conv = CallConv::Tail;
        }
        s
    }

    /// spec 046 FR10: whether a compiled Lean function of signature `s` takes Cranelift's `tail`
    /// calling convention, the one whose calls in tail position are jumps (`return_call`): on
    /// x86-64 with the System V convention, when every argument of `s` is passed in a register (at
    /// most six integers and eight floats) and it returns one value. There `tail` passes the
    /// arguments, returns the value and preserves the registers exactly as System V does, so that
    /// C and Rust code, closures and the interpreter call these functions as before
    /// (`tail_conv_is_system_v_for_register_arguments` holds it).
    fn tail_compatible(&self, s: &ir::Signature) -> bool {
        let isa = self.m_ref().isa();
        if isa.name() != "x64" || isa.default_call_conv() != CallConv::SystemV {
            return false;
        }
        let ints = s.params.iter().filter(|p| p.value_type.is_int()).count();
        let floats = s.params.iter().filter(|p| p.value_type.is_float()).count();
        ints + floats == s.params.len() && ints <= 6 && floats <= 8 && s.returns.len() == 1
    }

    /// The C symbol of a function: its `@[export]` name, else its symbol stem (the name the
    /// interpreter's native lookup uses; Lean's C backend also names `main` `_lean_main`). A user's
    /// function has its stem in code compiled just in time: that code calls the runtime's functions by
    /// name, whatever a function of its own is exported as, and other functions by their address.
    ///
    /// spec 015 FR80: an object that a linker binds has the exported name whatever this process has of the
    /// name, as the module's C has it: an extern of that name, here or in another object, is this function.
    fn c_name(&self, d: &impl Callable) -> String {
        let f = d.name();
        let exported = self.env.export_name(f).filter(|e| match self.is_aot() {
            true => self.executable() || !refused_symbol(e),
            false => self.env.own_object(f, None, Kind::Function).is_none(),
        });
        exported.unwrap_or_else(|| self.env.symbol_stem(f))
    }

    /// spec 015 FR80: notes that this object calls the C function `sym` as Lean's own code means it, or, if
    /// `users`, that it is the function a declaration of the user's is exported as. One symbol is one
    /// function in a program: an object that means both cannot say so.
    fn means(&mut self, sym: &str, users: bool) {
        if !self.executable() {
            return;
        }
        let known = self.meant.entry(sym.to_string()).or_insert(users);
        if *known != users {
            self.two_meanings.get_or_insert_with(|| sym.to_string());
        }
    }

    /// [`Jit::means`] of `sym`, the symbol of the declaration `f`.
    fn means_exported(&mut self, f: &Name, sym: &str) {
        if !self.env.stock_links(f) && self.env.export_name(f).is_some_and(|e| e == sym) {
            self.means(sym, true);
        }
    }

    /// spec 015 FR80: the error of an object in which one symbol means two functions.
    pub(crate) fn one_meaning(&self) -> Result<(), String> {
        match &self.two_meanings {
            None => Ok(()),
            Some(sym) => Err(format!(
                "`{sym}` is a function of Lean's here and the one a declaration is exported as"
            )),
        }
    }

    /// The entry slot of `code`, for the code compiled here just in time ([`entry_slot`]).
    fn entry_slot(&self, code: &Arc<crate::code::Code>) -> Option<&'static EntrySlot> {
        let Backend::Jit { handle, .. } = &self.backend else {
            return None;
        };
        // SAFETY: the handle that the code refers to, alive as long as the code.
        let env = unsafe { &(**handle).env };
        entry_slot(code, env, &mut self.agreed.borrow_mut())
    }

    /// How to call `f`, declaring it in the module if needed; `caller` calls it (the probe log names
    /// it with a miss, spec 015 FR17).
    fn callee(&mut self, f: &Name, caller: FnId) -> Result<Callee, String> {
        let Some(decl) = self.env.signature(f) else {
            // Just in time, a declaration the environment does not give now (spec 015 FR10) is
            // called through the interpreter, which raises the error when it is unknown.
            if !self.is_aot() {
                return Ok(Callee::Unresolved);
            }
            // Raised when the call runs, as the interpreter does.
            return Ok(Callee::Unknown(format!(
                "(interpreter) unknown declaration '{f}'"
            )));
        };
        if let Some((func, _)) = self.defined.get(&intern(f)) {
            // spec 015 FR12: quick code calls the functions of its own batch through their entry
            // slots too (filled before any of it runs), so that a recursion or loop of them already
            // running reaches their thorough code once it exists.
            if self.counts_runs
                && let Some(c) = self.env.code(intern(f))
                && let Some(slot) = self.entry_slot(&c)
            {
                return Ok(Callee::Absolute {
                    addr: 0,
                    decl,
                    slot: Some(slot.key()),
                    direct: Some(*func),
                });
            }
            return Ok(Callee::Direct {
                func: *func,
                decl,
                extern_c: false,
            });
        }
        if self.is_aot() {
            return self.aot_callee(f, decl);
        }
        let Some(code) = self.env.given(f) else {
            return Ok(Callee::Unresolved);
        };
        // An `extern` with a C function: inline when `lean.h` defines it inline and we have its lowering, else called
        // directly.
        if let Some((sym, at)) = native::c_function(&decl, code.scope) {
            let sym = sym.to_string();
            let native::At::Here(p) = at else {
                return Ok(Callee::Inline { cname: sym, decl });
            };
            // A C function with the declaration's own symbol takes every parameter, as the declarations Lean compiles
            // do and as the interpreter calls it (spec 015 FR1); any other C function takes Lean's C convention,
            // without the irrelevant parameters.
            let extern_c = sym != self.c_name(&decl);
            let sig = self.signature(&decl, extern_c);
            let func = self.declare_import_at(&sym, p, &sig)?;
            return Ok(Callee::Direct {
                func,
                decl,
                extern_c,
            });
        }
        // Its own native code; an extern's is its wrapper.
        let own = native::of(&*self.env, &code, Some(caller), "jit");
        if decl.ext().is_none() && !own.entry.is_null() {
            let sig = self.signature(&decl, false);
            let func = self.declare_import_at(&self.c_name(&decl), own.entry, &sig)?;
            return Ok(Callee::Direct {
                func,
                decl,
                extern_c: false,
            });
        }
        if !own.boxed.is_null() {
            let bsym = mangled_boxed_name(&self.env.symbol_stem(f));
            return self.boxed_callee(decl, &bsym, own.boxed);
        }
        if let Some(code_now) = code.jit_code()
            && let Some(slot) = self.entry_slot(&code)
        {
            // spec 015 FR12: through its entry slot when its batch may be compiled again, so that
            // callers compiled before call the thorough code too.
            return Ok(Callee::Absolute {
                addr: code_now.unboxed,
                decl,
                slot: (tier2_runs() > 0).then(|| slot.key()),
                direct: None,
            });
        }
        Ok(Callee::Interp(decl))
    }

    /// A call of the function declared `decl` through its boxed version, `bsym` at `p`.
    fn boxed_callee(
        &mut self,
        decl: Signature,
        bsym: &str,
        p: *mut std::ffi::c_void,
    ) -> Result<Callee, String> {
        let n = decl.params().len();
        let mut sig = self.m().make_signature();
        if n > abi::LEAN_CLOSURE_MAX_ARGS {
            sig.params.push(AbiParam::new(types::I64));
        } else {
            sig.params.extend((0..n).map(|_| AbiParam::new(types::I64)));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let func = self.declare_import_at(bsym, p, &sig)?;
        Ok(Callee::Boxed { func, decl })
    }

    fn declare_import(&mut self, sym: &str, sig: &ir::Signature) -> Result<FuncId, String> {
        if let Some(&id) = self.funcs.get(sym) {
            // (the calling convention alone may differ)
            let known = self.m_ref().declarations().get_function_decl(id);
            let known = &known.signature;
            if (&known.params, &known.returns) != (&sig.params, &sig.returns) {
                return Err(format!("`{sym}` is two functions here, of two types"));
            }
            return Ok(id);
        }
        let id = self
            .m()
            .declare_function(sym, Linkage::Import, sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        self.funcs.insert(sym.to_string(), id);
        Ok(id)
    }

    /// [`Jit::declare_import`] of the function `sym` at the address `p`: another one can have the name
    /// too, of this batch or of another library.
    fn declare_import_at(
        &mut self,
        sym: &str,
        p: *mut std::ffi::c_void,
        sig: &ir::Signature,
    ) -> Result<FuncId, String> {
        self.declare_import(&format!("{sym}{AT}{:x}", p.expose_provenance()), sig)
    }

    /// Declares the function `d` as defined by this compiler, under its C symbol.
    fn declare_defined(&mut self, d: &Decl, linkage: Linkage) -> Result<(), String> {
        let sym = self.c_name(d);
        self.means_exported(d.name(), &sym);
        let sig = self.signature(d, false);
        let id = self
            .m()
            .declare_function(&sym, linkage, &sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        self.funcs.insert(sym.clone(), id);
        self.defined.insert(intern(d.name()), (id, sym));
        Ok(())
    }

    /// Compiles the declarations `names` (function declarations; externs and constants are
    /// skipped) and registers their symbols for the interpreter. Declarations they call that have
    /// no native code run in the interpreter. Returns the names of the compiled functions.
    pub fn compile(&mut self, names: &[Name]) -> Result<Vec<Name>, String> {
        Ok(self
            .compile_inner(names, true)?
            .into_iter()
            .map(|(n, _)| n)
            .collect())
    }

    /// spec 002 FR30: [`Jit::compile_addresses`] without registering the symbols.
    pub fn compile_addresses_unregistered(
        &mut self,
        names: &[Name],
    ) -> Result<Vec<(String, usize)>, String> {
        let compiled = self.compile_inner(names, false)?;
        Ok(compiled
            .into_iter()
            .map(|(n, a)| (self.defined[&intern(&n)].1.clone(), a))
            .collect())
    }

    /// spec 002 FR30: compiles `names` as [`Jit::compile`] does (registering their symbols), and
    /// returns each compiled function's C symbol and address.
    pub fn compile_addresses(&mut self, names: &[Name]) -> Result<Vec<(String, usize)>, String> {
        let compiled = self.compile_inner(names, true)?;
        Ok(compiled
            .into_iter()
            .map(|(n, a)| (self.defined[&intern(&n)].1.clone(), a))
            .collect())
    }

    /// Compiles `names` as [`Jit::compile`] does, without registering symbols (the interpreter
    /// finds the code through [`Code::jit`](crate::code::Code::jit): another declaration may get
    /// the same name later, as `#eval`'s `_eval` does). Returns each compiled function's address.
    pub fn compile_unregistered(&mut self, names: &[Name]) -> Result<Vec<(Name, usize)>, String> {
        self.compile_inner(names, false)
    }

    /// Compiles the one function declaration `n` (an extern's boxed version, which
    /// [`Jit::compile`] skips: [`compile_extern_boxed`]), local to this module and unregistered:
    /// its address.
    fn compile_one_unregistered(&mut self, n: &Name) -> Result<usize, String> {
        let Some(d) = self.env.body(n) else {
            return Err(format!("(interpreter) unknown declaration '{n}'"));
        };
        self.declare_defined(&d, Linkage::Local)?;
        self.define(&d)?;
        self.define_tail_helpers()?;
        let Backend::Jit { module, .. } = &mut self.backend else {
            return Err("compile: not a just-in-time compiler".into());
        };
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let (id, _) = &self.defined[&intern(n)];
        let p = module.get_finalized_function(*id);
        self.register_unwind_info()?;
        Ok(p as usize)
    }

    /// spec 015 FR23-FR25: each function of `todo` (a batch compiled together) inlined, scalar
    /// replaced and planned for stack constructors over the batch: the optimized declaration (if
    /// any), the placeholders whose heartbeats are charged, and the stack constructors.
    #[allow(clippy::type_complexity)]
    fn optimize_batch(
        &self,
        todo: &[Arc<Decl>],
    ) -> Vec<(
        Option<Decl>,
        crate::code::FxSet<VarId>,
        crate::code::FxSet<VarId>,
    )> {
        let batch: crate::code::FxSet<&Name> = todo.iter().map(|d| d.name()).collect();
        let lookup = |f: &Name| -> Option<Arc<Decl>> {
            if batch.contains(f) {
                self.env.body(f)
            } else {
                None
            }
        };
        let summary = escape::analyze(todo, &|f: &Name| self.env.signature(f));
        todo.iter()
            .map(|d| {
                let (inlined, charges) = match inline::inline_calls_charging(d, &lookup) {
                    Some((d2, c)) => (Some(d2), c),
                    None => (None, Default::default()),
                };
                let cur: &Decl = inlined.as_ref().unwrap_or(d);
                let planned = stack_alloc::plan(cur, &summary, &|f: &Name| self.env.signature(f));
                match planned {
                    Some((pd, s)) => (Some(pd), charges, s),
                    None => (inlined, charges, Default::default()),
                }
            })
            .collect()
    }

    fn compile_inner(
        &mut self,
        names: &[Name],
        register: bool,
    ) -> Result<Vec<(Name, usize)>, String> {
        let mut todo = Vec::new();
        for n in names {
            let Some(d) = self.env.body(n) else {
                return Err(format!("(interpreter) unknown declaration '{n}'"));
            };
            if !matches!(&*d, Decl::Fdecl { .. }) || d.params().is_empty() {
                continue;
            }
            // The boxed wrapper of an `extern` only calls the extern: its native code is the C
            // wrapper compiled with the extern's implementation, if any. Compiling it here would
            // make it the extern's implementation (and call itself).
            if n.last_str() == Some("_boxed")
                && let Some(d) = self.env.signature(&n.prefix())
                && d.ext().is_some()
            {
                continue;
            }
            self.declare_defined(&d, Linkage::Export)?;
            todo.push(d);
        }
        // spec 015 FR23-FR25 for a just-in-time batch: the batch is the unit, as a module is for
        // object code (its functions inlined into each other, their escape summary, the stack
        // constructors and the heartbeats of the allocations removed).
        let plans = self.optimize_batch(&todo);
        for (d, (opt, charges, stack)) in todo.iter().zip(plans) {
            self.alloc_charges = charges;
            self.stack_ctors = stack;
            let r = self.define(opt.as_ref().unwrap_or(d));
            self.alloc_charges.clear();
            self.stack_ctors.clear();
            r?;
        }
        self.define_tail_helpers()?;
        let Backend::Jit { module, .. } = &mut self.backend else {
            return Err("compile: not a just-in-time compiler".into());
        };
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for d in &todo {
            let (id, sym) = &self.defined[&intern(d.name())];
            let p = module.get_finalized_function(*id);
            if register {
                abi::register_symbol(sym, p as usize);
            }
            out.push((d.name().clone(), p as usize));
        }
        self.register_unwind_info()?;
        Ok(out)
    }

    /// spec 015 FR2: an object's helper charging several heartbeats at once
    /// ([`Translator::heartbeats_body`]): one per object, local to it, so that the object names no
    /// slean-ir entry (an executable or a library loaded by another process links it with a
    /// runtime alone) and works with any runtime.
    fn heartbeats_helper(&mut self) -> Result<FuncId, String> {
        if let Some((id, _)) = self.hb_helper {
            return Ok(id);
        }
        let sig = self.heartbeats_signature();
        let id = self
            .m()
            .declare_function("_slean_add_heartbeats", Linkage::Local, &sig)
            .map_err(|e| format!("_slean_add_heartbeats: {e}"))?;
        self.hb_helper = Some((id, false));
        Ok(id)
    }

    fn heartbeats_signature(&self) -> ir::Signature {
        let mut sig = self.m_ref().make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig
    }

    /// spec 015 FR2: defines the object's heartbeat helper if a function declared it, before the
    /// object is finished; the symbol of the runtime's `lean_add_heartbeats` it names, which the
    /// object must import weakly.
    pub(super) fn define_heartbeats_helper(&mut self) -> Result<Option<FuncId>, String> {
        let Some((id, false)) = self.hb_helper else {
            return Ok(None);
        };
        let sig = self.heartbeats_signature();
        let name = Name::from(name!("_slean_add_heartbeats"));
        aot::define_with(self, id, sig, &name, |t, params| {
            t.heartbeats_body(params[0]);
            Ok(())
        })?;
        self.hb_helper = Some((id, true));
        Ok(self.funcs.get("lean_add_heartbeats").copied())
    }

    /// spec 015 FR54: an object's helper raising the interpreter error its message names
    /// ([`Translator::throw_body`]): one per object, local to it, so that an object with an error
    /// path (an `unreachable`, an unknown declaration) links with a runtime alone (an executable's
    /// shim, built as a library, with slean's static runtime).
    fn throw_helper(&mut self) -> Result<FuncId, String> {
        if let Some((id, _)) = self.throw_helper {
            return Ok(id);
        }
        let sig = self.throw_signature();
        let id = self
            .m()
            .declare_function("_slean_throw", Linkage::Local, &sig)
            .map_err(|e| format!("_slean_throw: {e}"))?;
        self.throw_helper = Some((id, false));
        Ok(id)
    }

    /// The message (a C string) and its length.
    fn throw_signature(&self) -> ir::Signature {
        let mut sig = self.m_ref().make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.params.push(AbiParam::new(types::I64));
        sig
    }

    /// spec 015 FR54: defines the object's throw helper if a function declared it, before the
    /// object is finished; the symbol of `slean_ir_throw` it names, which the object must import
    /// weakly.
    pub(super) fn define_throw_helper(&mut self) -> Result<Option<FuncId>, String> {
        let Some((id, false)) = self.throw_helper else {
            return Ok(None);
        };
        let sig = self.throw_signature();
        let name = Name::from(name!("_slean_throw"));
        aot::define_with(self, id, sig, &name, |t, params| {
            t.throw_body(params[0], params[1]);
            Ok(())
        })?;
        self.throw_helper = Some((id, true));
        Ok(self.funcs.get("slean_ir_throw").copied())
    }

    /// spec 046 FR7: the unit's closure of function `func` (taking `arity` arguments) capturing
    /// nothing: a persistent object (`m_rc` 0, so no reference counting touches it and it is never
    /// freed) in the unit's data, the function's address relocated into it.
    fn static_closure(&mut self, func: FuncId, arity: usize) -> Result<DataId, String> {
        if let Some(&id) = self.static_closures.get(&func) {
            return Ok(id);
        }
        let sym = format!("_slean_closure_{}", func.as_u32());
        let id = self
            .m()
            .declare_data(&sym, Linkage::Local, true, false)
            .map_err(|e| format!("{sym}: {e}"))?;
        let mut bytes = vec![0u8; 24];
        bytes[4..6].copy_from_slice(&24u16.to_le_bytes());
        bytes[7] = LEAN_CLOSURE_TAG as u8;
        bytes[16..18].copy_from_slice(&(arity as u16).to_le_bytes());
        let mut d = DataDescription::new();
        d.define(bytes.into_boxed_slice());
        d.set_align(8);
        let f = self.m().declare_func_in_data(func, &mut d);
        d.write_function_addr(8, f);
        self.m()
            .define_data(id, &d)
            .map_err(|e| format!("{sym}: {e}"))?;
        self.static_closures.insert(func, id);
        Ok(id)
    }

    /// spec 046 FR10: the unit's helper applying a closure in tail position to `n` arguments
    /// ([`Translator::tail_apply_body`]), in the `tail` convention: one per unit, so that a tail
    /// call of a closure is a jump to it rather than its dispatch inlined at each site.
    fn tail_apply_helper(&mut self, n: usize) -> Result<FuncId, String> {
        if let Some((id, _)) = self.tail_helpers.get(&n) {
            return Ok(*id);
        }
        let sig = self.tail_apply_signature(n);
        let sym = format!("_slean_tail_apply_{n}");
        let id = self
            .m()
            .declare_function(&sym, Linkage::Local, &sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        self.tail_helpers.insert(n, (id, false));
        Ok(id)
    }

    fn tail_apply_signature(&self, n: usize) -> ir::Signature {
        let mut sig = self.m_ref().make_signature();
        sig.call_conv = CallConv::Tail;
        sig.params = vec![AbiParam::new(types::I64); 1 + n];
        sig.returns = vec![AbiParam::new(types::I64)];
        sig
    }

    /// spec 046 FR10: defines the helpers the unit's functions declared and that are not defined
    /// yet ([`Jit::tail_apply_helper`]), before the unit is finished.
    pub(super) fn define_tail_helpers(&mut self) -> Result<(), String> {
        let mut todo: Vec<(usize, FuncId)> = self
            .tail_helpers
            .iter()
            .filter(|(_, (_, defined))| !defined)
            .map(|(n, (id, _))| (*n, *id))
            .collect();
        todo.sort();
        for (n, id) in todo {
            let sig = self.tail_apply_signature(n);
            let name = Name::anonymous().str(&format!("_slean_tail_apply_{n}"));
            aot::define_with(self, id, sig, &name, |t, params| {
                t.tail_apply_body(n, params);
                Ok(())
            })?;
            self.tail_helpers.insert(n, (id, true));
        }
        Ok(())
    }

    /// spec 046 FR3: the signature of `d`'s internal entry returning a constructor in registers:
    /// its standard entry's parameters, in the `tail` convention, returning the tag and `leaves`
    /// objects.
    fn mv_signature(&self, d: &impl Callable, leaves: usize) -> ir::Signature {
        let mut s = self.signature(d, false);
        s.call_conv = CallConv::Tail;
        s.returns = vec![AbiParam::new(types::I64); 1 + leaves];
        s
    }

    /// spec 046 FR3: whether `d` can have an internal entry returning in registers: a function of
    /// the `tail` convention ([`Jit::tail_compatible`]), but for a wrapper that takes its parameters as one
    /// array ([`takes_array`]): a call would have to make the array first.
    pub(super) fn mv_eligible(&self, d: &Decl) -> bool {
        !takes_array(d.name(), d.params().len())
            && self.signature(d, false).call_conv == CallConv::Tail
    }

    /// spec 046 FR3: declares the internal entries of the unit's functions `plans` gives a layout
    /// (local to the unit: only its own calls reach them), in this order.
    pub(super) fn declare_mv(
        &mut self,
        plans: Vec<(Name, crate::conv::mv::Layout)>,
    ) -> Result<(), String> {
        for (n, layout) in plans {
            let Some(d) = self.env.signature(&n) else {
                continue;
            };
            let sym = format!("{}$mv", self.c_name(&d));
            let sig = self.mv_signature(&d, layout.leaves);
            let id = self
                .m()
                .declare_function(&sym, Linkage::Local, &sig)
                .map_err(|e| format!("{sym}: {e}"))?;
            self.mv.insert(intern(&n), (id, Arc::new(layout)));
        }
        Ok(())
    }

    /// Defines `d` ([`Jit::define`]); for a function returning a constructor in registers (spec
    /// 046 FR3), its internal entry with its body, and its standard entry building the object from
    /// the internal entry's registers.
    pub(super) fn define_planned(&mut self, d: &Decl) -> Result<(), String> {
        let Some((mvf, layout)) = self.mv.get(&intern(d.name())).cloned() else {
            return self.define(d);
        };
        let (std_func, _) = self.defined[&intern(d.name())].clone();
        self.mv_returns = Some(layout.clone());
        let sig = self.mv_signature(d, layout.leaves);
        let r = self.define_as(d, mvf, sig);
        self.mv_returns = None;
        r?;
        let sig = self.signature(d, false);
        aot::define_with(self, std_func, sig, d.name(), |t, params| {
            let fr = t.func_ref(mvf);
            let c = t.b.ins().call(fr, params);
            let rs = t.b.inst_results(c).to_vec();
            let join = t.b.create_block();
            let r = t.b.append_block_param(join, types::I64);
            let blocks: Vec<ir::Block> = layout.ctors.iter().map(|_| t.b.create_block()).collect();
            let mut sw = Switch::new();
            for (c, blk) in layout.ctors.iter().zip(&blocks) {
                sw.set_entry(c.cidx as u128, *blk);
            }
            let otherwise = t.b.create_block();
            t.b.set_cold_block(otherwise);
            sw.emit(&mut t.b, rs[0], otherwise);
            for (c, blk) in layout.ctors.iter().zip(blocks) {
                t.b.switch_to_block(blk);
                let v = if c.is_ref() {
                    let o = t.alloc_ctor(c.cidx, c.size, 0);
                    for k in 0..c.size as usize {
                        t.b.ins().store(NOTRAP, rs[1 + k], o, (8 + 8 * k) as i32);
                    }
                    o
                } else {
                    t.b.ins().iconst(types::I64, ((c.cidx as i64) << 1) | 1)
                };
                t.b.ins().jump(join, &[v.into()]);
            }
            t.b.switch_to_block(otherwise);
            t.b.ins().trap(ir::TrapCode::unwrap_user(1));
            t.b.switch_to_block(join);
            t.b.ins().return_(&[r]);
            Ok(())
        })
        .map_err(|e| format!("{}: {e}", d.name()))
    }

    /// Defines the function `d`, declared with [`Jit::declare_defined`].
    fn define(&mut self, d: &Decl) -> Result<(), String> {
        let (func, _) = self.defined[&intern(d.name())].clone();
        let sig = self.signature(d, false);
        self.define_as(d, func, sig)
    }

    /// spec 048 FR1: `d`, about to be defined, as `SLEAN_LOG=ir-dump` writes it.
    fn ir_dump(&self, d: &Decl, mut jumps: Vec<VarId>) -> String {
        let sorted = |xs: &crate::code::FxSet<VarId>| {
            let mut v: Vec<VarId> = xs.iter().copied().collect();
            v.sort_unstable();
            v
        };
        jumps.sort_unstable();
        let notes = ir_dump::Notes {
            jumps,
            stack: sorted(&self.stack_ctors),
            returned: self.mv_returns.as_ref().map(|l| l.ctors.clone()),
        };
        let path = if !self.is_aot() {
            ir_dump::Path::Jit
        } else if self.executable() {
            ir_dump::Path::Executable
        } else {
            ir_dump::Path::Library
        };
        ir_dump::lines(d, path, &notes, &|f| self.env.body(f), &|f| self.called(f))
    }

    /// What the ownership checker knows of `f`, a function called: its signature.
    fn called(&self, f: &Name) -> Option<crate::opt::own::Sig> {
        crate::opt::own::sig(&self.env.signature(f)?)
    }

    /// `d` with new objects written into the cells it frees, in an executable, unless it has objects
    /// in its frame or returns one in registers, which the checks do not cover.
    fn reuse_cells(&mut self, d: &Decl) -> Option<Reused> {
        self.cells.clear();
        if !self.reuses_cells() || !self.stack_ctors.is_empty() || self.mv_returns.is_some() {
            return None;
        }
        let sigs = |f: &Name| self.called(f);
        match crate::opt::reuse::reuse_cells(d, &sigs) {
            Outcome::Nothing => None,
            Outcome::Written(new) => {
                slean_base::logln!("jit", "reuse: {}: {} cells", d.name(), new.cells().len());
                if let Some(log) = slean_base::log("ir-damage") {
                    log.write(&ir_dump::damaged(d, &new, &|f| self.env.body(f), &sigs));
                }
                self.cells = new.cells().clone();
                Some(new)
            }
            Outcome::Refused(why) => {
                slean_base::logln!("jit", "reuse: {} refused: {why}", d.name());
                None
            }
        }
    }

    /// Defines `func` (signature `sig`) with the body of `d`.
    fn define_as(&mut self, d: &Decl, func: FuncId, sig: ir::Signature) -> Result<(), String> {
        // spec 048 FR5: the last change to a function's code: what the checks saw is what is lowered.
        let reused = self.reuse_cells(d);
        let d = reused.as_ref().map_or(d, Reused::decl);
        let Decl::Fdecl {
            name, params, body, ..
        } = d
        else {
            unreachable!()
        };
        let target = self.m_ref().target_config();
        let mut fctx = std::mem::take(&mut self.fctx);
        let fresh = self.m_ref().make_context();
        let mut ctx = std::mem::replace(&mut self.ctx, fresh);
        ctx.func.signature = sig;
        ctx.func.name = UserFuncName::user(0, func.as_u32());
        self.counter = self
            .counts_runs
            .then(|| &*Box::leak(Box::new(std::sync::atomic::AtomicU32::new(0))));
        {
            let (ranges, versions) = ranges_of(&*self.env, name, params, body);
            let virt = if self.mv_returns.is_some() {
                crate::conv::mv::returned_ctors(body)
            } else {
                Default::default()
            };
            let b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let mut t = Translator {
                jit: self,
                b,
                vars: FxMap::default(),
                self_id: intern(name),
                params: params.clone(),
                header: None,
                callees: FxMap::default(),
                defs: FxMap::default(),
                facts: Facts::default(),
                ranges,
                versions,
                hb: 0,
                in_cell: false,
                versioned: 0,
                virt,
                multi: FxMap::default(),
                jumps: Vec::new(),
                gvs: FxMap::default(),
                frefs: FxMap::default(),
            };
            let r = t.function(body);
            let Translator { mut b, jumps, .. } = t;
            r?;
            if let Some(log) = slean_base::log("ir-dump") {
                log.write(&self.ir_dump(d, jumps));
            }
            b.seal_all_blocks();
            b.finalize(target);
        }
        if !self.is_aot() {
            far_references(&mut ctx.func);
        }
        self.m()
            .define_function(func, &mut ctx)
            .map_err(|e| format!("{name}: {e:?}"))?;
        self.record_unwind(func, &ctx)
            .map_err(|e| format!("{name}: {e}"))?;
        if perf_map::enabled() {
            let tier = if self.counts_runs { 1 } else { 2 };
            let size = ctx.compiled_code().map_or(0, |c| c.code_buffer().len());
            if let Backend::Jit { perf, .. } = &mut self.backend {
                perf.push((func, size, format!("[jit{tier}] {name}")));
            }
        }
        self.m().clear_context(&mut ctx);
        self.ctx = ctx;
        self.fctx = fctx;
        Ok(())
    }

    /// Keeps the unwind information of `func`, just defined from `ctx`, so that interpreter
    /// errors (Rust panics) and C++ exceptions unwind through compiled frames: just in time it is
    /// registered once the code has its address; object files carry it in `.eh_frame` (Unix) or
    /// `.pdata`/`.xdata` (Windows x64 SEH, spec 035 FR11).
    fn record_unwind(&mut self, func: FuncId, ctx: &Context) -> Result<(), String> {
        let code_len = ctx.compiled_code().map_or(0, |c| c.code_buffer().len());
        let info = ctx
            .compiled_code()
            .map(|c| c.create_unwind_info(self.m_ref().isa()))
            .transpose()
            .map_err(|e| format!("{e:?}"))?
            .flatten();
        #[cfg(not(windows))]
        {
            let _ = code_len;
            let Some(cranelift_codegen::isa::unwind::UnwindInfo::SystemV(info)) = info else {
                return Ok(());
            };
            match &mut self.backend {
                Backend::Jit { unwind, .. } => unwind.push((func, info)),
                Backend::Aot(u) => u.unwind.push((func, info)),
            }
        }
        #[cfg(windows)]
        {
            let Some(cranelift_codegen::isa::unwind::UnwindInfo::WindowsX64(info)) = info else {
                return Ok(());
            };
            match &mut self.backend {
                Backend::Jit { unwind, .. } => unwind.push((func, code_len, info)),
                Backend::Aot(u) => u.win_unwind.push((func, code_len, info)),
            }
        }
        Ok(())
    }

    /// Registers the unwind information of the functions finalized since the last call with the
    /// system unwinder (`__register_frame` on Unix; `RtlAddFunctionTable` on Windows x64), and
    /// lists them in perf's map under `SLEAN_DEBUG=perf-map` (spec 015 FR35).
    fn register_unwind_info(&mut self) -> Result<(), String> {
        let Backend::Jit {
            module,
            unwind,
            perf,
            ..
        } = &mut self.backend
        else {
            return Ok(());
        };
        if !perf.is_empty() {
            let entries: Vec<_> = perf
                .drain(..)
                .map(|(func, size, name)| {
                    (module.get_finalized_function(func) as usize, size, name)
                })
                .collect();
            perf_map::record(&entries);
        }
        if unwind.is_empty() {
            return Ok(());
        }
        #[cfg(not(windows))]
        {
            use cranelift_codegen::gimli::write::Address;
            let cie = module
                .isa()
                .create_systemv_cie()
                .ok_or("no System V unwind information for this target")?;
            let fdes: Vec<_> = unwind
                .drain(..)
                .map(|(func, info)| {
                    info.to_fde(Address::Constant(module.get_finalized_function(func) as u64))
                })
                .collect();
            register_fdes(&cie, fdes)
        }
        #[cfg(windows)]
        {
            register_win_unwind(module, unwind)
        }
    }
}

/// Registers Windows x64 SEH `UNWIND_INFO` for JIT functions via `RtlAddFunctionTable`
/// (spec 035 FR11): allocates read-only/read-write slabs within +4 GiB of each function's code
/// pointer so `UnwindInfoAddress` fits in a 32-bit RVA relative to `BaseAddress = code_ptr`.
#[cfg(windows)]
fn register_win_unwind(
    module: &JITModule,
    unwind: &mut Vec<(
        FuncId,
        usize,
        cranelift_codegen::isa::unwind::winx64::UnwindInfo,
    )>,
) -> Result<(), String> {
    use windows_sys::Win32::System::Diagnostics::Debug::{
        IMAGE_RUNTIME_FUNCTION_ENTRY, IMAGE_RUNTIME_FUNCTION_ENTRY_0, RtlAddFunctionTable,
    };
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc,
    };
    // Each slab: (base, used, cap), kept alive for the process lifetime (like JIT code).
    static SLABS: slean_base::sync::Mutex<Vec<(usize, usize, usize)>> =
        slean_base::sync::Mutex::new(Vec::new());
    let mut slabs = SLABS.lock().unwrap_or_else(|e| e.into_inner());
    let alloc_near = |slabs: &mut Vec<(usize, usize, usize)>,
                      code_ptr: usize,
                      bytes: usize|
     -> Result<*mut u8, String> {
        let bytes = (bytes + 7) & !7;
        for (base, used, cap) in slabs.iter_mut() {
            let p = *base + *used;
            if p >= code_ptr && p - code_ptr <= (u32::MAX as usize - bytes) && *used + bytes <= *cap
            {
                *used += bytes;
                return Ok(p as *mut u8);
            }
        }
        const SLAB_SIZE: usize = 64 << 10;
        let cap = SLAB_SIZE.max(bytes);
        // Probe upwards from `code_ptr` in 64 KiB steps so `slab - code_ptr` is a positive 32-bit RVA.
        let start = (code_ptr + 0x1_0000) & !0xFFFF;
        let mut base_ptr = std::ptr::null_mut();
        for step in 0..4096usize {
            let hint = start.wrapping_add(step * 0x10_0000);
            if hint < code_ptr || hint - code_ptr > (u32::MAX as usize - cap) {
                break;
            }
            // SAFETY: probing an aligned address hint for a fresh anonymous RW slab.
            let p = unsafe {
                VirtualAlloc(
                    hint as *const _,
                    cap,
                    MEM_RESERVE | MEM_COMMIT,
                    PAGE_READWRITE,
                )
            };
            if !p.is_null() {
                let addr = p as usize;
                if addr >= code_ptr && addr - code_ptr <= (u32::MAX as usize - cap) {
                    base_ptr = p as *mut u8;
                    break;
                }
            }
        }
        if base_ptr.is_null() {
            return Err("cannot reserve Windows x64 SEH unwind slab near JIT code".into());
        }
        slabs.push((base_ptr as usize, bytes, cap));
        Ok(base_ptr)
    };
    for (func, code_len, info) in unwind.drain(..) {
        if code_len == 0 {
            continue;
        }
        let code_ptr = module.get_finalized_function(func) as usize;
        let xdata_len = info.emit_size();
        let entry_size = std::mem::size_of::<IMAGE_RUNTIME_FUNCTION_ENTRY>();
        let total = ((entry_size + 3) & !3) + xdata_len;
        let slot = alloc_near(&mut slabs, code_ptr, total)?;
        let xdata_off = (entry_size + 3) & !3;
        // SAFETY: `slot` points to `total` writable bytes in a process-lifetime slab within +4 GiB
        // of `code_ptr`, holding one `IMAGE_RUNTIME_FUNCTION_ENTRY` followed by `UNWIND_INFO`.
        unsafe {
            let xdata_ptr = slot.add(xdata_off);
            info.emit(std::slice::from_raw_parts_mut(xdata_ptr, xdata_len));
            let rt_ptr = slot as *mut IMAGE_RUNTIME_FUNCTION_ENTRY;
            rt_ptr.write(IMAGE_RUNTIME_FUNCTION_ENTRY {
                BeginAddress: 0,
                EndAddress: code_len as u32,
                Anonymous: IMAGE_RUNTIME_FUNCTION_ENTRY_0 {
                    UnwindInfoAddress: (xdata_ptr as usize - code_ptr) as u32,
                },
            });
            RtlAddFunctionTable(rt_ptr, 1, code_ptr as u64);
        }
    }
    Ok(())
}

/// The `.eh_frame` sections of the frame descriptions `fdes` (under `cie`): one per function, its
/// CIE and its FDE alone, each ending with the zero-length entry. A section registered with
/// libgcc spans its FDEs' hull, and a batch's functions need not be contiguous: code memory comes
/// in chunks, which other threads' batches interleave; libgcc's b-tree of registered frames must
/// not hold overlapping ranges (with 16 REPL sessions of one server compiling at once, a NULL
/// child in `btree_insert` and heap corruption crashed every run). Functions never overlap.
fn eh_frame_sections(
    cie: &cranelift_codegen::gimli::write::CommonInformationEntry,
    fdes: Vec<cranelift_codegen::gimli::write::FrameDescriptionEntry>,
) -> Result<Vec<Vec<u8>>, String> {
    use cranelift_codegen::gimli::write::{EhFrame, EndianVec, FrameTable};
    fdes.into_iter()
        .map(|fde| {
            let mut table = FrameTable::default();
            let cie_id = table.add_cie(cie.clone());
            table.add_fde(cie_id, fde);
            let mut eh = EhFrame(EndianVec::new(
                cranelift_codegen::gimli::RunTimeEndian::Little,
            ));
            table.write_eh_frame(&mut eh).map_err(|e| e.to_string())?;
            let mut bytes = eh.0.into_vec();
            bytes.extend_from_slice(&[0; 4]);
            Ok(bytes)
        })
        .collect()
}

/// Registers the frame descriptions `fdes` (under `cie`) with the system unwinder, for the life
/// of the process (`__register_frame`), each function on its own ([`eh_frame_sections`]).
#[cfg(not(windows))]
fn register_fdes(
    cie: &cranelift_codegen::gimli::write::CommonInformationEntry,
    fdes: Vec<cranelift_codegen::gimli::write::FrameDescriptionEntry>,
) -> Result<(), String> {
    unsafe extern "C" {
        fn __register_frame(begin: *const u8);
    }
    for bytes in eh_frame_sections(cie, fdes)? {
        let bytes: &'static [u8] = Box::leak(bytes.into_boxed_slice());
        // libgcc takes the section; macOS's unwinder (libunwind) the FDE.
        let start = if cfg!(target_vendor = "apple") {
            fde_offsets(bytes).first().copied().unwrap_or(0)
        } else {
            0
        };
        // SAFETY: a well-formed `.eh_frame` section, or its FDE, that lives as long as the
        // process.
        unsafe { __register_frame(bytes[start..].as_ptr()) };
    }
    Ok(())
}

/// The offsets of the FDEs of the `.eh_frame` section `eh`: its entries (a 4-byte length, then
/// that many bytes) whose CIE pointer, their first word, is not 0 (a CIE's), up to the
/// zero-length terminator.
fn fde_offsets(eh: &[u8]) -> Vec<usize> {
    let word = |o: usize| {
        eh.get(o..o + 4)
            .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
    };
    let mut out = Vec::new();
    let mut off = 0;
    while let (Some(len), Some(id)) = (word(off), word(off + 4)) {
        if len == 0 {
            break;
        }
        if id != 0 {
            out.push(off);
        }
        off += 4 + len as usize;
    }
    out
}

struct Translator<'a, 'b> {
    jit: &'b mut Jit,
    b: FunctionBuilder<'a>,
    vars: FxMap<VarId, (Variable, ir::Type)>,
    self_id: FnId,
    params: Vec<Param>,
    /// The block a self tail call jumps to.
    header: Option<ir::Block>,
    callees: FxMap<Name, Callee>,
    /// The definitions of the function's variables that versioning reads (spec 015 FR46).
    defs: FxMap<VarId, NatDef>,
    /// What the code being emitted knows of its variables (the block's [`Facts`]).
    facts: Facts,
    /// spec 047 FR3: the ranges of the function's natural numbers.
    ranges: crate::facts::FnRanges,
    /// spec 047 FR7: a self-recursive function's loop compiled twice: the guards that send each
    /// iteration to the copy whose parameters are in their loop ranges, and that copy's ranges.
    versions: Option<(crate::facts::LoopGuards, crate::facts::FnRanges)>,
    /// spec 015 FR2: the heartbeats counted in the current straight-line run and not charged yet
    /// ([`Translator::flush_heartbeats`]).
    hb: u64,
    /// The object to be made next is one of [`Jit::cells`].
    in_cell: bool,
    /// The instructions versioning duplicated in the function so far (spec 015 FR46), at most
    /// [`MAX_VERSIONED`].
    versioned: usize,
    /// spec 046 FR3: the constructors this function returns in registers (an internal entry's),
    /// never allocated.
    virt: crate::code::FxSet<VarId>,
    /// spec 046 FR3: the values held in registers rather than as objects: those constructors, and
    /// the results of calls of internal entries that are only taken apart; their tag and fields.
    multi: FxMap<VarId, (ir::Value, Vec<ir::Value>)>,
    /// spec 015 FR57: each data object's and function's reference in the function being built,
    /// declared once ([`Translator::data_addr`], [`Translator::func_ref`]), so that every read of
    /// one symbol's address is one value: a reference declared per read made each read's address a
    /// value of its own, which the optimizer hoisted out of the function's loop one by one.
    /// spec 048 FR1: the calls that ended this function's frame, for the dump of its IR.
    jumps: Vec<VarId>,
    gvs: FxMap<cranelift_module::DataId, ir::GlobalValue>,
    frefs: FxMap<FuncId, ir::FuncRef>,
}

/// spec 047 FR3, FR7: the ranges of the natural numbers of the function `name` (parameters
/// `params`, body `body`); and, for a self-recursive function whose loop keeps parameters small,
/// the guards of its second copy and that copy's ranges, when the copy leaves out more tag tests.
fn ranges_of(
    env: &dyn JitEnv,
    name: &Name,
    params: &[Param],
    body: &FnBody,
) -> (
    crate::facts::FnRanges,
    Option<(crate::facts::LoopGuards, crate::facts::FnRanges)>,
) {
    use crate::facts::{self, Range};
    // (each callee once: the analysis visits a call once per round)
    let known = std::cell::RefCell::new(FxMap::<Name, Option<Arc<str>>>::default());
    let symbols = |f: &Name| {
        let mut known = known.borrow_mut();
        if let Some(x) = known.get(f) {
            return x.clone();
        }
        let x: Option<Arc<str>> = env.signature(f).and_then(|d| d.c_function().map(Arc::from));
        known.insert(f.clone(), x.clone());
        x
    };
    let slow = facts::analyze(params, body, &symbols);
    let versions = facts::loop_guards(name, params, body, &symbols).and_then(|guards| {
        let pr: Vec<Range> = (guards.params.iter())
            .map(|g| g.unwrap_or(Range::ANY))
            .collect();
        let fast = facts::analyze_assuming(params, &pr, &guards.assumed(), body, &symbols);
        let small = |r| facts::small_nat_ops(body, r, &symbols);
        (small(&fast) > small(&slow)).then_some((guards, fast))
    });
    (slow, versions)
}

/// Join points in scope: their block and parameters.
type JpScope = FxMap<JoinPointId, (ir::Block, Vec<VarId>)>;

/// What the code knows of its variables where it runs: a block's, inherited by the blocks it
/// queues.
#[derive(Clone, Default)]
struct Facts {
    /// spec 015 FR42: the variables whose constructor is known (Lean's RC pass's `ctorInfo`,
    /// `ExplicitRC.addDec`), with that constructor's number of object fields and the second half of its
    /// objects' header: one a heap constructor made (`ctor`, `reuse`), and a `case`'s discriminant in
    /// its constructor's alternative. A `setTag` takes its variable out: the object is another
    /// constructor's then, with another header even where the number of fields is the same.
    ctors: FxMap<VarId, (u32, u32)>,
    /// spec 015 FR46: the variables known to be small natural numbers, each with its headroom
    /// `h`: the number plus `h` is still small (at most `LEAN_MAX_SMALL_NAT`).
    small: FxMap<VarId, u64>,
    /// spec 047 FR11: the ranges a case alternative knows of its comparison's operands, over the
    /// function's ([`Translator::ranges`]).
    ranges: FxMap<VarId, crate::facts::Range>,
    /// spec 015 FR48: the variables bound to a constant this object computes once (its once cell
    /// and initializer), read where they are used rather than where they are bound.
    consts: FxMap<VarId, Name>,
    /// spec 015 FR49: the small numbers this code boxed, each with the value it boxed, which their
    /// unboxing ([`Translator::unbox_small`]) gives back rather than shifting the box.
    unboxed: FxMap<ir::Value, ir::Value>,
    /// spec 015 FR49: the declared variables whose value is such a box, with the value it boxed:
    /// read in another block, a variable comes back as a new value (the block's parameter until
    /// the block is sealed), which [`Translator::get`] makes known as the same box.
    boxed_vars: FxMap<VarId, ir::Value>,
}

/// The most instructions versioning duplicates in one function (spec 015 FR46), as many as
/// inlining may add ([`inline`]'s growth bound): a version of an alternative is its body again,
/// and versions nest (a parser's bounds checks on one position after another), so a function's
/// code would otherwise double with each check's depth.
const MAX_VERSIONED: usize = 400;

/// spec 015 FR46: a variable's definition, as loop versioning reads it.
#[derive(Clone, Copy)]
enum NatDef {
    /// A natural number literal below 2^62.
    Lit(u64),
    /// `Nat.add a b`.
    Add(VarId, VarId),
    /// `Nat.decLe x y` or `Nat.decLt x y`: whether `x` is at most (below) `y`.
    Below(VarId),
}

/// spec 015 FR46: the operations on natural numbers that what is known of small ones simplifies.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NatOp {
    Add,
    DecLe,
    DecLt,
    DecEq,
    ByteGet,
}

/// The [`NatOp`] a call of `f` is, if any: by the C function it is ([`Signature::c_function`]).
fn nat_op(jit: &Jit, f: &Name) -> Option<NatOp> {
    match jit.env.signature(f)?.c_function()? {
        "lean_nat_add" => Some(NatOp::Add),
        "lean_nat_dec_le" => Some(NatOp::DecLe),
        "lean_nat_dec_lt" => Some(NatOp::DecLt),
        "lean_nat_dec_eq" => Some(NatOp::DecEq),
        "lean_byte_array_get" => Some(NatOp::ByteGet),
        _ => None,
    }
}

/// The [`NatDef`] of a variable bound to `e`, if any.
fn nat_def(jit: &Jit, e: &Expr) -> Option<NatDef> {
    match e {
        Expr::Lit(LitVal::Num(n), _) => n.to_u64().filter(|&k| k < 1 << 62).map(NatDef::Lit),
        Expr::Fap(f, ys) => {
            let [Arg::Var(x), y] = ys.as_slice() else {
                return None;
            };
            match (nat_op(jit, f)?, y) {
                (NatOp::Add, Arg::Var(y)) => Some(NatDef::Add(*x, *y)),
                (NatOp::DecLe | NatOp::DecLt, _) => Some(NatDef::Below(*x)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) const NOTRAP: MemFlagsData = MemFlagsData::trusted();

/// spec 015 FR38: the flag at `addr` saying a value computed once is there (a once-cell's state in
/// object code, a constant's cell in code compiled just in time), read with an acquire load: the
/// thread that computes the value publishes it with a release store of the flag, and only an
/// acquire load orders the value's load after the flag's on a weakly ordered processor (ARM64:
/// `ldar`; a plain load followed by a branch lets the value be read first, so a thread seeing the
/// flag set could read the value not yet written). On x86-64 it is the same `mov`.
pub(super) fn acquire_flag(
    b: &mut FunctionBuilder<'_>,
    ty: ir::Type,
    addr: ir::Value,
) -> ir::Value {
    b.ins().atomic_load(ty, NOTRAP, addr)
}

/// `LeanClosure`, the tag of closure objects.
const LEAN_CLOSURE_TAG: i64 = 245;

impl Translator<'_, '_> {
    fn declare_vars(&mut self, b: &FnBody) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, e) => {
                    self.var(*x, t);
                    if let Some(d) = nat_def(self.jit, e) {
                        self.defs.insert(*x, d);
                    }
                }
                Instr::Jdecl(_, xs, v) => {
                    for p in xs {
                        self.var(p.x, &p.ty);
                    }
                    self.declare_vars(v);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                self.declare_vars(a.body());
            }
        }
    }

    fn var(&mut self, x: VarId, t: &IrType) -> Variable {
        let ty = cl_ty(t);
        if let Some((v, _)) = self.vars.get(&x) {
            return *v;
        }
        let v = self.b.declare_var(ty);
        self.vars.insert(x, (v, ty));
        v
    }

    fn get(&mut self, x: VarId) -> ir::Value {
        if let Some(c) = self.facts.consts.get(&x).cloned()
            && let Some(v) = self.once_constant_value(&c)
        {
            return v;
        }
        let (v, _) = self.vars[&x];
        let r = self.b.use_var(v);
        if let Some(&n) = self.facts.boxed_vars.get(&x) {
            self.facts.unboxed.insert(r, n);
        }
        r
    }

    /// spec 015 FR49: notes that the declaration of `x` (bound once, read only where its
    /// declaration dominates) made `v`, a box of a known small number, for its reads in other
    /// blocks ([`Translator::get`]).
    fn note_boxed(&mut self, x: VarId, v: ir::Value) {
        if let Some(&n) = self.facts.unboxed.get(&v) {
            self.facts.boxed_vars.insert(x, n);
        }
    }

    fn set(&mut self, x: VarId, val: ir::Value) {
        let (v, _) = self.vars[&x];
        self.b.def_var(v, val);
    }

    fn arg(&mut self, a: &Arg) -> ir::Value {
        match a {
            Arg::Var(x) => self.get(*x),
            Arg::Erased => self.b.ins().iconst(types::I64, 1),
        }
    }

    /// spec 015 FR2: charges the heartbeats counted since the last charge in one call
    /// (`lean_inc_heartbeat` for one; for more, `slean_ir_add_heartbeats` just in time and the
    /// object's helper in object code, [`Jit::heartbeats_helper`]): before every call that
    /// may run Lean code (which may read them) or leave the function, and before every branch,
    /// jump and return, so that each path charges exactly what it charged one heartbeat at a time,
    /// later in its straight-line run but never after anything that could see the difference.
    fn flush_heartbeats(&mut self) {
        match std::mem::take(&mut self.hb) {
            // spec 015 FR2: an executable's object charges no heartbeat (charging fewer than the
            // program compiled from C is allowed), and links only the static runtime and the
            // program's objects, which define no slean-ir entry.
            _ if self.jit.executable() => {}
            0 => {}
            1 => {
                self.c_call("lean_inc_heartbeat", &[], types::INVALID, &[]);
            }
            // An object's (a library's, a shim's): through its helper, which needs no slean-ir
            // entry ([`Jit::heartbeats_helper`]).
            n if self.jit.is_aot() => {
                let v = self.b.ins().iconst(types::I64, n as i64);
                match self.jit.heartbeats_helper() {
                    Ok(id) => {
                        let f = self.func_ref(id);
                        self.b.ins().call(f, &[v]);
                    }
                    Err(e) => interp::throw(e),
                }
            }
            n => {
                let v = self.b.ins().iconst(types::I64, n as i64);
                self.c_call(
                    "slean_ir_add_heartbeats",
                    &[types::I64],
                    types::INVALID,
                    &[v],
                );
            }
        }
    }

    /// spec 015 FR2: the body of an object's helper charging `n` heartbeats (its parameter): the
    /// runtime's `lean_add_heartbeats` when the process has it (slean's runtime, in its binaries,
    /// its static library and `libleanshared`; a weak reference, null elsewhere), else
    /// `lean_inc_heartbeat` `n` times (Lean's runtime).
    fn heartbeats_body(&mut self, n: ir::Value) {
        let mut sig = self.jit.m_ref().make_signature();
        sig.params.push(AbiParam::new(types::I64));
        let add = match self.jit.funcs.get("lean_add_heartbeats") {
            Some(&id) => id,
            None => {
                self.jit.means("lean_add_heartbeats", false);
                let id = self
                    .jit
                    .m()
                    .declare_function("lean_add_heartbeats", Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("lean_add_heartbeats: {e}")));
                self.jit.funcs.insert("lean_add_heartbeats".to_string(), id);
                id
            }
        };
        let add = self.func_ref(add);
        let addr = self.b.ins().func_addr(types::I64, add);
        let direct = self.b.create_block();
        let looped = self.b.create_block();
        let step = self.b.create_block();
        let done = self.b.create_block();
        let i = self.b.append_block_param(step, types::I64);
        self.b.ins().brif(addr, direct, &[], looped, &[]);
        self.b.switch_to_block(direct);
        let sig = self.b.import_signature(sig);
        self.b.ins().call_indirect(sig, addr, &[n]);
        self.b.ins().return_(&[]);
        self.b.switch_to_block(looped);
        let zero = self.b.ins().iconst(types::I64, 0);
        self.b.ins().jump(step, &[zero.into()]);
        self.b.switch_to_block(step);
        let more = self.b.ins().icmp(IntCC::UnsignedLessThan, i, n);
        let body = self.b.create_block();
        self.b.ins().brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        self.c_call("lean_inc_heartbeat", &[], types::INVALID, &[]);
        let next = self.b.ins().iadd_imm_s(i, 1);
        self.b.ins().jump(step, &[next.into()]);
        self.b.switch_to_block(done);
        self.b.ins().return_(&[]);
    }

    /// spec 015 FR54: the body of an object's helper raising the interpreter error `msg` (a C
    /// string of `len` bytes): `slean_ir_throw` when the process has it (slean's binaries and
    /// `libleanshared`, where an interpreter catches it; a weak reference, null elsewhere), else
    /// the runtime's panic with the message (`lean_internal_panic`), as a program with no
    /// interpreter ends.
    fn throw_body(&mut self, msg: ir::Value, len: ir::Value) {
        let mut sig = self.jit.m_ref().make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.params.push(AbiParam::new(types::I64));
        let throw = match self.jit.funcs.get("slean_ir_throw") {
            Some(&id) => id,
            None => {
                self.jit.means("slean_ir_throw", false);
                let id = self
                    .jit
                    .m()
                    .declare_function("slean_ir_throw", Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("slean_ir_throw: {e}")));
                self.jit.funcs.insert("slean_ir_throw".to_string(), id);
                id
            }
        };
        let throw = self.func_ref(throw);
        let addr = self.b.ins().func_addr(types::I64, throw);
        let raise = self.b.create_block();
        let panic = self.b.create_block();
        self.b.ins().brif(addr, raise, &[], panic, &[]);
        self.b.switch_to_block(raise);
        let sig = self.b.import_signature(sig);
        self.b.ins().call_indirect(sig, addr, &[msg, len]);
        self.b.ins().return_(&[]);
        self.b.switch_to_block(panic);
        self.c_call("lean_internal_panic", &[types::I64], types::INVALID, &[msg]);
        self.b.ins().return_(&[]);
    }

    fn rt(&mut self, name: &str) -> ir::FuncRef {
        let id = self.jit.rt[name];
        self.func_ref(id)
    }

    /// Function `id` in the function being built. In an executable's object (spec 017 DEC-10) it is
    /// colocated, called directly (`call rel32`, an `R_X86_64_PLT32` the link binds): the link binds
    /// every function the code names (the program's modules, its static runtime, spec 035 FR10, and
    /// the C library's through the PLT), where a call through the GOT loads its address first.
    pub(super) fn func_ref(&mut self, id: FuncId) -> ir::FuncRef {
        if let Some(&r) = self.frefs.get(&id) {
            return r;
        }
        let r = self.jit.m().declare_func_in_func(id, self.b.func);
        if self.jit.executable() {
            self.b.func.dfg.ext_funcs[r].colocated = true;
        }
        self.frefs.insert(id, r);
        r
    }

    /// A C function of the running process (resolved by symbol), with parameters `params` and
    /// result `ret` (`types::INVALID` for none).
    fn c_func(&mut self, name: &str, params: &[ir::Type], ret: ir::Type) -> ir::FuncRef {
        self.jit.means(name, false);
        let ext = |t: ir::Type| {
            if t == types::I8 || t == types::I16 {
                AbiParam::new(t).uext()
            } else {
                AbiParam::new(t)
            }
        };
        let mut sig = self.jit.m().make_signature();
        sig.params.extend(params.iter().map(|t| ext(*t)));
        if ret != types::INVALID {
            sig.returns.push(ext(ret));
        }
        let mut sym = name.to_string();
        if let Some(&id) = self.jit.funcs.get(name) {
            let known = self.jit.m_ref().declarations().get_function_decl(id);
            let known = &known.signature;
            if (&known.params, &known.returns) == (&sig.params, &sig.returns) {
                return self.func_ref(id);
            }
            // A function that the user exports under this name: the object is not written
            // ([`Jit::one_meaning`]). (No C function has a name with a dot.)
            sym.push('.');
        }
        let id = match self.jit.funcs.get(&sym) {
            Some(&id) => id,
            None => {
                let id = self
                    .jit
                    .m()
                    .declare_function(&sym, Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("{name}: {e}")));
                self.jit.funcs.insert(sym, id);
                id
            }
        };
        self.func_ref(id)
    }

    fn call_rt(&mut self, name: &str, args: &[ir::Value]) -> Option<ir::Value> {
        let f = self.rt(name);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c).first().copied()
    }

    /// Code that must not run: the interpreter's error `msg`, raised by the helper `rt` just in
    /// time and by `slean_ir_throw` in object files (object code stands in for the interpreter);
    /// in an executable's, the runtime's panic, as Lean's C backend has `unreachable` (spec 017
    /// DEC-10).
    fn panic_unreachable(&mut self, rt: &str, msg: &str) -> Result<(), String> {
        if self.jit.executable() {
            self.c_call("lean_internal_panic_unreachable", &[], types::INVALID, &[]);
        } else if self.jit.is_aot() {
            self.throw_in_object(msg)?;
        } else {
            self.call_rt(rt, &[]);
        }
        Ok(())
    }

    /// Raises the interpreter error `msg`: through the helper `slean_ir_rt_throw` just in time
    /// (the message stays in memory for the code's lifetime), through the object's helper in
    /// object files ([`Jit::throw_helper`]). An executable has no interpreter to raise it (its C code
    /// would not link): its module is not compiled, `msg` the error (spec 017 DEC-10).
    fn throw_in_object(&mut self, msg: &str) -> Result<(), String> {
        if self.jit.executable() {
            return Err(msg.to_string());
        }
        let len = self.b.ins().iconst(types::I64, msg.len() as i64);
        if !self.jit.is_aot() {
            let bytes: &'static str = Box::leak(msg.to_string().into_boxed_str());
            let p = self.b.ins().iconst(types::I64, bytes.as_ptr() as i64);
            self.call_rt("slean_ir_rt_throw", &[p, len]);
            return Ok(());
        }
        let data = self.jit.cstring(msg)?;
        let p = self.data_addr(data);
        // spec 015 FR54: through the object's helper, which names `slean_ir_throw` weakly.
        let helper = self.jit.throw_helper()?;
        let f = self.func_ref(helper);
        self.b.ins().call(f, &[p, len]);
        Ok(())
    }

    /// Calls the runtime's C function `name` (parameters `params`, result `ret`,
    /// `types::INVALID` for none).
    fn c_call(
        &mut self,
        name: &str,
        params: &[ir::Type],
        ret: ir::Type,
        args: &[ir::Value],
    ) -> Option<ir::Value> {
        let f = self.c_func(name, params, ret);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c).first().copied()
    }

    fn function(&mut self, body: &FnBody) -> Result<(), String> {
        let entry = self.b.create_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        let params = self.params.clone();
        for p in &params {
            self.var(p.x, &p.ty);
        }
        self.declare_vars(body);
        let name = name_of(self.self_id);
        let cps: Vec<VarId> = c_params(&params, false).iter().map(|p| p.x).collect();
        let block_params = self.b.block_params(entry).to_vec();
        if takes_array(&name, cps.len()) {
            let arr = block_params[0];
            for (i, x) in cps.iter().enumerate() {
                let v = self.b.ins().load(types::I64, NOTRAP, arr, (8 * i) as i32);
                self.set(*x, v);
            }
        } else {
            for (x, v) in cps.iter().zip(block_params) {
                self.set(*x, v);
            }
        }
        for p in &params {
            if matches!(p.ty, IrType::Void) {
                let v = self.b.ins().iconst(types::I64, 1);
                self.set(p.x, v);
            }
        }
        let header = self.b.create_block();
        self.b.ins().jump(header, &[]);
        self.b.switch_to_block(header);
        self.header = Some(header);
        let Some((guards, fast)) = self.versions.take() else {
            return self.loop_body(body);
        };
        // spec 047 FR7: the parameters in their loop ranges run the copy compiled with them,
        // whose self tail calls stay in it (they keep the parameters in range); any other run
        // starts in the plain copy, whose self tail calls come back to the guards.
        let fast_header = self.b.create_block();
        let slow_header = self.b.create_block();
        let ok = self.loop_guard(&guards);
        self.b.ins().brif(ok, fast_header, &[], slow_header, &[]);
        self.b.switch_to_block(fast_header);
        self.header = Some(fast_header);
        let slow = std::mem::replace(&mut self.ranges, fast);
        self.loop_body(body)?;
        self.ranges = slow;
        self.b.switch_to_block(slow_header);
        self.header = Some(header);
        self.loop_body(body)
    }

    /// The function's body from the current block, the start of a loop run (spec 015 FR12: a run
    /// counted).
    fn loop_body(&mut self, body: &FnBody) -> Result<(), String> {
        if let Some(counter) = self.jit.counter {
            self.count_run(counter);
        }
        let mut work: Vec<(ir::Block, &FnBody, JpScope, Facts)> = Vec::new();
        self.body(body, JpScope::default(), Facts::default(), &mut work)?;
        while let Some((blk, b, scope, facts)) = work.pop() {
            self.b.switch_to_block(blk);
            self.body(b, scope, facts, &mut work)?;
        }
        Ok(())
    }

    /// spec 047 FR7, FR11: whether each guarded parameter, and each guarded field of a parameter
    /// (read from the object where the body reads it first), is a scalar in its range (`box(lo)
    /// <= v <= box(hi)` on the tagged value, its tag bit set), as one boolean.
    fn loop_guard(&mut self, guards: &crate::facts::LoopGuards) -> ir::Value {
        let params = self.params.clone();
        let mut ok = self.b.ins().iconst(types::I8, 1);
        for (p, g) in params.iter().zip(&guards.params) {
            let Some(g) = g else { continue };
            let v = self.get(p.x);
            ok = self.in_range(ok, v, *g);
        }
        for f in &guards.fields {
            let o = self.get(f.obj);
            let v = self
                .b
                .ins()
                .load(types::I64, NOTRAP, o, (8 + 8 * f.field) as i32);
            ok = self.in_range(ok, v, f.range);
        }
        ok
    }

    /// `ok` and whether the boxed number `v` is a scalar in `g`.
    fn in_range(&mut self, ok: ir::Value, v: ir::Value, g: crate::facts::Range) -> ir::Value {
        use ir::condcodes::IntCC;
        let tag = self.b.ins().band_imm_u(v, 1);
        let tag = self.b.ins().icmp_imm_u(IntCC::NotEqual, tag, 0);
        let mut ok = self.b.ins().band(ok, tag);
        if let Some(gh) = g.hi {
            let hi =
                self.b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, v, (2 * gh + 1) as i64);
            ok = self.b.ins().band(ok, hi);
        }
        if g.lo > 0 {
            let lo = self.b.ins().icmp_imm_u(
                IntCC::UnsignedGreaterThanOrEqual,
                v,
                (2 * g.lo + 1) as i64,
            );
            ok = self.b.ins().band(ok, lo);
        }
        ok
    }

    /// spec 043 FR20, spec 017 FR72: tells of the read of field `i` of `o` ([`crate::field_reads`]) when `o`
    /// has a shape someone watches. No test where the code knows the second half of `o`'s header
    /// (`known`), another's: under a `case` on it, as every loop over a tree or a list is (binarytrees
    /// was 14% slower with one). Ahead-of-time code has none.
    fn tell_field_read(&mut self, o: ir::Value, i: u32, known: Option<u32>) {
        if self.jit.is_aot() {
            return;
        }
        let mut watched = None;
        for header in crate::field_reads::headers_to_test(i) {
            if known.is_some_and(|k| k != header) {
                continue;
            }
            // The header's second half.
            let (head, is) = watched.unwrap_or_else(|| {
                let head = self.b.ins().load(types::I32, NOTRAP, o, 4);
                (head, None)
            });
            let same = self
                .b
                .ins()
                .icmp_imm_u(IntCC::Equal, head, i64::from(header));
            let is = is.map_or(same, |is| self.b.ins().bor(is, same));
            watched = Some((head, Some(is)));
        }
        let Some((_, Some(is))) = watched else {
            return;
        };
        let told = self.b.create_block();
        let read = self.b.create_block();
        self.b.set_cold_block(told);
        self.b.ins().brif(is, told, &[], read, &[]);
        self.b.switch_to_block(told);
        let field = self.b.ins().iconst(types::I32, i64::from(i));
        self.call_rt("slean_ir_rt_field_read", &[o, field]);
        self.b.ins().jump(read, &[]);
        self.b.switch_to_block(read);
    }

    /// spec 015 FR12: counts a run (a call, or a loop iteration: the header is where self tail
    /// calls jump) in `counter`, and has the function's batch compiled again thoroughly at the
    /// [`tier2_runs`]th. The count is a plain load and store: a lost increment only delays it.
    fn count_run(&mut self, counter: &'static std::sync::atomic::AtomicU32) {
        let addr = self
            .b
            .ins()
            .iconst(types::I64, counter as *const _ as usize as i64);
        let n = self.b.ins().load(types::I32, NOTRAP, addr, 0);
        let n = self.b.ins().iadd_imm_u(n, 1);
        self.b.ins().store(NOTRAP, n, addr, 0);
        let hot = self
            .b
            .ins()
            .icmp_imm_u(ir::condcodes::IntCC::Equal, n, i64::from(tier2_runs()));
        let tier_up = self.b.create_block();
        let body = self.b.create_block();
        self.b.set_cold_block(tier_up);
        self.b.ins().brif(hot, tier_up, &[], body, &[]);
        self.b.switch_to_block(tier_up);
        let slot = self
            .jit
            .env
            .code(self.self_id)
            .and_then(|c| self.jit.entry_slot(&c))
            .map(EntrySlot::key);
        let own = self.b.ins().iconst(types::I64, slot.unwrap_or(0) as i64);
        let f = self.b.ins().iconst(types::I32, i64::from(self.self_id));
        let thorough = self.call_rt("slean_ir_rt_tier_up", &[own, f]).unwrap();
        // The rest of this run, and of its loop, in the thorough code: called with the parameters
        // as they are now (owned ones passed on, borrowed ones still held by this frame).
        let rest = self.b.create_block();
        self.b.set_cold_block(rest);
        self.b.ins().brif(thorough, rest, &[], body, &[]);
        self.b.switch_to_block(rest);
        let decl = self.jit.env.signature(&name_of(self.self_id));
        match (slot, decl) {
            (Some(slot), Some(decl)) => {
                let mut args = Vec::new();
                for p in decl.params() {
                    if !matches!(p.ty, IrType::Void) {
                        args.push(self.get(p.x));
                    }
                }
                let args = if takes_array(decl.name(), args.len()) {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                let sig = self.jit.signature(&decl, false);
                let sig = self.b.import_signature(sig);
                let cell = self.b.ins().iconst(types::I64, slot as i64);
                let target = self.b.ins().load(types::I64, NOTRAP, cell, 0);
                // Its slot read as empty: the rest of this run in this code.
                let call = self.b.create_block();
                self.b.ins().brif(target, call, &[], body, &[]);
                self.b.switch_to_block(call);
                let c = self.b.ins().call_indirect(sig, target, &args);
                let r = self.b.inst_results(c)[0];
                self.b.ins().return_(&[r]);
            }
            _ => {
                self.b.ins().jump(body, &[]);
            }
        }
        self.b.switch_to_block(body);
    }

    /// Emits `b` into the current block; nested bodies (join points, alternatives) are queued.
    fn body<'f>(
        &mut self,
        b: &'f FnBody,
        mut scope: JpScope,
        facts: Facts,
        work: &mut Vec<(ir::Block, &'f FnBody, JpScope, Facts)>,
    ) -> Result<(), String> {
        self.facts = facts;
        for (k, instr) in b.instrs.iter().enumerate() {
            match instr {
                Instr::Vdecl(x, t, e) => {
                    if let Expr::Fap(c, ys) = e
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && !ys.is_empty()
                        && intern(c) == self.self_id
                        && !self.passes_stack_object(ys)
                    {
                        // Self tail call: evaluate the arguments, then rebind the parameters.
                        self.jumps.push(*x);
                        let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                        let params = self.params.clone();
                        for (p, v) in params.iter().zip(vals) {
                            self.set(p.x, v);
                        }
                        let h = self.header.unwrap();
                        self.flush_heartbeats();
                        self.b.ins().jump(h, &[]);
                        return Ok(());
                    }
                    // spec 046 FR3: a constructor this internal entry returns in registers.
                    if let Expr::Ctor(i, ys) = e
                        && self.virt.contains(x)
                    {
                        let leaves = self.jit.mv_returns.as_ref().map_or(0, |l| l.leaves);
                        let mut vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                        while vals.len() < leaves {
                            vals.push(self.b.ins().iconst(types::I64, 1));
                        }
                        let tag = self.b.ins().iconst(types::I64, i.cidx as i64);
                        self.multi.insert(*x, (tag, vals));
                        continue;
                    }
                    if let Expr::Fap(c, ys) = e
                        && self.mv_call(b, k, *x, c, ys)?
                    {
                        if self.multi.contains_key(x) {
                            continue;
                        }
                        self.jumps.push(*x);
                        return Ok(());
                    }
                    if let Expr::Fap(c, ys) = e
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && self.tail_call(c, ys)?
                    {
                        self.jumps.push(*x);
                        return Ok(());
                    }
                    if let Expr::Ap(f, ys) = e
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && self.tail_apply(*f, ys)?
                    {
                        self.jumps.push(*x);
                        return Ok(());
                    }
                    if self.jit.alloc_charges.contains(x) {
                        self.hb += 1;
                    }
                    if let Expr::Ctor(i, ys) = e
                        && self.jit.stack_ctors.contains(x)
                    {
                        let v = self.stack_ctor(i, ys);
                        self.set(*x, v);
                        continue;
                    }
                    if let Expr::Fap(c, ys) = e
                        && ys.is_empty()
                        && self.once_constant(c)
                    {
                        // spec 015 FR48: read where it is used, so that a value only a cold path
                        // uses (`a[i]!`'s default, read when the index is out of bounds) costs the
                        // other paths nothing.
                        self.facts.consts.insert(*x, c.clone());
                        continue;
                    }
                    if let Some(v) = self.small_nat_op(*x, e) {
                        self.set(*x, v);
                        self.note_boxed(*x, v);
                        continue;
                    }
                    self.in_cell = self.jit.cells.contains(x);
                    let v = self.expr(e, t)?;
                    self.set(*x, v);
                    self.note_boxed(*x, v);
                    if let Expr::Ctor(i, _) | Expr::Reuse(_, i, _, _) = e
                        && i.is_ref()
                    {
                        let header = crate::field_reads::header_of(i);
                        self.facts.ctors.insert(*x, (i.size, header));
                    }
                }
                Instr::Jdecl(j, xs, v) => {
                    let blk = self.b.create_block();
                    // spec 046 FR15: in its own scope too: an inlined loop's body jumps back to it.
                    scope.insert(*j, (blk, xs.iter().map(|p| p.x).collect()));
                    work.push((blk, v, scope.clone(), self.facts.clone()));
                }
                Instr::Set(x, i, y) => {
                    let o = self.get(*x);
                    let v = self.arg(y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i) as i32);
                }
                Instr::SetTag(x, c) => {
                    // Another constructor of the type, whose object fields may be others.
                    self.facts.ctors.remove(x);
                    let o = self.get(*x);
                    let v = self.b.ins().iconst(types::I8, *c as i64);
                    self.b.ins().store(NOTRAP, v, o, 7);
                }
                Instr::USet(x, i, y) => {
                    let o = self.get(*x);
                    let v = self.get(*y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i) as i32);
                }
                Instr::SSet(x, i, off, y, _) => {
                    let o = self.get(*x);
                    let v = self.get(*y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i + off) as i32);
                }
                // spec 015 FR46: a small number has no reference count.
                // spec 046 FR3: a value held in registers is exclusive: its `dec` releases its
                // fields, its `del` has no object to free.
                Instr::Dec { x, n, .. } if self.multi.contains_key(x) => {
                    let leaves = self.multi[x].1.clone();
                    for _ in 0..*n {
                        for &l in &leaves {
                            self.dec(l, true);
                        }
                    }
                }
                Instr::Del(x) if self.multi.contains_key(x) => {}
                Instr::Inc { x, .. } if self.multi.contains_key(x) => {
                    return Err(format!("inc of x_{x} held in registers"));
                }
                Instr::Inc { x, .. } if self.facts.small.contains_key(x) => {}
                Instr::Inc { x, n, check, .. } => {
                    let o = self.get(*x);
                    self.inc(o, *n, *check);
                }
                Instr::Dec { x, n, check, .. } => {
                    if self.jit.stack_checks.contains(x) {
                        // spec 015 FR25 (SLEAN_DEBUG=stack-sentinel): the constructor the
                        // escape analysis would keep on the stack must be exclusive here.
                        let o = self.get(*x);
                        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
                        let bad = self.b.ins().icmp_imm_s(IntCC::NotEqual, rc, 1);
                        let report = self.b.create_block();
                        let ok = self.b.create_block();
                        self.b.set_cold_block(report);
                        self.b.ins().brif(bad, report, &[], ok, &[]);
                        self.b.switch_to_block(report);
                        self.c_call("slean_ir_rt_stack_escape", &[], types::INVALID, &[]);
                        self.b.ins().jump(ok, &[]);
                        self.b.switch_to_block(ok);
                    }
                    match self.facts.ctors.get(x) {
                        // spec 015 FR46: a small number has no reference count.
                        _ if self.facts.small.contains_key(x) => {}
                        Some(&(objs, _)) if *n == 1 && self.jit.inline_rc => {
                            let o = self.get(*x);
                            self.dec_ref_known(o, objs);
                        }
                        _ => {
                            for _ in 0..*n {
                                let o = self.get(*x);
                                self.dec(o, *check);
                            }
                        }
                    }
                }
                Instr::Del(x) => {
                    // `lean_del_object`: the variable may hold a tagged scalar.
                    let o = self.get(*x);
                    let free = self.b.create_block();
                    let done = self.b.create_block();
                    let scalar = self.b.ins().band_imm_u(o, 1);
                    self.b.ins().brif(scalar, done, &[], free, &[]);
                    self.b.switch_to_block(free);
                    self.c_call("lean_free_object", &[types::I64], types::INVALID, &[o]);
                    self.b.ins().jump(done, &[]);
                    self.b.switch_to_block(done);
                }
            }
        }
        // spec 015 FR2: every path out of the run charges what it counted, before it branches,
        // jumps, returns or raises
        self.flush_heartbeats();
        match &b.term {
            Terminal::Ret(a) if self.jit.mv_returns.is_some() => {
                // spec 046 FR3: an internal entry returns its constructor's tag and fields.
                let Arg::Var(x) = a else {
                    return Err("an internal entry returning no constructor".into());
                };
                let (tag, leaves) = match self.multi.get(x).cloned() {
                    Some(held) => held,
                    // A constant's constructor ([`crate::conv::mv::constant_ctor`]): its object
                    // taken apart, its fields shared with the caller and the object released.
                    None => self.take_apart(*x),
                };
                self.flush_heartbeats();
                let mut vals = vec![tag];
                vals.extend(leaves);
                self.b.ins().return_(&vals);
            }
            Terminal::Ret(a) => {
                let v = self.arg(a);
                self.b.ins().return_(&[v]);
            }
            Terminal::Jmp(j, ys) => {
                let (blk, ps) = scope
                    .get(j)
                    .cloned()
                    .ok_or_else(|| format!("jump to unknown join point block_{j}"))?;
                let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                for (p, v) in ps.iter().zip(vals) {
                    self.set(*p, v);
                }
                self.b.ins().jump(blk, &[]);
            }
            Terminal::Case { x, x_ty, alts, .. } => {
                let held = self.multi.get(x).map(|(t, _)| *t);
                // What an alternative knows of the discriminant: its constructor (an object's).
                let object = held.is_none() && cl_ty(x_ty) == types::I64 && !x_ty.is_scalar();
                let facts_in: Vec<Facts> = alts
                    .iter()
                    .map(|a| {
                        let mut f = self.facts.clone();
                        if let Alt::Ctor(i, _) = a
                            && object
                            && i.is_ref()
                        {
                            let header = crate::field_reads::header_of(i);
                            f.ctors.insert(*x, (i.size, header));
                        }
                        f
                    })
                    .collect();
                // As Lean's C backend emits a case (`EmitC.emitCases`): two alternatives, the first
                // a constructor's, are one branch on its tag; otherwise a switch whose last
                // alternative is its default when it has none (`ensureHasDefault`). Its code trusts
                // the IR's tags as C's does: no check of a tag beyond the alternatives, no table
                // for two of them.
                // spec 046 FR12: alternatives that are the same code up to the names they bind,
                // and know the same of the discriminant, share one block (clang's tail merging
                // of C's identical cases), unless the alternatives learn something apart (a
                // comparison's outcome, FR46's versions).
                let version = self.versioned_sum(*x, x_ty);
                let apart = version.is_some() || self.ranges.comparison(*x).is_some();
                let knows = |a: &Alt| match a {
                    Alt::Ctor(i, _) if object && i.is_ref() => Some(i.size),
                    _ => None,
                };
                let rep: Vec<usize> = (0..alts.len())
                    .map(|k| {
                        (0..k)
                            .find(|&j| {
                                !apart
                                    && knows(&alts[j]) == knows(&alts[k])
                                    && crate::conv::alpha::alpha_eq(alts[j].body(), alts[k].body())
                            })
                            .unwrap_or(k)
                    })
                    .collect();
                let mut own: Vec<Option<ir::Block>> = vec![None; alts.len()];
                for (k, &r) in rep.iter().enumerate() {
                    if r == k {
                        own[k] = Some(self.b.create_block());
                    }
                }
                let blocks: Vec<ir::Block> = rep
                    .iter()
                    .map(|&r| own[r].expect("a representative's block"))
                    .collect();
                // spec 046 FR14: a case on an object tests whether it is a scalar first (a
                // constructor without fields is `lean_box(cidx)`, one with fields an object whose
                // tag is `cidx`), then the scalar's value or the object's tag among that kind's
                // alternatives only, the others going to the default: a kind with one
                // alternative and no default reads nothing more, a kind with none goes to the
                // default, and when there is no default (every constructor named) a kind no
                // alternative has is not tested for, nor a kind the discriminant's type excludes.
                if object && version.is_none() && !alts.is_empty() {
                    let v = self.get(*x);
                    let kind = |refs: bool| -> Vec<(u128, ir::Block)> {
                        alts.iter()
                            .zip(&blocks)
                            .filter_map(|(a, &blk)| match a {
                                Alt::Ctor(i, _) if i.is_ref() == refs => {
                                    Some((i.cidx as u128, blk))
                                }
                                _ => None,
                            })
                            .collect()
                    };
                    let default = alts
                        .iter()
                        .zip(&blocks)
                        .find_map(|(a, &blk)| matches!(a, Alt::Default(_)).then_some(blk));
                    let (objects, scalars) = (kind(true), kind(false));
                    match default {
                        // An `obj` is never a scalar, a `tagged` value always one.
                        _ if matches!(x_ty, IrType::Object)
                            && (default.is_some() || !objects.is_empty()) =>
                        {
                            self.dispatch_kind(v, false, &objects, default)
                        }
                        _ if matches!(x_ty, IrType::Tagged)
                            && (default.is_some() || !scalars.is_empty()) =>
                        {
                            self.dispatch_kind(v, true, &scalars, default)
                        }
                        None if objects.is_empty() => self.dispatch_kind(v, true, &scalars, None),
                        None if scalars.is_empty() => self.dispatch_kind(v, false, &objects, None),
                        _ => {
                            let (sb, ob) = (self.b.create_block(), self.b.create_block());
                            let scalar = self.b.ins().band_imm_u(v, 1);
                            self.b.ins().brif(scalar, sb, &[], ob, &[]);
                            self.b.switch_to_block(sb);
                            self.dispatch_kind(v, true, &scalars, default);
                            self.b.switch_to_block(ob);
                            self.dispatch_kind(v, false, &objects, default);
                        }
                    }
                } else {
                    let tag = if let Some(t) = held {
                        // spec 046 FR3: a value held in registers carries its tag
                        t
                    } else if object {
                        let v = self.get(*x);
                        self.obj_tag(v)
                    } else if matches!(cl_ty(x_ty), types::I64 | types::I32) {
                        self.get(*x)
                    } else {
                        let v = self.get(*x);
                        self.b.ins().uextend(types::I32, v)
                    };
                    // The last alternative is the default when none is (`ensureHasDefault`).
                    let last_is_default =
                        alts.len() >= 2 && !alts.iter().any(|a| matches!(a, Alt::Default(_)));
                    let mut entries = Vec::new();
                    let mut default = None;
                    for (k, (a, &blk)) in alts.iter().zip(&blocks).enumerate() {
                        match a {
                            Alt::Ctor(..) if last_is_default && k + 1 == alts.len() => {
                                default = Some(blk);
                            }
                            Alt::Ctor(i, _) => entries.push((i.cidx as u128, blk)),
                            Alt::Default(_) => {
                                if default.is_none() {
                                    default = Some(blk);
                                }
                            }
                        }
                    }
                    match default {
                        Some(d) => self.dispatch(tag, &entries, d),
                        None => {
                            let blk = self.b.create_block();
                            self.b.set_cold_block(blk);
                            self.dispatch(tag, &entries, blk);
                            self.b.switch_to_block(blk);
                            self.panic_unreachable(
                                "slean_ir_rt_incomplete_case",
                                "incomplete case",
                            )?;
                            self.b.ins().trap(ir::TrapCode::unwrap_user(1));
                        }
                    }
                }
                // spec 047 FR11: an alternative of a case on a comparison knows its outcome, in
                // both of FR46's versions.
                let mut facts_in = facts_in;
                if let Some((c, Arg::Var(l), Arg::Var(r))) = self.ranges.comparison(*x) {
                    let (rl, rr) = (
                        self.known(&Arg::Var(l)).range,
                        self.known(&Arg::Var(r)).range,
                    );
                    for (f, holds) in facts_in.iter_mut().zip(crate::facts::bool_alts(alts)) {
                        let Some(holds) = holds else { continue };
                        let (nl, nr) = crate::facts::refine(c, holds, rl, rr);
                        f.ranges.insert(l, nl);
                        f.ranges.insert(r, if l == r { nl } else { nr });
                    }
                }
                for (k, ((a, blk), f)) in alts.iter().zip(blocks).zip(facts_in).enumerate() {
                    if rep[k] != k {
                        continue;
                    }
                    match version {
                        // spec 015 FR46: where `a + k` is at most (below) a bound, the
                        // alternative runs in a version knowing `a` small with headroom `k` when
                        // that sum is small, in the general one otherwise.
                        Some((sum, base, k))
                            if matches!(a, Alt::Ctor(i, _) if i.cidx == 1)
                                && self.versioned + inline::size(a.body()) <= MAX_VERSIONED =>
                        {
                            self.versioned += inline::size(a.body());
                            self.b.switch_to_block(blk);
                            let sv = self.get(sum);
                            let small = self.b.ins().band_imm_u(sv, 1);
                            let known = self.b.create_block();
                            let general = self.b.create_block();
                            self.b.ins().brif(small, known, &[], general, &[]);
                            let mut kf = f.clone();
                            kf.small.insert(sum, 0);
                            let h = kf.small.get(&base).copied().unwrap_or(0).max(k);
                            kf.small.insert(base, h);
                            work.push((known, a.body(), scope.clone(), kf));
                            work.push((general, a.body(), scope.clone(), f));
                        }
                        _ => work.push((blk, a.body(), scope.clone(), f)),
                    }
                }
            }
            Terminal::Unreachable => {
                self.panic_unreachable("slean_ir_rt_unreachable", crate::code::UNREACHABLE)?;
                self.b.ins().trap(ir::TrapCode::unwrap_user(1));
            }
        }
        Ok(())
    }

    /// spec 046 FR12: a branch on `tag` to the blocks of `entries` (each a tag and its block),
    /// every other tag going to `otherwise`. As Lean's C backend emits a case
    /// (`EmitC.emitCases`), one entry is one branch on its tag, and its code trusts the IR's tags
    /// as C's does: no check of a tag beyond the alternatives; few runs of consecutive tags going
    /// to one block are a chain of range checks, as clang lowers such a switch, not a table.
    fn dispatch(&mut self, tag: ir::Value, entries: &[(u128, ir::Block)], otherwise: ir::Block) {
        if let [(k, blk)] = entries {
            let is = self.b.ins().icmp_imm_u(IntCC::Equal, tag, *k as i64);
            self.b.ins().brif(is, *blk, &[], otherwise, &[]);
            return;
        }
        let mut sw = Switch::new();
        for &(k, blk) in entries {
            if !sw.entries().contains_key(&k) {
                sw.set_entry(k, blk);
            }
        }
        let runs = tag_runs(sw.entries(), otherwise);
        if runs.len() <= MAX_RANGE_CHECKS + 1 {
            for &(last, blk) in &runs[..runs.len() - 1] {
                let next = self.b.create_block();
                let within =
                    self.b
                        .ins()
                        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, tag, last as i64);
                self.b.ins().brif(within, blk, &[], next, &[]);
                self.b.switch_to_block(next);
            }
            let (_, rest) = runs[runs.len() - 1];
            self.b.ins().jump(rest, &[]);
        } else {
            sw.emit(&mut self.b, tag, otherwise);
        }
    }

    /// spec 046 FR14: the branch of a case on the object `v` among the alternatives of one kind
    /// (`entries`): scalars (`scalar`, told apart by their value) or objects (by their tag, read
    /// only when it tells something), the others going to `default`; without one, `entries` are
    /// every constructor of that kind, the last taking what the others do not.
    fn dispatch_kind(
        &mut self,
        v: ir::Value,
        scalar: bool,
        entries: &[(u128, ir::Block)],
        default: Option<ir::Block>,
    ) {
        let (rest, otherwise) = match default {
            Some(d) => (entries, d),
            None => {
                let (&(_, last), rest) = entries.split_last().expect("a kind with an alternative");
                (rest, last)
            }
        };
        if rest.iter().all(|&(_, b)| b == otherwise) {
            self.b.ins().jump(otherwise, &[]);
            return;
        }
        // 32 bits: a `Switch` on a 64-bit value first tests that it fits a jump table's index.
        let tag = if scalar {
            let u = self.b.ins().ushr_imm_u(v, 1);
            self.b.ins().ireduce(types::I32, u)
        } else {
            self.b.ins().uload8(types::I32, NOTRAP, v, 7)
        };
        self.dispatch(tag, rest, otherwise);
    }

    /// `lean_obj_tag`.
    fn obj_tag(&mut self, o: ir::Value) -> ir::Value {
        let scalar = self.b.ins().band_imm_u(o, 1);
        let unboxed = self.b.ins().ushr_imm_u(o, 1);
        let ptr_blk = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b
            .ins()
            .brif(scalar, join, &[unboxed.into()], ptr_blk, &[]);
        self.b.switch_to_block(ptr_blk);
        let t = self.b.ins().uload8(types::I64, NOTRAP, o, 7);
        self.b.ins().jump(join, &[t.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_inc_n` (`check`: `o` may be a tagged scalar) for a constant `n` (at most
    /// `LEAN_RC_INC_MAX`): inline, or a call of the shared helper in a large JIT batch
    /// ([`Jit::inline_rc`]).
    fn inc(&mut self, o: ir::Value, n: u32, check: bool) {
        if check && self.is_boxed_scalar_const(o) {
            return;
        }
        if !self.jit.inline_rc
            && let Some(h) = rc_helpers()
        {
            let f = self
                .b
                .ins()
                .iconst(types::I64, if check { h.inc_checked } else { h.inc } as i64);
            let nv = self.b.ins().iconst(types::I32, n as i64);
            let sig = self
                .b
                .import_signature(rc_signature(self.jit.m_ref(), true));
            self.b.ins().call_indirect(sig, f, &[o, nv]);
            return;
        }
        emit_inc(&mut self.b, o, RcAmount::Const(n), check);
    }

    /// spec 015 FR63: whether `o` is a constant boxed scalar (an `iconst` with its low bit set),
    /// whose reference count `lean_inc` and `lean_dec` leave alone: their scalar test is then
    /// known, and its blocks go.
    fn is_boxed_scalar_const(&self, o: ir::Value) -> bool {
        let dfg = &self.b.func.dfg;
        match dfg.value_def(o) {
            ir::ValueDef::Result(inst, 0) => matches!(
                dfg.insts[inst],
                ir::InstructionData::UnaryImm { opcode: ir::Opcode::Iconst, imm }
                    if imm.bits() & 1 == 1
            ),
            _ => false,
        }
    }

    /// spec 047 FR15: whether the 64-bit value `v` has its top bit clear (it is at most
    /// `LEAN_MAX_SMALL_NAT`), as the instructions making it show: a non-negative constant, a mask
    /// with such a value (Cranelift's `band_imm_u` is a constant and a `band`), a right shift by a
    /// constant amount of at least one, a zero extension.
    pub(super) fn top_bit_clear(&self, v: ir::Value) -> bool {
        self.top_bit_clear_at(v, 4)
    }

    fn top_bit_clear_at(&self, v: ir::Value, depth: u32) -> bool {
        use ir::{InstructionData as I, Opcode as O};
        let dfg = &self.b.func.dfg;
        let ir::ValueDef::Result(inst, 0) = dfg.value_def(v) else {
            return false;
        };
        let constant = |x: ir::Value| match dfg.value_def(x) {
            ir::ValueDef::Result(i, 0) => match dfg.insts[i] {
                I::UnaryImm {
                    opcode: O::Iconst,
                    imm,
                } => Some(imm.bits()),
                _ => None,
            },
            _ => None,
        };
        match dfg.insts[inst] {
            I::UnaryImm {
                opcode: O::Iconst,
                imm,
            } => imm.bits() >= 0,
            I::Unary {
                opcode: O::Uextend, ..
            } => true,
            I::Binary {
                opcode: O::Band,
                args,
            } => {
                depth > 0
                    && (self.top_bit_clear_at(args[0], depth - 1)
                        || self.top_bit_clear_at(args[1], depth - 1))
            }
            I::Binary {
                opcode: O::Ushr,
                args,
            } => constant(args[1]).is_some_and(|c| c & 63 != 0),
            _ => false,
        }
    }

    /// spec 015 FR63: emits `f`'s code as part of a cold path: every block it creates is cold
    /// too. A cold block's `lean_inc` (`lean_array_get_panic`'s default value's) made blocks of
    /// its own, not cold, so the call after it was laid out in the hot code.
    pub(super) fn cold_code<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let first = self.b.func.dfg.num_blocks();
        let r = f(self);
        for i in first..self.b.func.dfg.num_blocks() {
            self.b
                .set_cold_block(cranelift_codegen::entity::EntityRef::new(i));
        }
        r
    }

    /// `lean_dec` (`check`: `o` may be a tagged scalar): inline, or a call of the shared helper
    /// in a large JIT batch ([`Jit::inline_rc`]).
    fn dec(&mut self, o: ir::Value, check: bool) {
        if check && self.is_boxed_scalar_const(o) {
            return;
        }
        if !self.jit.inline_rc
            && let Some(h) = rc_helpers()
        {
            let f = self
                .b
                .ins()
                .iconst(types::I64, if check { h.dec_checked } else { h.dec } as i64);
            let sig = self
                .b
                .import_signature(rc_signature(self.jit.m_ref(), false));
            self.b.ins().call_indirect(sig, f, &[o]);
            return;
        }
        let cold = self.c_func("lean_dec_ref_cold", &[types::I64], types::INVALID);
        emit_dec(&mut self.b, o, check, cold);
    }

    /// spec 015 FR46: for a `case` on `c`, a `Bool` saying that `a + k` is at most (below) a
    /// bound (`k` a literal), the sum, `a` and `k`. None where compiled code charges the
    /// interpreter's boxing (a library's object), whose calls of the operations count.
    /// spec 047 FR3: what is known of a natural number argument where the code runs: the
    /// function's range, the block's (FR11's refinements, FR46's small numbers) and literal.
    fn known(&self, a: &Arg) -> ops::Known {
        let mut range = self.ranges.arg(a);
        if let Arg::Var(x) = a {
            if let Some(r) = self.facts.ranges.get(x) {
                range = range.meet(*r);
            }
            if let Some(&h) = self.facts.small.get(x) {
                range = range.meet(crate::facts::Range::bounded(
                    0,
                    crate::facts::MAX_SMALL - h as u128,
                ));
            }
        }
        ops::Known {
            range,
            literal: self.ranges.literal(a),
        }
    }

    fn versioned_sum(&self, c: VarId, ty: &IrType) -> Option<(VarId, VarId, u64)> {
        if *ty != IrType::UInt8 {
            return None;
        }
        let NatDef::Below(sum) = *self.defs.get(&c)? else {
            return None;
        };
        // A sum already known small has only the known version.
        if self.facts.small.contains_key(&sum) {
            return None;
        }
        let NatDef::Add(a, b) = *self.defs.get(&sum)? else {
            return None;
        };
        match (self.defs.get(&a), self.defs.get(&b)) {
            (_, Some(NatDef::Lit(k))) => Some((sum, a, *k)),
            (Some(NatDef::Lit(k)), _) => Some((sum, b, *k)),
            _ => None,
        }
    }

    /// spec 015 FR46: `x := e` computed from what is known of small numbers, if it can be: a
    /// sum with a literal within an operand's headroom is one addition of the boxed forms (its
    /// result small, with the headroom left), a byte read at a small index only checks the
    /// bounds, and a comparison of two small numbers compares their boxed forms.
    fn small_nat_op(&mut self, x: VarId, e: &Expr) -> Option<ir::Value> {
        let Expr::Fap(f, ys) = e else {
            return None;
        };
        if self.facts.small.is_empty() {
            return None;
        }
        let op = nat_op(self.jit, f)?;
        let small = |t: &Self, a: &Arg| match a {
            Arg::Var(v) => t.facts.small.get(v).copied(),
            Arg::Erased => None,
        };
        let lit = |t: &Self, a: &Arg| match a {
            Arg::Var(v) => match t.defs.get(v) {
                Some(NatDef::Lit(k)) => Some(*k),
                _ => None,
            },
            Arg::Erased => None,
        };
        match (op, ys.as_slice()) {
            (NatOp::Add, [a, b]) => {
                let (base, k, h) = match (small(self, a), lit(self, b)) {
                    (Some(h), Some(k)) if k <= h => (a, k, h),
                    _ => match (lit(self, a), small(self, b)) {
                        (Some(k), Some(h)) if k <= h => (b, k, h),
                        _ => return None,
                    },
                };
                let v = self.arg(base);
                let r = self.b.ins().iadd_imm_s(v, 2 * k as i64);
                self.facts.small.insert(x, h - k);
                Some(r)
            }
            (NatOp::ByteGet, [arr, i]) if small(self, i).is_some() => {
                let (a, i) = (self.arg(arr), self.arg(i));
                Some(self.byte_array_get_small(a, i))
            }
            (NatOp::DecLe | NatOp::DecLt | NatOp::DecEq, [a, b])
                if small(self, a).is_some() && small(self, b).is_some() =>
            {
                let cc = match op {
                    NatOp::DecLe => IntCC::UnsignedLessThanOrEqual,
                    NatOp::DecLt => IntCC::UnsignedLessThan,
                    _ => IntCC::Equal,
                };
                let (a, b) = (self.arg(a), self.arg(b));
                Some(self.b.ins().icmp(cc, a, b))
            }
            _ => None,
        }
    }

    /// spec 015 FR42: `lean_dec_ref_known(o, objs)`, a heap object whose constructor has `objs`
    /// object fields: exclusive, each field's `lean_dec` and the object freed
    /// (`lean_free_object`) here; otherwise `lean_dec_ref`.
    fn dec_ref_known(&mut self, o: ir::Value, objs: u32) {
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        let excl = self.b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
        let free = self.b.create_block();
        let shared = self.b.create_block();
        let done = self.b.create_block();
        self.b.ins().brif(excl, free, &[], shared, &[]);
        self.b.switch_to_block(free);
        for i in 0..objs {
            let f = self.b.ins().load(types::I64, NOTRAP, o, (8 + 8 * i) as i32);
            self.dec(f, true);
        }
        self.c_call("lean_free_object", &[types::I64], types::INVALID, &[o]);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(shared);
        self.dec(o, false);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
    }

    /// `lean_alloc_ctor`: slean-rt's small-object allocator up to its bound
    /// ([`abi::LEAN_MAX_SMALL_OBJECT_SIZE`], spec 015 FR59), as `lean.h`'s small allocator.
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalar_sz: u32) -> ir::Value {
        let sz = 8 + 8 * objs as usize + scalar_sz as usize;
        let sz1 = sz.div_ceil(8) * 8;
        let o = if sz1 > abi::LEAN_MAX_SMALL_OBJECT_SIZE {
            // `lean_alloc_small_object` past the small allocator's sizes.
            self.hb += 1;
            let szv = self.b.ins().iconst(types::I64, sz1 as i64);
            self.c_call("lean_alloc_object", &[types::I64], types::I64, &[szv])
                .unwrap()
        } else {
            let szv = self.b.ins().iconst(types::I32, sz1 as i64);
            self.c_call(
                "lean_alloc_small_object_core",
                &[types::I32],
                types::I64,
                &[szv],
            )
            .unwrap()
        };
        if sz1 > sz {
            let zero = self.b.ins().iconst(types::I64, 0);
            self.b.ins().store(NOTRAP, zero, o, (sz1 - 8) as i32);
        }
        // spec 015 FR61: the header in two 32-bit stores of immediates (`lean_set_st_header`):
        // `m_rc` 1, then `m_cs_sz` the object's size (which the small allocator wrote already, and
        // `lean_alloc_object` leaves to its caller), `m_other` the fields and `m_tag` the tag.
        // One 64-bit store needs its immediate in a register first (binarytrees: 0.76% more
        // instructions than the three stores).
        let one = self.b.ins().iconst(types::I32, 1);
        self.b.ins().store(NOTRAP, one, o, 0);
        let rest = self.b.ins().iconst(
            types::I32,
            constructor_header_rest(tag, objs, sz1) as i32 as i64,
        );
        self.b.ins().store(NOTRAP, rest, o, 4);
        o
    }

    fn ctor(&mut self, i: &CtorInfo, ys: &[Arg]) -> ir::Value {
        if !i.is_ref() {
            return self.b.ins().iconst(types::I64, ((i.cidx as i64) << 1) | 1);
        }
        let o = self.alloc_ctor(i.cidx, i.size, i.usize * 8 + i.ssize);
        for (k, a) in ys.iter().enumerate() {
            let v = self.arg(a);
            self.b.ins().store(NOTRAP, v, o, (8 + 8 * k) as i32);
        }
        o
    }

    /// spec 015 FR25: constructor `i` in this function's stack frame, persistent (`m_rc` 0: `inc`/`dec`
    /// skip it, no callee takes it as exclusive), for the calls that never let it escape.
    fn stack_ctor(&mut self, i: &CtorInfo, ys: &[Arg]) -> ir::Value {
        let size = 8 + 8 * i.size;
        let slot = self.b.create_sized_stack_slot(ir::StackSlotData::new(
            ir::StackSlotKind::ExplicitSlot,
            size,
            3,
        ));
        let o = self.b.ins().stack_addr(types::I64, slot, 0);
        // The heartbeat the allocation would count (`lean_alloc_small`).
        self.hb += 1;
        let rc = self.b.ins().iconst(types::I32, 0);
        self.b.ins().store(NOTRAP, rc, o, 0);
        let cs = self.b.ins().iconst(types::I16, size as i64);
        self.b.ins().store(NOTRAP, cs, o, 4);
        let other = self.b.ins().iconst(types::I8, i.size as i64);
        self.b.ins().store(NOTRAP, other, o, 6);
        let t = self.b.ins().iconst(types::I8, i.cidx as i64);
        self.b.ins().store(NOTRAP, t, o, 7);
        for (k, a) in ys.iter().enumerate() {
            let v = self.arg(a);
            self.b.ins().store(NOTRAP, v, o, (8 + 8 * k) as i32);
        }
        o
    }

    fn is_exclusive(&mut self, o: ir::Value) -> ir::Value {
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        self.b.ins().icmp_imm_s(IntCC::Equal, rc, 1)
    }

    fn callee(&mut self, f: &Name) -> Result<Callee, String> {
        if let Some(c) = self.callees.get(f) {
            return Ok(c.clone());
        }
        let c = self.jit.callee(f, self.self_id)?;
        self.callees.insert(f.clone(), c.clone());
        Ok(c)
    }

    /// Converts a value of Cranelift type `ty` to slot bits (`u64`).
    fn slot_bits(&mut self, v: ir::Value, ty: ir::Type) -> ir::Value {
        match ty {
            types::I64 => v,
            types::I8 | types::I16 | types::I32 => self.b.ins().uextend(types::I64, v),
            types::F64 => self.b.ins().bitcast(types::I64, MemFlagsData::new(), v),
            types::F32 => {
                let i = self.b.ins().bitcast(types::I32, MemFlagsData::new(), v);
                self.b.ins().uextend(types::I64, i)
            }
            _ => unreachable!("type {ty}"),
        }
    }

    fn of_slot_bits(&mut self, v: ir::Value, ty: ir::Type) -> ir::Value {
        match ty {
            types::I64 => v,
            types::I8 | types::I16 | types::I32 => self.b.ins().ireduce(ty, v),
            types::F64 => self.b.ins().bitcast(types::F64, MemFlagsData::new(), v),
            types::F32 => {
                let i = self.b.ins().ireduce(types::I32, v);
                self.b.ins().bitcast(types::F32, MemFlagsData::new(), i)
            }
            _ => unreachable!("type {ty}"),
        }
    }

    /// The declaration `f` as compiled code passes it to the runtime (spec 015 FR75).
    fn named(&mut self, f: &Name) -> ir::Value {
        let f_id = self.jit.env.id(f);
        let d = match self.jit.named.get(&f_id) {
            Some(&d) => d,
            None => {
                // (not asked of an environment that does not give it now: spec 015 FR10)
                let given = self.jit.env.signature(f);
                let code = given.and_then(|_| interp::given(&*self.jit.env, f_id));
                // Never freed: the code refers to it.
                let d = Named::new(f_id, code, self.jit.caller.clone());
                let d: &'static Named = Box::leak(Box::new(d));
                self.jit.named.insert(f_id, d);
                d
            }
        };
        self.b
            .ins()
            .iconst(types::I64, std::ptr::from_ref(d) as i64)
    }

    fn handle(&mut self) -> ir::Value {
        let h = match &self.jit.backend {
            Backend::Jit { handle, .. } => *handle as i64,
            Backend::Aot(_) => unreachable!("interpreter trampolines are not in object files"),
        };
        self.b.ins().iconst(types::I64, h)
    }

    /// spec 046 FR3: the object `x` of a constructor without scalar fields, which this internal
    /// entry returns: its tag and its fields, each shared (`inc`), then `x` released, padded with
    /// tagged scalars to the layout's leaves; read from its header (`m_tag`, `m_other`), or its
    /// tag alone when `x` is a tagged scalar.
    fn take_apart(&mut self, x: VarId) -> (ir::Value, Vec<ir::Value>) {
        let leaves = self.jit.mv_returns.as_ref().map_or(0, |l| l.leaves);
        let o = self.get(x);
        let pad = self.b.ins().iconst(types::I64, 1);
        let object = self.b.create_block();
        let scalar = self.b.create_block();
        let join = self.b.create_block();
        let tag = self.b.append_block_param(join, types::I64);
        let vals: Vec<ir::Value> = (0..leaves)
            .map(|_| self.b.append_block_param(join, types::I64))
            .collect();
        let is_scalar = self.b.ins().band_imm_u(o, 1);
        self.b.ins().brif(is_scalar, scalar, &[], object, &[]);
        self.b.switch_to_block(scalar);
        let t = self.b.ins().ushr_imm_u(o, 1);
        let mut args: Vec<ir::BlockArg> = vec![t.into()];
        args.extend((0..leaves).map(|_| ir::BlockArg::from(pad)));
        self.b.ins().jump(join, &args);
        self.b.switch_to_block(object);
        let t8 = self.b.ins().load(types::I8, NOTRAP, o, 7);
        let t = self.b.ins().uextend(types::I64, t8);
        let n = self.b.ins().load(types::I8, NOTRAP, o, 6);
        let mut args: Vec<ir::BlockArg> = vec![t.into()];
        for i in 0..leaves {
            let has = self
                .b
                .ins()
                .icmp_imm_u(IntCC::UnsignedGreaterThan, n, i as i64);
            let field = self.b.create_block();
            let next = self.b.create_block();
            let v = self.b.append_block_param(next, types::I64);
            self.b.ins().brif(has, field, &[], next, &[pad.into()]);
            self.b.switch_to_block(field);
            let f = self.b.ins().load(types::I64, NOTRAP, o, (8 + 8 * i) as i32);
            self.inc(f, 1, true);
            self.b.ins().jump(next, &[f.into()]);
            self.b.switch_to_block(next);
            args.push(v.into());
        }
        self.dec(o, false);
        self.b.ins().jump(join, &args);
        self.b.switch_to_block(join);
        (tag, vals)
    }

    /// spec 046 FR3: `let x := f ys` (instruction `k` of `b`) for a function of the unit returning
    /// a constructor in registers: a jump to its internal entry when this internal entry returns
    /// the same layout and the call is in tail position; else a call of it binding `x` to the
    /// registers when `x` is only taken apart ([`crate::conv::mv::taken_apart`]). Whether it
    /// emitted either (`x` then held in registers, or the function's end).
    fn mv_call(
        &mut self,
        b: &FnBody,
        k: usize,
        x: VarId,
        f: &Name,
        ys: &[Arg],
    ) -> Result<bool, String> {
        if ys.is_empty() || intern(f) == self.self_id && k + 1 == b.instrs.len() {
            return Ok(false);
        }
        let Some((func, layout)) = self.jit.mv.get(&intern(f)).cloned() else {
            return Ok(false);
        };
        let Some(decl) = self.jit.env.signature(f) else {
            return Ok(false);
        };
        let same = self
            .jit
            .mv_returns
            .as_ref()
            .is_some_and(|l| l.leaves == layout.leaves);
        let tail = k + 1 == b.instrs.len()
            && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == x)
            && same
            && self.jit.stack_ctors.is_empty();
        if !tail && !crate::conv::mv::taken_apart(b, k, x, same) {
            return Ok(false);
        }
        let fr = self.func_ref(func);
        let args: Vec<ir::Value> = decl
            .params()
            .iter()
            .zip(ys)
            .filter(|(p, _)| !matches!(p.ty, IrType::Void))
            .map(|(_, a)| a)
            .collect::<Vec<_>>()
            .into_iter()
            .map(|a| self.arg(a))
            .collect();
        self.flush_heartbeats();
        if tail {
            self.b.ins().return_call(fr, &args);
            return Ok(true);
        }
        let c = self.b.ins().call(fr, &args);
        let rs = self.b.inst_results(c).to_vec();
        self.multi.insert(x, (rs[0], rs[1..].to_vec()));
        Ok(true)
    }

    /// spec 015 FR25: whether a call with the arguments `ys` takes an object of this frame's. The
    /// next turn of a loop builds its own in the same place, so such a self tail call stays a call,
    /// as in Lean's C, which releases the object after it.
    fn passes_stack_object(&self, ys: &[Arg]) -> bool {
        ys.iter()
            .any(|a| matches!(a, Arg::Var(y) if self.jit.stack_ctors.contains(y)))
    }

    /// spec 046 FR10: `let x := f ys; ret x`, the function's last instruction, as a jump to `f`
    /// (`return_call`), which reuses this function's frame, as C compilers do with Lean's C (a
    /// chain of such calls, mutual recursion through them included, runs in constant stack). Only
    /// from a function of the `tail` calling convention ([`Jit::tail_compatible`]) to another of
    /// the same result type, called directly; not from a function holding stack constructors
    /// (their objects live in this frame), nor where heartbeats are charged after the call.
    /// Whether it emitted the jump.
    fn tail_call(&mut self, f: &Name, ys: &[Arg]) -> Result<bool, String> {
        // (a call without arguments reads a constant)
        if ys.is_empty()
            || self.b.func.signature.call_conv != CallConv::Tail
            || !self.jit.stack_ctors.is_empty()
        {
            return Ok(false);
        }
        let Callee::Direct {
            func,
            decl,
            extern_c: false,
        } = self.callee(f)?
        else {
            return Ok(false);
        };
        let sig = self.jit.signature(&decl, false);
        if sig.call_conv != CallConv::Tail || sig.returns != self.b.func.signature.returns {
            return Ok(false);
        }
        let passed: Vec<&Arg> = decl
            .params()
            .iter()
            .zip(ys)
            .filter(|(p, _)| !matches!(p.ty, IrType::Void))
            .map(|(_, a)| a)
            .collect();
        // (arguments passed in an array on this frame's stack would not outlive the jump)
        if takes_array(decl.name(), passed.len()) {
            return Ok(false);
        }
        let fr = self.func_ref(func);
        let args: Vec<ir::Value> = passed.into_iter().map(|a| self.arg(a)).collect();
        self.flush_heartbeats();
        self.b.ins().return_call(fr, &args);
        Ok(true)
    }

    /// spec 046 FR10: `let x := f ys; ret x` for a closure `f`, the function's last instruction,
    /// as a jump to the closure's code when the call saturates it (`lean_apply_<n>`'s first case,
    /// done here): its fixed arguments and `ys` passed in registers (at most six in all, which the
    /// `tail` convention passes as System V does, whatever compiled the closure's code), the
    /// closure freed when this was its last reference, else its fixed arguments shared and its
    /// count decremented, as `lean_apply_<n>` does. Any other closure, or a boxed scalar (an erased
    /// function), goes to `lean_apply_<n>`. Only from a function of the `tail` convention
    /// returning an object, without stack constructors. Whether it emitted the call.
    fn tail_apply(&mut self, x: VarId, ys: &[Arg]) -> Result<bool, String> {
        let n = ys.len();
        if self.b.func.signature.call_conv != CallConv::Tail
            || !self.jit.stack_ctors.is_empty()
            || !(1..=6).contains(&n)
            || self.b.func.signature.returns != [AbiParam::new(types::I64)]
        {
            return Ok(false);
        }
        // spec 015 FR2: the closure's code may read the heartbeats
        self.flush_heartbeats();
        let mut args = vec![self.get(x)];
        args.extend(ys.iter().map(|a| self.arg(a)));
        let helper = self.jit.tail_apply_helper(n)?;
        let fr = self.func_ref(helper);
        self.b.ins().return_call(fr, &args);
        Ok(true)
    }

    /// spec 046 FR10: the body of the unit's helper applying a closure in tail position to `n`
    /// arguments (`params`: the closure, then them): a jump to the closure's code when the call
    /// saturates it and its code takes at most six arguments (its fixed arguments loaded, the
    /// closure freed when this was its last reference, else its fixed arguments shared and its
    /// count decremented, as `lean_apply_<n>` does); otherwise `lean_apply_<n>`.
    fn tail_apply_body(&mut self, n: usize, params: &[ir::Value]) {
        let f = params[0];
        let vals = &params[1..];
        let slow = self.b.create_block();
        let object = self.b.create_block();
        let scalar = self.b.ins().band_imm_u(f, 1);
        self.b.ins().brif(scalar, slow, &[], object, &[]);
        self.b.switch_to_block(object);
        let arity = self.b.ins().uload16(types::I32, NOTRAP, f, 16);
        let fixed = self.b.ins().uload16(types::I32, NOTRAP, f, 18);
        let needed = self.b.ins().iadd_imm_s(fixed, n as i64);
        let saturated = self.b.ins().icmp(IntCC::Equal, arity, needed);
        let dispatch = self.b.create_block();
        self.b.ins().brif(saturated, dispatch, &[], slow, &[]);
        self.b.switch_to_block(dispatch);
        let fun = self.b.ins().load(types::I64, NOTRAP, f, 8);
        let rc = self.b.ins().load(types::I32, NOTRAP, f, 0);
        let last = self.b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
        let cases: Vec<ir::Block> = (0..=6 - n).map(|_| self.b.create_block()).collect();
        let mut sw = Switch::new();
        for (j, blk) in cases.iter().enumerate() {
            sw.set_entry(j as u128, *blk);
        }
        sw.emit(&mut self.b, fixed, slow);
        for (j, blk) in cases.into_iter().enumerate() {
            self.b.switch_to_block(blk);
            let mut args: Vec<ir::Value> = (0..j)
                .map(|i| {
                    self.b
                        .ins()
                        .load(types::I64, NOTRAP, f, (24 + 8 * i) as i32)
                })
                .collect();
            let free = self.b.create_block();
            let share = self.b.create_block();
            let jump = self.b.create_block();
            self.b.ins().brif(last, free, &[], share, &[]);
            self.b.switch_to_block(free);
            self.c_call("lean_free_object", &[types::I64], types::INVALID, &[f]);
            self.b.ins().jump(jump, &[]);
            self.b.switch_to_block(share);
            for a in args.clone() {
                self.inc(a, 1, true);
            }
            self.dec(f, false);
            self.b.ins().jump(jump, &[]);
            self.b.switch_to_block(jump);
            args.extend(vals);
            let mut sig = self.jit.m_ref().make_signature();
            sig.call_conv = CallConv::Tail;
            sig.params = vec![AbiParam::new(types::I64); args.len()];
            sig.returns = vec![AbiParam::new(types::I64)];
            let sig = self.b.import_signature(sig);
            self.b.ins().return_call_indirect(sig, fun, &args);
        }
        self.b.switch_to_block(slow);
        let tys = vec![types::I64; params.len()];
        let r = self
            .c_call(&format!("lean_apply_{n}"), &tys, types::I64, params)
            .unwrap();
        self.b.ins().return_(&[r]);
    }

    fn full_app(&mut self, f: &Name, ys: &[Arg], t: &IrType) -> Result<ir::Value, String> {
        let callee = self.callee(f)?;
        // spec 015 FR2: a call that may read the heartbeats, or never return, comes after the run's
        // charges; a primitive emitted inline does neither
        if !matches!(callee, Callee::Inline { .. }) {
            self.flush_heartbeats();
        }
        match callee {
            Callee::Direct {
                func,
                decl,
                extern_c,
            } => {
                let fr = self.func_ref(func);
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void) || (extern_c && matches!(p.ty, IrType::Erased))
                    {
                        continue;
                    }
                    args.push(self.arg(a));
                }
                let args = if takes_array(decl.name(), args.len()) {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                self.flush_heartbeats();
                let c = self.b.ins().call(fr, &args);
                let r = self.b.inst_results(c)[0];
                Ok(r)
            }
            Callee::Inline { cname, decl } => {
                let mut args = Vec::new();
                let mut known = Vec::new();
                let array_get =
                    matches!(cname.as_str(), "lean_array_get" | "lean_array_get_borrowed");
                let mut default = None;
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void | IrType::Erased) {
                        continue;
                    }
                    match a {
                        // spec 015 FR48: `a[i]!`'s default, a constant computed once, read in the
                        // out-of-bounds path alone.
                        Arg::Var(v)
                            if array_get
                                && args.is_empty()
                                && self.facts.consts.contains_key(v) =>
                        {
                            default = Some(*v);
                            args.push(self.b.ins().iconst(types::I64, 0));
                        }
                        _ => args.push(self.arg(a)),
                    }
                    known.push(self.known(a));
                }
                let r = match default {
                    Some(v) => self.array_get(
                        ops::ArrayDefault::Var(v),
                        args[1],
                        args[2],
                        cname == "lean_array_get",
                        known[2].range.small(),
                    ),
                    None => self
                        .inline_extern(&cname, &args, &known)
                        .ok_or_else(|| format!("no inline code for `{cname}`"))?,
                };
                Ok(r)
            }
            Callee::Absolute {
                addr,
                decl,
                slot,
                direct,
            } => {
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void) {
                        continue;
                    }
                    args.push(self.arg(a));
                }
                let args = if takes_array(decl.name(), args.len()) {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                let sig = self.jit.signature(&decl, false);
                let sig = self.b.import_signature(sig);
                let Some(s) = slot else {
                    let target = self.b.ins().iconst(types::I64, addr as i64);
                    let c = self.b.ins().call_indirect(sig, target, &args);
                    return Ok(self.b.inst_results(c)[0]);
                };
                let cell = self.b.ins().iconst(types::I64, s as i64);
                let p = self.b.ins().load(types::I64, NOTRAP, cell, 0);
                let Some(func) = direct else {
                    // An empty slot: the address the function had when this code was compiled.
                    let known = self.b.ins().iconst(types::I64, addr as i64);
                    let empty = self.b.ins().icmp_imm_u(ir::condcodes::IntCC::Equal, p, 0);
                    let target = self.b.ins().select(empty, known, p);
                    let c = self.b.ins().call_indirect(sig, target, &args);
                    return Ok(self.b.inst_results(c)[0]);
                };
                // A function of this batch: its own code here while its slot is still empty.
                let indirect = self.b.create_block();
                let local = self.b.create_block();
                let join = self.b.create_block();
                self.b.set_cold_block(local);
                self.b.ins().brif(p, indirect, &[], local, &[]);
                self.b.switch_to_block(indirect);
                let c = self.b.ins().call_indirect(sig, p, &args);
                let r = self.b.inst_results(c)[0];
                let ty = self.b.func.dfg.value_type(r);
                self.b.append_block_param(join, ty);
                self.b.ins().jump(join, &[r.into()]);
                self.b.switch_to_block(local);
                let fr = self.func_ref(func);
                let c = self.b.ins().call(fr, &args);
                let r = self.b.inst_results(c)[0];
                self.b.ins().jump(join, &[r.into()]);
                self.b.switch_to_block(join);
                Ok(self.b.block_params(join)[0])
            }
            Callee::Boxed { func, decl } => {
                let fr = self.func_ref(func);
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    let v = self.arg(a);
                    let o = if p.ty.is_scalar() {
                        self.box_value(v, &p.ty)
                    } else {
                        if p.borrow {
                            // The wrapper owns its parameters and decrements originally borrowed
                            // ones after the call.
                            self.inc(v, 1, true);
                        }
                        v
                    };
                    args.push(o);
                }
                let args = if args.len() > abi::LEAN_CLOSURE_MAX_ARGS {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                let c = self.b.ins().call(fr, &args);
                let r = self.b.inst_results(c)[0];
                let ret = decl.result_type().clone();
                if ret.is_scalar() {
                    // This unboxing is not in the IR: consume the box.
                    let u = self.unbox_value(r, &ret);
                    self.dec(r, true);
                    Ok(u)
                } else {
                    Ok(r)
                }
            }
            Callee::Interp(decl) => {
                // Its entry slot, which holds its native code once it is compiled (spec 015
                // FR10): called directly then, through the interpreter before.
                let code = decl.ext().is_none() && !self.jit.is_aot();
                let slot = code
                    .then(|| self.jit.env.code(intern(f)))
                    .flatten()
                    .and_then(|c| self.jit.entry_slot(&c));
                let ty = cl_ty(t);
                let join = slot.map(|slot| {
                    let native = self.b.create_block();
                    let interp = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.append_block_param(join, ty);
                    let cell = self.b.ins().iconst(types::I64, slot.addr.as_ptr() as i64);
                    let p = self.b.ins().load(types::I64, NOTRAP, cell, 0);
                    self.b.ins().brif(p, native, &[], interp, &[]);
                    self.b.switch_to_block(native);
                    let mut args = Vec::new();
                    for (p, a) in decl.params().iter().zip(ys) {
                        if matches!(p.ty, IrType::Void) {
                            continue;
                        }
                        args.push(self.arg(a));
                    }
                    let args = if takes_array(decl.name(), args.len()) {
                        vec![self.spill(&args)]
                    } else {
                        args
                    };
                    let sig = self.jit.signature(&decl, false);
                    let sig = self.b.import_signature(sig);
                    let c = self.b.ins().call_indirect(sig, p, &args);
                    let r = self.b.inst_results(c)[0];
                    self.b.ins().jump(join, &[r.into()]);
                    self.b.switch_to_block(interp);
                    join
                });
                let mut slots = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    let v = self.arg(a);
                    slots.push(self.slot_bits(v, cl_ty(&p.ty)));
                }
                let arr = self.spill(&slots);
                let h = self.handle();
                let d = self.named(f);
                let r = self.call_rt("slean_ir_rt_call", &[h, d, arr]).unwrap();
                let r = self.of_slot_bits(r, ty);
                Ok(match join {
                    Some(join) => {
                        self.b.ins().jump(join, &[r.into()]);
                        self.b.switch_to_block(join);
                        self.b.block_params(join)[0]
                    }
                    None => r,
                })
            }
            Callee::Unresolved => {
                // Through the interpreter, which resolves the function when the call runs: the
                // arguments as the slot bits of their own types (those of the parameters).
                let mut slots = Vec::new();
                for a in ys {
                    let v = self.arg(a);
                    let ty = self.b.func.dfg.value_type(v);
                    slots.push(self.slot_bits(v, ty));
                }
                let arr = self.spill(&slots);
                let h = self.handle();
                let d = self.named(f);
                let r = self.call_rt("slean_ir_rt_call", &[h, d, arr]).unwrap();
                Ok(self.of_slot_bits(r, cl_ty(t)))
            }
            Callee::Missing(msg) | Callee::Unknown(msg) => {
                self.throw_in_object(&msg)?;
                // Not reached: the error unwinds.
                let ty = cl_ty(t);
                Ok(match ty {
                    types::F64 => self.b.ins().f64const(0.0),
                    types::F32 => self.b.ins().f32const(0.0),
                    _ => self.b.ins().iconst(ty, 0),
                })
            }
        }
    }

    /// Stores 64-bit values into a stack array and returns its address.
    fn spill(&mut self, vals: &[ir::Value]) -> ir::Value {
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (8 * vals.len().max(1)) as u32,
            3,
        ));
        for (i, v) in vals.iter().enumerate() {
            self.b
                .ins()
                .stack_store(types::I64, *v, slot, (8 * i) as i32);
        }
        self.b.ins().stack_addr(types::I64, slot, 0)
    }

    fn constant(&mut self, f: &Name, t: &IrType) -> Result<ir::Value, String> {
        // spec 015 FR2: computing a constant may run Lean code
        self.flush_heartbeats();
        if self.jit.is_aot() {
            return self.aot_constant(f, t);
        }
        let ty = cl_ty(t);
        // A constant whose declaration the environment does not give now (spec 015 FR10) is
        // computed by the interpreter, below, which finds its native variable if it has one and
        // raises the error when it is unknown.
        let given = self
            .jit
            .env
            .signature(f)
            .and_then(|_| self.jit.env.given(f));
        if let Some(code) = given {
            let p = native::of(&*self.jit.env, &code, Some(self.self_id), "jit").entry;
            if !p.is_null() && !self.jit.defined.contains_key(&intern(f)) {
                // A native constant: its global variable, initialized by its module.
                let addr = self.b.ins().iconst(types::I64, p as i64);
                return Ok(self.b.ins().load(ty, NOTRAP, addr, 0));
            }
        }
        // In a process running sessions, its value is the calling session's (spec 044 OQ1: it may
        // hold that session's `[init]` values), which the runtime keeps by session.
        if abi::session_hooks().is_some() {
            let h = self.handle();
            let d = self.named(f);
            let v = self.call_rt("slean_ir_rt_session_load", &[h, d]).unwrap();
            return Ok(self.of_slot_bits(v, ty));
        }
        // Otherwise its value is computed once, by the interpreter, into a cell of this code:
        // `[initialized, value]`.
        let cell = Box::into_raw(Box::new([0u64; 2])) as i64;
        let addr = self.b.ins().iconst(types::I64, cell);
        // spec 015 FR38: `load` stores the value, then the flag, with release stores
        let flag = acquire_flag(&mut self.b, types::I64, addr);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(flag, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let v = self.b.ins().load(types::I64, NOTRAP, addr, 8);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let h = self.handle();
        let d = self.named(f);
        let v = self.call_rt("slean_ir_rt_load", &[h, d, addr]).unwrap();
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        Ok(self.of_slot_bits(r, ty))
    }

    fn lit(&mut self, v: &LitVal, t: &IrType) -> Result<ir::Value, String> {
        if self.jit.is_aot() {
            return self.aot_lit(v, t);
        }
        // The interpreter's literal values: scalars as slot bits, objects persistent.
        let bits = crate::code::literal_bits(v, crate::code::ty(t)?)?;
        let ty = cl_ty(t);
        Ok(match ty {
            types::F64 => self.b.ins().f64const(f64::from_bits(bits)),
            types::F32 => self.b.ins().f32const(f32::from_bits(bits as u32)),
            _ => self.b.ins().iconst(ty, bits as i64),
        })
    }

    fn expr(&mut self, e: &Expr, t: &IrType) -> Result<ir::Value, String> {
        Ok(match e {
            Expr::Ctor(i, ys) => self.ctor(i, ys),
            Expr::Reset(n, x) => {
                let o = self.get(*x);
                let excl = self.is_exclusive(o);
                let yes = self.b.create_block();
                let no = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, types::I64);
                self.b.ins().brif(excl, yes, &[], no, &[]);
                self.b.switch_to_block(yes);
                // `lean_ctor_release` of the first `n` fields, each cleared before its value is
                // released (spec 015 FR45).
                for k in 0..*n {
                    let off = (8 + 8 * k) as i32;
                    let fld = self.b.ins().load(types::I64, NOTRAP, o, off);
                    let boxed0 = self.b.ins().iconst(types::I64, 1);
                    self.b.ins().store(NOTRAP, boxed0, o, off);
                    self.dec(fld, true);
                }
                self.b.ins().jump(join, &[o.into()]);
                self.b.switch_to_block(no);
                self.dec(o, false);
                let boxed0 = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(join, &[boxed0.into()]);
                self.b.switch_to_block(join);
                r
            }
            Expr::Reuse(x, i, upd, ys) => {
                let o = self.get(*x);
                let scalar = self.b.ins().band_imm_u(o, 1);
                let fresh = self.b.create_block();
                let reuse = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, types::I64);
                self.b.ins().brif(scalar, fresh, &[], reuse, &[]);
                self.b.switch_to_block(fresh);
                let n = self.ctor(i, ys);
                self.b.ins().jump(join, &[n.into()]);
                self.b.switch_to_block(reuse);
                if self.in_cell {
                    // spec 048 FR5: the heartbeat the allocation it replaces charged (a program may ask
                    // for them; a reuse of Lean's own compiler charges none, as in its C); and
                    // `m_other`, the number of objects, with `m_tag`: what a release goes by. (The
                    // count is 1, and `m_cs_sz` stays the cell's own, for the allocator.)
                    self.c_call("lean_inc_heartbeat", &[], types::INVALID, &[]);
                    let rest = constructor_header_rest(i.cidx, i.size, 0) >> 16;
                    let rest = self.b.ins().iconst(types::I16, i64::from(rest));
                    self.b.ins().store(NOTRAP, rest, o, 6);
                } else if *upd {
                    let tv = self.b.ins().iconst(types::I8, i.cidx as i64);
                    self.b.ins().store(NOTRAP, tv, o, 7);
                }
                for (k, a) in ys.iter().enumerate() {
                    let v = self.arg(a);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * k) as i32);
                }
                self.b.ins().jump(join, &[o.into()]);
                self.b.switch_to_block(join);
                r
            }
            // (No constructor the callee returns has a field past its leaves: such a read is on a path
            // never taken, for another value of what the result's type depends on.)
            Expr::Proj(i, x) if self.multi.contains_key(x) => {
                match self.multi[x].1.get(*i as usize) {
                    Some(v) => *v,
                    None => self.b.ins().iconst(types::I64, 1),
                }
            }
            Expr::Proj(i, x) | Expr::UProj(i, x) => {
                let o = self.get(*x);
                if matches!(e, Expr::Proj(..)) {
                    let known = self.facts.ctors.get(x).map(|&(_, header)| header);
                    self.tell_field_read(o, *i, known);
                }
                self.b.ins().load(types::I64, NOTRAP, o, (8 + 8 * i) as i32)
            }
            Expr::SProj(n, off, x) => {
                let o = self.get(*x);
                self.b
                    .ins()
                    .load(cl_ty(t), NOTRAP, o, (8 + 8 * n + off) as i32)
            }
            Expr::Fap(c, ys) => {
                // A nullary `extern` with a C implementation is a C function call. Other nullary
                // declarations are loaded as the interpreter loads them (`load`, `[init]` globals
                // first), including `[init]`/`meta` declarations, which IR stores as opaque externs.
                let is_extern =
                    ys.is_empty()
                        && self.jit.env.signature(c).is_some_and(|d| {
                            d.ext().is_some_and(|ext| c_extern_entry(ext).is_some())
                        });
                if ys.is_empty() && !is_extern {
                    self.constant(c, t)?
                } else {
                    self.full_app(c, ys, t)?
                }
            }
            Expr::Pap(c, ys) => {
                // spec 015 FR2: as a call (the interpreter's `pap` for a function it runs)
                self.flush_heartbeats();
                let callee = match self.callee(c)? {
                    // spec 015 FR10: a function that the program declares under the name of a boxed version, say, is
                    // closed over as the interpreter does it.
                    Callee::Direct { decl, .. } | Callee::Absolute { decl, .. }
                        if !is_a_closures(&decl) =>
                    {
                        Callee::Interp(decl)
                    }
                    callee => callee,
                };
                // spec 046 FR7: a closure capturing nothing of a function compiled here or
                // linked by symbol is one persistent object of the unit, allocated never.
                if ys.is_empty()
                    && let Callee::Direct { func, decl, .. } | Callee::Boxed { func, decl } =
                        &callee
                {
                    let (func, arity) = (*func, decl.params().len());
                    let id = self.jit.static_closure(func, arity)?;
                    if !self.jit.executable() {
                        // The heartbeat the interpreter's allocation counts (`lean_alloc_small`).
                        self.hb += 1;
                    }
                    return Ok(self.data_addr(id));
                }
                let (fptr, arity) = match &callee {
                    Callee::Direct { func, decl, .. } | Callee::Boxed { func, decl } => {
                        let fr = self.func_ref(*func);
                        (self.b.ins().func_addr(types::I64, fr), decl.params().len())
                    }
                    Callee::Absolute {
                        addr,
                        decl,
                        slot,
                        direct,
                    } => {
                        let (addr, slot, direct) = (*addr, *slot, *direct);
                        (self.absolute_entry(addr, slot, direct), decl.params().len())
                    }
                    Callee::Interp(_) | Callee::Inline { .. } | Callee::Unresolved
                        if !self.jit.is_aot() =>
                    {
                        // A closure over an interpreter stub.
                        let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                        let arr = self.spill(&vals);
                        let h = self.handle();
                        let d = self.named(c);
                        let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                        return Ok(self.call_rt("slean_ir_rt_pap", &[h, d, arr, n]).unwrap());
                    }
                    Callee::Unknown(msg) => {
                        let msg = msg.clone();
                        self.throw_in_object(&msg)?;
                        // Not reached: the error unwinds.
                        return Ok(self.b.ins().iconst(types::I64, 0));
                    }
                    _ => {
                        return Err(format!(
                            "partial application of {c}: no function to close over"
                        ));
                    }
                };
                let cls = self.alloc_closure(fptr, arity, ys.len());
                for (k, y) in ys.iter().enumerate() {
                    let v = self.arg(y);
                    self.b.ins().store(NOTRAP, v, cls, (24 + 8 * k) as i32);
                }
                cls
            }
            Expr::Ap(x, ys) => {
                // spec 015 FR2: the closure's code may read the heartbeats
                self.flush_heartbeats();
                let f = self.get(*x);
                let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                if (1..=16).contains(&vals.len()) {
                    // spec 015 FR26: `lean_apply_<n>`, as the C backend calls it: the arguments in
                    // registers, no array spilled for `lean_apply_n` to unpack.
                    let mut args = vec![f];
                    args.extend(&vals);
                    let tys = vec![types::I64; args.len()];
                    return Ok(self
                        .c_call(
                            &format!("lean_apply_{}", vals.len()),
                            &tys,
                            types::I64,
                            &args,
                        )
                        .unwrap());
                }
                let arr = self.spill(&vals);
                let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                self.c_call(
                    "lean_apply_n",
                    &[types::I64, types::I32, types::I64],
                    types::I64,
                    &[f, n, arr],
                )
                .unwrap()
            }
            Expr::Box(bt, x) => {
                let v = self.get(*x);
                self.box_value(v, bt)
            }
            Expr::Unbox(x) => {
                let o = self.get(*x);
                self.unbox_value(o, t)
            }
            Expr::Lit(v, _) => self.lit(v, t)?,
            Expr::IsShared(x) if self.multi.contains_key(x) => self.b.ins().iconst(types::I8, 0),
            Expr::IsShared(x) => {
                let o = self.get(*x);
                let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
                self.b.ins().icmp_imm_s(IntCC::NotEqual, rc, 1)
            }
        })
    }

    /// `lean_box`, `lean_box_uint64`, ... of a value of type `t` (owned result).
    fn box_value(&mut self, v: ir::Value, t: &IrType) -> ir::Value {
        match t {
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                let w = self.b.ins().uextend(types::I64, v);
                let s = self.b.ins().ishl_imm_u(w, 1);
                let b = self.b.ins().bor_imm_u(s, 1);
                self.facts.unboxed.insert(b, w);
                b
            }
            IrType::UInt64 | IrType::USize | IrType::Float => {
                let o = self.alloc_ctor(0, 0, 8);
                self.b.ins().store(NOTRAP, v, o, 8);
                o
            }
            IrType::Float32 => {
                let o = self.alloc_ctor(0, 0, 4);
                self.b.ins().store(NOTRAP, v, o, 8);
                o
            }
            _ => v,
        }
    }

    /// spec 015 FR85: the entry of a function compiled just in time ([`Callee::Absolute`]), for a
    /// closure over it: what its slot holds, and while that is empty the address the function had when
    /// this code was compiled, or its code of this batch.
    fn absolute_entry(
        &mut self,
        addr: usize,
        slot: Option<usize>,
        direct: Option<FuncId>,
    ) -> ir::Value {
        let known = match direct {
            Some(func) => {
                let fr = self.func_ref(func);
                self.b.ins().func_addr(types::I64, fr)
            }
            None => self.b.ins().iconst(types::I64, addr as i64),
        };
        let Some(s) = slot else {
            return known;
        };
        let cell = self.b.ins().iconst(types::I64, s as i64);
        let p = self.b.ins().load(types::I64, NOTRAP, cell, 0);
        let empty = self.b.ins().icmp_imm_u(IntCC::Equal, p, 0);
        self.b.ins().select(empty, known, p)
    }

    /// `lean_alloc_closure(fptr, arity, fixed)`: the header and fields but the fixed arguments.
    /// Like `lean.h`, through `lean_alloc_object` (closures are not small objects, and do not
    /// count as heartbeats).
    fn alloc_closure(&mut self, fptr: ir::Value, arity: usize, fixed: usize) -> ir::Value {
        let sz = 24 + 8 * fixed;
        let szv = self.b.ins().iconst(types::I64, sz as i64);
        let o = self
            .c_call("lean_alloc_object", &[types::I64], types::I64, &[szv])
            .unwrap();
        let one = self.b.ins().iconst(types::I32, 1);
        self.b.ins().store(NOTRAP, one, o, 0);
        let zero = self.b.ins().iconst(types::I8, 0);
        self.b.ins().store(NOTRAP, zero, o, 6);
        let tag = self.b.ins().iconst(types::I8, LEAN_CLOSURE_TAG);
        self.b.ins().store(NOTRAP, tag, o, 7);
        self.b.ins().store(NOTRAP, fptr, o, 8);
        let a = self.b.ins().iconst(types::I16, arity as i64);
        self.b.ins().store(NOTRAP, a, o, 16);
        let n = self.b.ins().iconst(types::I16, fixed as i64);
        self.b.ins().store(NOTRAP, n, o, 18);
        o
    }

    /// `lean_unbox`, `lean_unbox_uint64`, ... to a value of type `t` (borrows `o`).
    fn unbox_value(&mut self, o: ir::Value, t: &IrType) -> ir::Value {
        match t {
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                let s = self.unbox_small(o);
                self.b.ins().ireduce(cl_ty(t), s)
            }
            IrType::UInt64 | IrType::USize => self.b.ins().load(types::I64, NOTRAP, o, 8),
            IrType::Float => self.b.ins().load(types::F64, NOTRAP, o, 8),
            IrType::Float32 => self.b.ins().load(types::F32, NOTRAP, o, 8),
            _ => o,
        }
    }
}

/// The boxed symbol of `stem` (`mkMangledBoxedName`), re-exported for callers of [`Jit`].
pub fn boxed_symbol(stem: &str) -> String {
    mangled_boxed_name(stem)
}

#[cfg(test)]
mod case_tests {
    use super::*;
    use cranelift_codegen::entity::EntityRef;

    /// spec 046 FR12: a case's tags in runs going to one block: consecutive tags with one target
    /// are one run, the tags no alternative names go to the default, and the last run takes every
    /// tag after it (`count`'s `Val | Var`, `Add | Mul | Pow`, then `Ln` as the default: two
    /// checks).
    #[test]
    fn tags_going_to_one_block_are_one_run() {
        let (a, b, c) = (ir::Block::new(1), ir::Block::new(2), ir::Block::new(3));
        let entries: FxMap<u128, ir::Block> = [(0, a), (1, a), (2, b), (3, b), (4, b)]
            .into_iter()
            .collect();
        assert_eq!(tag_runs(&entries, c), vec![(1, a), (4, b), (u128::MAX, c)]);
        // A gap goes to the default, merged with a run of the default's own block.
        let entries: FxMap<u128, ir::Block> = [(1, a), (3, c), (4, b)].into_iter().collect();
        assert_eq!(
            tag_runs(&entries, c),
            vec![(0, c), (1, a), (3, c), (4, b), (u128::MAX, c)]
        );
    }
}

#[cfg(test)]
mod runtime_import_tests {
    use super::*;

    /// The C names the JIT and AOT sources spell out that are not imported: lean.h's static inline
    /// functions lowered inline (matched against an extern's C name, [`ops::has_inline`]) and
    /// the name fragments those matches use, the JIT's own runtime (registered with the module,
    /// [`rt::symbols`]), its reference-counting helpers (defined in their module), and the
    /// runtime functions a test looks up itself.
    const NOT_IMPORTED: &[&str] = &[
        "lean_",
        "slean_",
        "lean_array_fget",
        "lean_array_fget_borrowed",
        "lean_array_fset",
        "lean_array_fswap",
        "lean_array_get",
        "lean_array_get_borrowed",
        "lean_array_get_size",
        "lean_array_set",
        "lean_array_size",
        "lean_array_swap",
        "lean_array_uget",
        "lean_array_uget_borrowed",
        "lean_array_uset",
        "lean_array_uswap",
        "lean_byte_array_fget",
        "lean_byte_array_get",
        "lean_byte_array_size",
        "lean_byte_array_uget",
        "lean_int_add",
        "lean_int_dec_eq",
        "lean_int_dec_le",
        "lean_int_dec_lt",
        "lean_int_mul",
        "lean_int_neg",
        "lean_int_sub",
        "lean_nat_add",
        "lean_nat_dec_eq",
        "lean_nat_dec_le",
        "lean_nat_dec_lt",
        "lean_nat_div",
        "lean_nat_mod",
        "lean_nat_mul",
        "lean_nat_sub",
        "lean_register_external_class",
        "lean_uint16_",
        "lean_uint32_",
        "lean_uint64_",
        "lean_uint8_",
        "lean_usize_",
        "slean_ir_rt_call",
        "slean_ir_rt_field_read",
        "slean_ir_rt_incomplete_case",
        "slean_ir_rt_load",
        "slean_ir_rt_pap",
        "slean_ir_rt_session_load",
        "slean_ir_rt_throw",
        "slean_ir_rt_tier_up",
        "slean_ir_rt_unreachable",
        "slean_jit_rc_dec_slow",
        "lean_float32_",
        "lean_float_",
        "lean_string_dec_eq",
        "lean_string_get_byte_fast",
        "lean_string_length",
        "lean_string_uget_byte_fast",
        "lean_string_utf8_at_end",
        "lean_string_utf8_byte_size",
        "lean_string_utf8_get_fast",
        "lean_string_utf8_next_fast",
    ];

    /// The C names object code imports weakly (spec 015 FR2, FR54): slean's runtime or binaries
    /// have them, Lean's runtime (or slean's static one) does not, where the code falls back on
    /// entries it has ([`Jit::heartbeats_helper`], [`Jit::throw_helper`]); so they are in no list
    /// of what every runtime must provide.
    const WEAK: &[&str] = &["lean_add_heartbeats", "slean_ir_throw"];

    /// The C names only an executable's object imports (spec 017 DEC-10): its `main`'s and the
    /// runtime's panic for `unreachable`, which its static link binds, as for Lean's C backend's
    /// objects; no process running compiled code looks them up.
    const EXECUTABLE_ONLY: &[&str] = &[
        "lean_finalize_task_manager",
        "lean_init_task_manager",
        "lean_internal_panic_unreachable",
        "lean_io_mark_end_initialization",
        "lean_io_result_show_error",
        "lean_mk_string",
        "lean_run_main",
        "lean_setup_args",
    ];

    /// spec 015 FR15: every C name the JIT and AOT sources spell out is either in
    /// [`JIT_RUNTIME_IMPORTS`] (what byname-check lists) or one they do not import, so a new import
    /// cannot go unlisted; and the list holds nothing the sources do not name.
    #[test]
    fn every_runtime_import_is_listed() {
        let mut named = std::collections::BTreeSet::new();
        for src in [
            include_str!("mod.rs"),
            include_str!("ops.rs"),
            include_str!("aot.rs"),
        ] {
            for (i, _) in src.match_indices('"') {
                let rest = &src[i + 1..];
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(rest.len());
                let word = &rest[..end];
                if rest[end..].starts_with('"')
                    && (word.starts_with("lean_") || word.starts_with("slean_"))
                {
                    named.insert(word.to_string());
                }
            }
        }
        // Test-only spellings: this module's own lists.
        let unlisted: Vec<&String> = named
            .iter()
            .filter(|n| {
                !JIT_RUNTIME_IMPORTS.contains(&n.as_str())
                    && !NOT_IMPORTED.contains(&n.as_str())
                    && !WEAK.contains(&n.as_str())
                    && !EXECUTABLE_ONLY.contains(&n.as_str())
            })
            .collect();
        assert!(
            unlisted.is_empty(),
            "C names in the JIT/AOT sources in none of JIT_RUNTIME_IMPORTS, NOT_IMPORTED, WEAK and EXECUTABLE_ONLY: {unlisted:?}"
        );
        for n in WEAK.iter().chain(EXECUTABLE_ONLY) {
            assert!(named.contains(*n), "{n}: listed but named nowhere");
        }
        for n in JIT_RUNTIME_IMPORTS {
            assert!(named.contains(*n), "{n}: listed but named nowhere");
        }
        let mut sorted = JIT_RUNTIME_IMPORTS.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(
            sorted, JIT_RUNTIME_IMPORTS,
            "JIT_RUNTIME_IMPORTS sorted, once each"
        );
    }
}

#[cfg(test)]
mod acquire_tests {
    /// spec 015 FR38: compiled code reads the flag of a value computed once (a once-cell's 32-bit
    /// state in object code, a constant cell's 64-bit word in code compiled just in time) with an
    /// acquire load (Cranelift's `atomic_load`), never a plain one, and the function compiles for
    /// the host.
    #[test]
    fn flags_of_values_computed_once_are_read_with_acquire_loads() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, Opcode, types};
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        use cranelift_module::{Linkage, Module, default_libcall_names};
        use cranelift_object::{ObjectBuilder, ObjectModule};
        for (i, ty) in [types::I32, types::I64].into_iter().enumerate() {
            let isa = super::host_isa(true).unwrap();
            let mut module =
                ObjectModule::new(ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap());
            let mut ctx = module.make_context();
            ctx.func.signature.params.push(AbiParam::new(types::I64));
            ctx.func.signature.returns.push(AbiParam::new(ty));
            let id = module
                .declare_function(
                    &format!("l_slean_flag_{i}"),
                    Linkage::Export,
                    &ctx.func.signature,
                )
                .unwrap();
            let mut fctx = FunctionBuilderContext::new();
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let addr = b.block_params(entry)[0];
            let flag = super::acquire_flag(&mut b, ty, addr);
            b.ins().return_(&[flag]);
            b.finalize(module.target_config());
            let opcodes: Vec<Opcode> = ctx
                .func
                .layout
                .blocks()
                .flat_map(|bl| ctx.func.layout.block_insts(bl))
                .map(|i| ctx.func.dfg.insts[i].opcode())
                .collect();
            assert!(opcodes.contains(&Opcode::AtomicLoad), "{opcodes:?}");
            assert!(!opcodes.contains(&Opcode::Load), "{opcodes:?}");
            module.define_function(id, &mut ctx).unwrap();
        }
    }
}

#[cfg(test)]
mod cold_block_tests {
    /// spec 015 FR62: the register allocator is told which blocks are cold (regalloc2's
    /// `is_block_cold`, which Cranelift passes since 0.139.0): ten values live across a call made
    /// only in a cold block, more than x86-64 has callee-saved registers, are saved around the call
    /// in the cold block rather than spilled where they are made and reloaded on the hot path.
    #[test]
    fn values_live_across_a_cold_call_are_saved_in_the_cold_block() {
        use cranelift_codegen::ir::{AbiParam, InstBuilder, UserFuncName, types};
        use cranelift_codegen::isa::CallConv;
        use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
        if !cfg!(target_arch = "x86_64") {
            return;
        }
        let isa = super::host_isa(true).unwrap();
        let mut func = cranelift_codegen::ir::Function::with_name_signature(
            UserFuncName::user(0, 0),
            cranelift_codegen::ir::Signature::new(CallConv::SystemV),
        );
        func.signature.params.push(AbiParam::new(types::I64));
        func.signature.params.push(AbiParam::new(types::I64));
        func.signature.returns.push(AbiParam::new(types::I64));
        let mut callee_sig = cranelift_codegen::ir::Signature::new(CallConv::SystemV);
        callee_sig.params.push(AbiParam::new(types::I64));
        let user =
            func.declare_imported_user_function(cranelift_codegen::ir::UserExternalName::new(0, 1));
        let signature = func.import_signature(callee_sig);
        let callee = func.import_function(cranelift_codegen::ir::ExtFuncData {
            name: cranelift_codegen::ir::ExternalName::user(user),
            signature,
            colocated: false,
            patchable: false,
        });
        let mut fctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut fctx);
        let (entry, cold, hot) = (b.create_block(), b.create_block(), b.create_block());
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let (flag, base) = (b.block_params(entry)[0], b.block_params(entry)[1]);
        let vals: Vec<_> = (0..10)
            .map(|i| b.ins().load(types::I64, super::NOTRAP, base, 8 * i))
            .collect();
        b.ins().brif(flag, cold, &[], hot, &[]);
        b.switch_to_block(cold);
        b.set_cold_block(cold);
        b.ins().call(callee, &[flag]);
        b.ins().jump(hot, &[]);
        b.switch_to_block(hot);
        let mut acc = vals[0];
        for (i, &v) in vals.iter().enumerate().skip(1) {
            acc = if i % 2 == 0 {
                b.ins().iadd(acc, v)
            } else {
                b.ins().bxor(acc, v)
            };
        }
        b.ins().return_(&[acc]);
        b.seal_all_blocks();
        b.finalize(isa.frontend_config());
        let mut ctx = cranelift_codegen::Context::for_function(func);
        ctx.set_disasm(true);
        let code = ctx
            .compile(&*isa, &mut Default::default())
            .map_err(|e| format!("{e:?}"))
            .unwrap();
        let text = code.vcode.clone().unwrap_or_default();
        // Spill slots (`<offset:1>+…(%rsp)`, not the prologue's saves) accessed outside the block
        // that calls.
        let mut blocks: Vec<Vec<&str>> = vec![Vec::new()];
        for l in text.lines() {
            if l.starts_with("block") && l.ends_with(':') {
                blocks.push(Vec::new());
            }
            blocks.last_mut().unwrap().push(l);
        }
        let hot_spills = blocks
            .iter()
            .filter(|b| !b.iter().any(|l| l.contains("call")))
            .flatten()
            .filter(|l| l.contains("<offset:"))
            .count();
        assert_eq!(hot_spills, 0, "spill slots on the hot path:\n{text}");
    }
}

#[cfg(test)]
mod settings_tests {
    use super::*;

    /// spec 015 FR11: the IR verifier runs only when asked (debug builds, or
    /// `SLEAN_DEBUG=cranelift-verify`); just-in-time code is unoptimized, object code optimized for
    /// speed; both keep frame pointers and unwind information.
    #[test]
    fn verifier_only_when_asked_and_jit_code_unoptimized() {
        let get = |pic, verify, key: &str| {
            cranelift_settings(pic, verify)
                .into_iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| v)
        };
        for pic in [false, true] {
            assert_eq!(get(pic, false, "enable_verifier"), Some("false"));
            assert_eq!(get(pic, true, "enable_verifier"), Some("true"));
            assert_eq!(get(pic, false, "preserve_frame_pointers"), Some("true"));
            assert_eq!(get(pic, false, "unwind_info"), Some("true"));
            // Every setting is one Cranelift knows.
            let mut flags = settings::builder();
            for (k, v) in cranelift_settings(pic, false) {
                assert!(flags.set(k, v).is_ok(), "{k}={v}");
            }
        }
        assert_eq!(get(false, false, "opt_level"), Some("none"));
        assert_eq!(get(true, false, "opt_level"), Some("speed"));
        // `cargo test` builds have debug assertions: the tests' code is verified.
        if cfg!(debug_assertions) {
            assert!(verify_ir());
        }
    }

    /// spec 015 FR94: an object asks for no instruction that a CPU of its architecture may lack, whichever this one has;
    /// code for this process may.
    #[test]
    fn object_code_has_the_instructions_of_every_cpu() {
        let values = |isa: &dyn cranelift_codegen::isa::TargetIsa| {
            let flags = isa.isa_flags().into_iter();
            flags
                .map(|f| (f.name, f.value_string()))
                .collect::<Vec<_>>()
        };
        let host = cranelift_native::builder_with_options(false).unwrap();
        let any = host.finish(settings::Flags::new(settings::builder()));
        assert_eq!(values(&*host_isa(true).unwrap()), values(&*any.unwrap()));
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("avx") {
            let avx = |pic| {
                let flags = host_isa(pic).unwrap().isa_flags();
                flags
                    .iter()
                    .find(|f| f.name == "has_avx")
                    .unwrap()
                    .as_bool()
            };
            assert_eq!((avx(true), avx(false)), (Some(false), Some(true)));
        }
    }
}

#[cfg(test)]
mod eh_frame_tests {
    /// spec 015 FR11: the FDEs of an `.eh_frame` section, which macOS's unwinder registers one by
    /// one: every entry after the CIE, up to the terminator.
    #[test]
    fn fde_offsets_skip_the_cie_and_stop_at_the_terminator() {
        use cranelift_codegen::gimli::write::{
            Address, EhFrame, EndianVec, FrameDescriptionEntry, FrameTable,
        };
        let isa = super::host_isa(false).unwrap();
        let mut table = FrameTable::default();
        let cie = table.add_cie(isa.create_systemv_cie().unwrap());
        for a in [0x1000u64, 0x2000] {
            table.add_fde(cie, FrameDescriptionEntry::new(Address::Constant(a), 16));
        }
        let mut eh = EhFrame(EndianVec::new(
            cranelift_codegen::gimli::RunTimeEndian::Little,
        ));
        table.write_eh_frame(&mut eh).unwrap();
        let mut bytes = eh.0.into_vec();
        let cie_len = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        bytes.extend_from_slice(&[0; 4]);
        let offs = super::fde_offsets(&bytes);
        assert_eq!(offs.len(), 2);
        assert_eq!(offs[0], 4 + cie_len, "the first FDE follows the CIE");
        for o in offs {
            assert_ne!(
                u32::from_le_bytes(bytes[o + 4..o + 8].try_into().unwrap()),
                0
            );
        }
    }
}

#[cfg(test)]
mod frame_tests {
    /// spec 015 FR11: each function's frame description goes in a section of its own (its CIE,
    /// its one FDE, the terminator), so a registered range is one function's, never the hull of a
    /// batch whose functions other batches interleave.
    #[test]
    fn each_function_gets_its_own_eh_frame_section() {
        use cranelift_codegen::gimli::write::{Address, FrameDescriptionEntry};
        let cie = super::host_isa(false)
            .unwrap()
            .create_systemv_cie()
            .unwrap();
        let at = [0x10_0000u64, 0x30_0000, 0x20_0000];
        let fdes = at
            .iter()
            .map(|&a| FrameDescriptionEntry::new(Address::Constant(a), 64))
            .collect();
        let sections = super::eh_frame_sections(&cie, fdes).unwrap();
        assert_eq!(sections.len(), 3);
        for (s, a) in sections.iter().zip(at) {
            let fdes = super::fde_offsets(s);
            assert_eq!(fdes.len(), 1, "one FDE");
            // the FDE's initial location (absolute, after its length and CIE pointer)
            let pc = u64::from_le_bytes(s[fdes[0] + 8..fdes[0] + 16].try_into().unwrap());
            assert_eq!(pc, a);
            assert_eq!(&s[s.len() - 4..], &[0; 4], "the terminator");
        }
    }

    /// spec 015 FR11: compiled code's unwind information registers one function at a time, so
    /// no two registered ranges overlap however batches interleave in memory: 1024 batches of 4
    /// functions, each batch's functions a page apart and the batches' interleaved (as other
    /// threads' batches fill a batch's gaps), registered from 16 threads; the unwinder still
    /// works after. One section per batch would span its functions' hull, and libgcc's b-tree of
    /// registered frames corrupts itself on overlapping ranges (NULL children in btree_insert:
    /// 16 REPL sessions of one server crashed with the JIT on).
    #[test]
    #[cfg(not(windows))]
    fn interleaved_batches_register_without_overlapping_ranges() {
        use cranelift_codegen::gimli::write::{Address, FrameDescriptionEntry};
        const PAGE: usize = 4096;
        const SIZE: usize = 32;
        // Described, never run.
        let code: &'static [u8] = Box::leak(vec![0u8; 4 * PAGE * 8].into_boxed_slice());
        let base = code.as_ptr() as usize;
        let threads: Vec<_> = (0..16)
            .map(|t| {
                std::thread::spawn(move || {
                    let cie = super::host_isa(false)
                        .unwrap()
                        .create_systemv_cie()
                        .unwrap();
                    for k in 0..64 {
                        // batches of all threads interleaved, in no order of address
                        let b = (k * 16 + t) * 7919 % 1024;
                        let fdes = (0..4)
                            .map(|i| {
                                let at = base + i * PAGE * 8 + b * SIZE;
                                FrameDescriptionEntry::new(
                                    Address::Constant(at as u64),
                                    SIZE as u32,
                                )
                            })
                            .collect();
                        super::register_fdes(&cie, fdes).unwrap();
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        assert!(std::panic::catch_unwind(|| panic!("unwinds")).is_err());
    }
}

/// spec 003 FR14 (gap 6): whether `name`, an `@[export]` name a file chose, is a function or
/// variable of the C library or the system's other libraries, which [`abi::lookup_native`]
/// refuses (`system`, `getpid`, ...), or one that slean's program has and stock Lean's has not, which
/// [`abi::lookup_declared`] refuses (spec 003 FR25: `lean_nat_lxor`). Code under such a name would be
/// bound there where a loader resolves it, the other definition coming first in the process's scope.
/// Such a declaration is compiled under its own symbol instead.
fn refused_symbol(name: &str) -> bool {
    static C: slean_base::sync::OnceLock<
        slean_base::sync::RwLock<crate::code::FxMap<String, bool>>,
    > = slean_base::sync::OnceLock::new();
    let c = C.get_or_init(Default::default);
    if let Some(&r) = c.read().unwrap().get(name) {
        return r;
    }
    let r = !abi::lookup_symbol(name).is_null() && abi::lookup_declared(name).is_null();
    c.write().unwrap().insert(name.to_string(), r);
    r
}

#[cfg(test)]
mod entry_slot_tests {
    use super::test_env::Decls;
    use super::*;
    use crate::code::Code;
    use std::sync::atomic::Ordering;

    /// A function of the file that calls the functions `calls`.
    fn function(name: &str, calls: &[&str]) -> Arc<Decl> {
        let call = |(i, f): (usize, &&str)| {
            let e = Expr::Fap(Name::from_dotted(f), vec![Arg::Var(1)]);
            Instr::Vdecl(i as u32 + 2, IrType::Object, e)
        };
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(name),
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs: calls.iter().enumerate().map(call).collect(),
                term: Terminal::Ret(Arg::Var(calls.len() as u32 + 1)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: calls.len() as u32 + 1,
            },
        })
    }

    /// An environment of the file with `decls`, which shares the declarations' code with the others that `codes` has.
    fn environment(decls: &[&Arc<Decl>], codes: &mut FxMap<usize, Arc<Code>>) -> Arc<dyn JitEnv> {
        Arc::new(of_the_file(decls, codes))
    }

    fn of_the_file(decls: &[&Arc<Decl>], codes: &mut FxMap<usize, Arc<Code>>) -> Decls {
        let by_name = decls.iter().map(|d| (d.name().clone(), (*d).clone()));
        let its = decls.iter().map(|d| {
            let code = codes
                .entry(Arc::as_ptr(d) as usize)
                .or_insert_with(|| Arc::new(crate::code::compile(d).unwrap()));
            (intern(d.name()), code.clone())
        });
        Decls::interpreted(by_name.collect()).sharing(its.collect())
    }

    fn held(env: &Arc<dyn JitEnv>) -> rt::HandleEnv {
        rt::HandleEnv::Held(env.clone())
    }

    /// spec 015 FR12: native code published before its `Code::jit` is set is in its entry slot
    /// however the slot comes to exist: made by the publication, or there already. Before, a
    /// publication that found no slot did nothing, and a slot made after it (`Code::jit` not
    /// set yet) stayed null for good: compiled code calling through it called address 0 (four
    /// Mathlib modules killed by SIGSEGV under load, Dec 13). And whoever makes the slots at once with those who
    /// publish: each function's code is in its slot afterwards.
    #[test]
    fn slots_made_and_published_concurrently_are_never_left_empty() {
        let decls: Vec<_> = (0..256)
            .map(|i| function(&format!("entrySlotTest.concurrent{i}"), &[]))
            .collect();
        let env = environment(&decls.iter().collect::<Vec<_>>(), &mut FxMap::default());
        let codes: Vec<_> = decls.iter().map(|d| env.given(d.name()).unwrap()).collect();
        let jit = Jit::new(env.clone(), env.clone()).unwrap();
        let jit = slean_base::sync::Mutex::new(jit);
        let slot = |c: &Arc<Code>| entry_slot(c, &held(&env), &mut Default::default()).unwrap();
        slean_base::sync::scope(|s| {
            for t in 0..8 {
                let (codes, jit) = (&codes, &jit);
                // A compiling thread: publishes its share of the codes, once each.
                s.spawn(move || {
                    for (i, c) in codes.iter().enumerate().filter(|(i, _)| i % 8 == t) {
                        assert!(publish(&jit.lock().unwrap(), c, 0x1000 + i).is_some());
                    }
                });
                // A calling thread: makes every slot, in its own order.
                s.spawn(move || {
                    for k in 0..codes.len() {
                        slot(&codes[(k * (2 * t + 1)) % codes.len()]);
                    }
                });
            }
        });
        for (i, c) in codes.iter().enumerate() {
            assert_eq!(slot(c).addr.load(Ordering::Acquire), 0x1000 + i);
        }
    }

    /// spec 015 FR75: compiled code of a function of the file is one, and for an environment that means another function
    /// by a name in its code, or in that of a function it reaches, there is none.
    #[test]
    fn compiled_code_is_for_environments_that_mean_the_same() {
        let codes = &mut FxMap::default();
        let caller = function("FR75.caller", &["FR75.between"]);
        let between = function("FR75.between", &["FR75.between", "FR75.other"]);
        let (other, again) = (function("FR75.other", &[]), function("FR75.other", &[]));
        let beside = function("FR75.beside", &[]);
        let one = environment(&[&caller, &between, &other], codes);
        let later = environment(&[&caller, &between, &other, &beside], codes);
        let changed = environment(&[&caller, &between, &again], codes);
        let without = environment(&[&caller, &between], codes);
        let code = one.given(caller.name()).unwrap();
        let slot = |env: &Arc<dyn JitEnv>, code: &Arc<Code>| {
            entry_slot(code, &held(env), &mut Default::default()).is_some()
        };
        assert!(slot(&one, &code) && slot(&later, &code));
        assert!(!slot(&changed, &code) && !slot(&without, &code));
        // (the function between, which nobody asked for yet: the first that asks has it)
        let between = one.given(between.name()).unwrap();
        assert!(slot(&changed, &between) && !slot(&one, &between));
        assert!(slot(&changed, &changed.given(again.name()).unwrap()));
        assert!(slot(&one, &one.given(other.name()).unwrap()));
    }

    /// spec 015 FR75: a closure over a function is over its boxed version, a declaration of its own: two environments
    /// that give another one mean another program by the function.
    #[test]
    fn a_function_means_its_boxed_version_too() {
        let codes = &mut FxMap::default();
        let caller = function("FR75.closes", &["FR75.over"]);
        let over = function("FR75.over", &[]);
        let boxed = || function("FR75.over._boxed", &[]);
        let (first, second) = (boxed(), boxed());
        let one = environment(&[&caller, &over, &first], codes);
        let same = environment(&[&caller, &over, &first], codes);
        let another = environment(&[&caller, &over, &second], codes);
        let code = one.given(caller.name()).unwrap();
        let agrees = |a: &Arc<dyn JitEnv>| interp::Agreed::default().on(&**a, &*one, &code);
        assert!(agrees(&one) && agrees(&same) && !agrees(&another));
        // (both give one function by the name, and it is not the one that was asked about)
        let code = crate::code::compile(&caller).unwrap();
        assert!(!interp::Agreed::default().on(&*one, &*same, &code));
    }

    /// spec 015 FR75: an environment that waits for a name may yet give something by it: it agrees with none, not even
    /// with one that waits too.
    #[test]
    fn an_environment_that_waits_agrees_with_none() {
        let codes = &mut FxMap::default();
        let caller = function("FR75.asks", &["FR75.nobodys"]);
        let one = environment(&[&caller], codes);
        let same = environment(&[&caller], codes);
        let mut waits = || of_the_file(&[&caller], codes).waiting();
        let (waiting, too) = (waits(), waits());
        let code = one.given(caller.name()).unwrap();
        let agree = |a: &dyn Env, b: &dyn Env| interp::Agreed::default().on(a, b, &code);
        assert!(agree(&*one, &*same), "neither has the function it calls");
        assert!(!agree(&*one, &waiting) && !agree(&waiting, &*one) && !agree(&waiting, &too));
    }
}

/// spec 015 FR11: makes every function and data reference of `func`, code compiled just in time,
/// absolute (Cranelift's far references: a 64-bit address loaded, then called or used), as code
/// placed anywhere in the process must reach them. A near reference is a 32-bit offset from the
/// code, which cranelift-jit's code and data memory, taken where the system gives it, can be out
/// of: in processes of several gigabytes, a data or function-address relocation overflowed and
/// cranelift-jit panicked while finalizing the batch (`compiled_blob.rs`, X86PCRel4), killing
/// the process (Dec 14).
fn far_references(func: &mut ir::Function) {
    for f in func.dfg.ext_funcs.values_mut() {
        f.colocated = false;
    }
    for gv in func.global_values.values_mut() {
        if let ir::GlobalValueData::Symbol { colocated, .. } = gv {
            *colocated = false;
        }
    }
}

/// spec 046 FR10: on x86-64 System V hosts, Cranelift's `tail` calling convention passes register
/// arguments, returns one value and preserves registers exactly as System V does, which
/// [`Jit::tail_compatible`] relies on (C and Rust code call `tail` functions through C function
/// pointers, and `tail` functions jump to C functions).
#[cfg(all(test, target_arch = "x86_64", unix))]
mod tail_conv_tests {
    use cranelift_codegen::ir::{self, AbiParam, InstBuilder, UserFuncName, types};
    use cranelift_codegen::isa::CallConv;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::{Linkage, Module, default_libcall_names};

    extern "C" fn weigh(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> i64 {
        a + 10 * b + 100 * c + 1000 * d + 10000 * e + 100000 * f
    }

    /// A `tail` function of six integers returning `weigh` of them reversed by a jump
    /// (`return_call_indirect` to the C function), and a `tail` function of two floats; both
    /// called through C function pointers, the integer one in a loop whose running values live
    /// across the calls (in registers System V callees preserve).
    #[test]
    fn tail_conv_is_system_v_for_register_arguments() {
        let isa = super::host_isa(false).unwrap();
        assert_eq!(isa.default_call_conv(), CallConv::SystemV);
        let target = isa.frontend_config();
        let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
        let mut ctx = module.make_context();
        let mut fctx = FunctionBuilderContext::new();
        let mut sig = module.make_signature();
        sig.call_conv = CallConv::Tail;
        sig.params = vec![AbiParam::new(types::I64); 6];
        sig.returns = vec![AbiParam::new(types::I64)];
        let jump = module
            .declare_function("tail_jump", Linkage::Local, &sig)
            .unwrap();
        ctx.func.signature = sig.clone();
        ctx.func.name = UserFuncName::user(0, jump.as_u32());
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            let ps = b.block_params(entry).to_vec();
            let mut c_sig = ir::Signature::new(CallConv::Tail);
            c_sig.params = vec![AbiParam::new(types::I64); 6];
            c_sig.returns = vec![AbiParam::new(types::I64)];
            let c_sig = b.import_signature(c_sig);
            let callee = b
                .ins()
                .iconst(types::I64, weigh as *const () as usize as i64);
            let rev: Vec<ir::Value> = ps.iter().rev().copied().collect();
            b.ins().return_call_indirect(c_sig, callee, &rev);
            b.seal_all_blocks();
            b.finalize(target);
        }
        module.define_function(jump, &mut ctx).unwrap();
        module.clear_context(&mut ctx);
        let mut fsig = module.make_signature();
        fsig.call_conv = CallConv::Tail;
        fsig.params = vec![AbiParam::new(types::F64); 2];
        fsig.returns = vec![AbiParam::new(types::F64)];
        let fl = module
            .declare_function("tail_float", Linkage::Local, &fsig)
            .unwrap();
        ctx.func.signature = fsig;
        ctx.func.name = UserFuncName::user(0, fl.as_u32());
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            let ps = b.block_params(entry).to_vec();
            let three = b.ins().f64const(3.0);
            let y3 = b.ins().fmul(ps[1], three);
            let r = b.ins().fsub(ps[0], y3);
            b.ins().return_(&[r]);
            b.seal_all_blocks();
            b.finalize(target);
        }
        module.define_function(fl, &mut ctx).unwrap();
        module.finalize_definitions().unwrap();
        // SAFETY: both functions were just defined with these signatures, which System V passes as
        // `tail` does (the claim under test).
        let (jump, fl) = unsafe {
            (
                std::mem::transmute::<*const u8, extern "C" fn(i64, i64, i64, i64, i64, i64) -> i64>(
                    module.get_finalized_function(jump),
                ),
                std::mem::transmute::<*const u8, extern "C" fn(f64, f64) -> f64>(
                    module.get_finalized_function(fl),
                ),
            )
        };
        let mut acc = 0i64;
        let mut live = [0i64; 6];
        for i in 0..1000i64 {
            let r = jump(i, i + 1, i + 2, i + 3, i + 4, i + 5);
            assert_eq!(r, weigh(i + 5, i + 4, i + 3, i + 2, i + 1, i));
            for (k, l) in live.iter_mut().enumerate() {
                *l = l.wrapping_mul(31).wrapping_add(r ^ k as i64);
            }
            acc = acc.wrapping_add(r);
        }
        let mut want_acc = 0i64;
        let mut want = [0i64; 6];
        for i in 0..1000i64 {
            let r = weigh(i + 5, i + 4, i + 3, i + 2, i + 1, i);
            for (k, l) in want.iter_mut().enumerate() {
                *l = l.wrapping_mul(31).wrapping_add(r ^ k as i64);
            }
            want_acc = want_acc.wrapping_add(r);
        }
        assert_eq!((acc, live), (want_acc, want));
        assert_eq!(fl(10.0, 2.5), 2.5);
    }
}

#[cfg(test)]
mod far_reference_tests {
    use cranelift_codegen::binemit::Reloc;
    use cranelift_codegen::ir::{self, AbiParam, InstBuilder, UserExternalName, types};

    /// A function calling, taking the address of, and loading the address of data at, external
    /// symbols declared near (`colocated`), as cranelift-module declares a module's own; then
    /// [`super::far_references`] when `far`. The relocations of its machine code for this host
    /// in just-in-time settings.
    fn relocs(far: bool) -> Vec<Reloc> {
        let isa = super::host_isa(false).unwrap();
        let mut func = ir::Function::new();
        func.signature.returns.push(AbiParam::new(types::I64));
        let mut sig = ir::Signature::new(isa.default_call_conv());
        sig.returns.push(AbiParam::new(types::I64));
        let sig = func.import_signature(sig);
        let f = func.declare_imported_user_function(UserExternalName::new(0, 1));
        let f = func.import_function(ir::ExtFuncData {
            name: ir::ExternalName::user(f),
            signature: sig,
            colocated: true,
            patchable: false,
        });
        let d = func.declare_imported_user_function(UserExternalName::new(1, 2));
        let d = func.create_global_value(ir::GlobalValueData::Symbol {
            name: ir::ExternalName::user(d),
            offset: ir::immediates::Imm64::new(0),
            colocated: true,
            tls: false,
        });
        let mut fctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = cranelift_frontend::FunctionBuilder::new(&mut func, &mut fctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        let c = b.ins().call(f, &[]);
        let r = b.inst_results(c)[0];
        let fa = b.ins().func_addr(types::I64, f);
        let da = b.ins().symbol_value(types::I64, d);
        let r = b.ins().iadd(r, fa);
        let r = b.ins().iadd(r, da);
        b.ins().return_(&[r]);
        b.seal_all_blocks();
        b.finalize(isa.frontend_config());
        if far {
            super::far_references(&mut func);
        }
        let mut ctx = cranelift_codegen::Context::for_function(func);
        let code = ctx
            .compile(&*isa, &mut Default::default())
            .map_err(|e| format!("{e:?}"))
            .unwrap();
        code.buffer.relocs().iter().map(|r| r.kind).collect()
    }

    /// spec 015 FR11: code compiled just in time reaches the functions and data it names through
    /// 64-bit absolute relocations only: none limited to a 32-bit offset from the code, which
    /// cranelift-jit cannot apply when its memory lands more than 2 GiB from the target (a
    /// several-gigabyte process aborted while finalizing a batch, Dec 14). Declared near, the
    /// same code takes 32-bit relative relocations.
    #[test]
    fn jit_code_reaches_functions_and_data_absolutely() {
        let far = relocs(true);
        assert!(!far.is_empty(), "the function names external symbols");
        assert!(far.iter().all(|k| matches!(k, Reloc::Abs8)), "{far:?}");
        let near = relocs(false);
        assert!(near.iter().any(|k| !matches!(k, Reloc::Abs8)), "{near:?}");
    }
}

/// Compiles the batch `names` (`quick`: spec 015 FR12's first tier) under `slean_base::panic::catching`:
/// a panic of the compiler (a relocation cranelift-jit cannot apply, say) declines the batch,
/// whose functions stay interpreted (spec 015 FR11), instead of aborting the process.
fn compile_batch(
    env: &Arc<dyn JitEnv>,
    names: &[Name],
    size: usize,
    quick: bool,
) -> Result<(Jit, Vec<(Name, usize)>), String> {
    slean_base::panic::catching(|| {
        let mut interp_env: Arc<SharedEnv> = env.clone();
        let root = env.id(&names[0]);
        let caller = interp::given(&*interp_env, root).map(|code| (root, code));
        if let Some((_, code)) = &caller {
            interp_env = interp::kept_env(&interp_env, root, code);
        }
        Jit::new_tier(env.clone(), interp_env, quick).and_then(|mut jit| {
            jit.caller = caller;
            jit.inline_rc = rc_inline_for(size);
            let compiled = jit.compile_unregistered(names)?;
            Ok((jit, compiled))
        })
    })
    .unwrap_or_else(|p| {
        Err(format!(
            "the compiler panicked: {}",
            p.downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "panic".into())
        ))
    })
}

#[cfg(test)]
mod test_env {
    use super::*;
    use crate::code::Code;

    /// An environment holding a few declarations, nothing else: what the JIT's tests compile.
    /// Each declaration's code is made once, so what the JIT records on it is there for the test.
    pub(super) struct Decls {
        decls: FxMap<Name, Arc<Decl>>,
        codes: slean_base::sync::Mutex<FxMap<FnId, Arc<Code>>>,
        /// Whether they are of a library stock Lean's process has the native code of.
        linked: bool,
        /// Its number, no other environment's.
        number: usize,
        /// Whether it waits for every name ([`Env::waits_for`]).
        waits: bool,
    }

    impl Decls {
        pub(super) fn new(decls: FxMap<Name, Arc<Decl>>) -> Self {
            Self::of(decls, Default::default(), true)
        }

        fn of(decls: FxMap<Name, Arc<Decl>>, codes: FxMap<FnId, Arc<Code>>, linked: bool) -> Self {
            static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let number = MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            Decls {
                decls,
                codes: slean_base::sync::Mutex::new(codes),
                linked,
                number,
                waits: false,
            }
        }

        /// Declarations of a module whose IR stock Lean interprets.
        pub(super) fn interpreted(decls: FxMap<Name, Arc<Decl>>) -> Self {
            Self::of(decls, Default::default(), false)
        }

        /// These declarations with the codes `codes`.
        pub(super) fn sharing(self, codes: FxMap<FnId, Arc<Code>>) -> Self {
            Self::of(self.decls, codes, self.linked)
        }

        /// This environment while what it declares is not checked yet.
        pub(super) fn waiting(self) -> Self {
            Decls {
                waits: true,
                ..self
            }
        }
    }

    impl Env for Decls {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            let d = self.decls.get(&name_of(f))?;
            let mut codes = self.codes.lock().unwrap();
            Some(
                codes
                    .entry(f)
                    .or_insert_with(|| Arc::new(crate::code::compile(d).unwrap()))
                    .clone(),
            )
        }
        fn waits_for(&self, _: FnId) -> bool {
            self.waits
        }
        fn stock_links(&self, _: &Name) -> bool {
            self.linked
        }
        fn own_object(
            &self,
            _: &Name,
            _: Option<crate::code::World>,
            kind: Kind,
        ) -> Option<Option<abi::Object>> {
            (!self.linked && kind != Kind::Signature).then_some(None)
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (
                abi::lean_box(self.number) as usize,
                abi::lean_box(0) as usize,
            )
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            (abi::lean_box(self.number), abi::lean_box(0))
        }
    }

    impl JitEnv for Decls {
        fn body(&self, f: &Name) -> Option<Arc<Decl>> {
            self.decls.get(f).cloned()
        }
    }
}

#[cfg(test)]
mod extern_boxed_tests {
    use super::test_env::Decls;
    use super::*;
    use crate::types::{DeclInfo, FnBody, Instr, Param, Terminal};

    fn p(x: VarId, ty: IrType) -> Param {
        Param {
            x,
            borrow: false,
            ty,
        }
    }

    /// `name`, an extern of C function `sym` with owned `params` and result `ty`, and its boxed
    /// version as Lean's `ExplicitBoxing` writes it (every parameter an object, a scalar result
    /// boxed).
    fn extern_and_boxed(
        name: &str,
        sym: &str,
        params: Vec<Param>,
        ty: IrType,
    ) -> [(Name, Arc<Decl>); 2] {
        let n = Name::from_dotted(name);
        let r = params.len() as VarId + 1;
        let args = params.iter().map(|q| Arg::Var(q.x)).collect();
        let mut instrs = vec![Instr::Vdecl(r, ty.clone(), Expr::Fap(n.clone(), args))];
        let ret = if ty.is_scalar() {
            instrs.push(Instr::Vdecl(
                r + 1,
                IrType::Object,
                Expr::Box(ty.clone(), r),
            ));
            r + 1
        } else {
            r
        };
        let boxed = Decl::Fdecl {
            name: n.str("_boxed"),
            params: params.iter().map(|q| p(q.x, IrType::Object)).collect(),
            ty: IrType::Object,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(ret)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: ret,
            },
        };
        let ext = Decl::Extern {
            name: n.clone(),
            params,
            ty,
            ext: vec![ExternEntry::Standard(Name::from_dotted("c"), sym.into())],
        };
        [(n.str("_boxed"), Arc::new(boxed)), (n, Arc::new(ext))]
    }

    /// The C function of the first extern: the sum of two small numbers.
    extern "C" fn add_small(a: Obj, b: Obj) -> Obj {
        abi::lean_box(abi::lean_unbox(a) + abi::lean_unbox(b))
    }

    /// The string the test passes the second extern.
    static STRING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    /// The C function of the second, whose irrelevant first parameter Lean's C convention drops:
    /// a small number times 1000, plus 1 when its first argument is the test's string, as a
    /// `UInt32`.
    extern "C" fn size_and(s: Obj, i: Obj) -> u32 {
        let is_string = s as usize == STRING.load(std::sync::atomic::Ordering::SeqCst);
        (abi::lean_unbox(i) * 1000 + usize::from(is_string)) as u32
    }

    /// spec 002 FR30, spec 015 FR1: an extern of Lean's libraries whose boxed wrapper only their
    /// compiled code defined runs its boxed version compiled just in time, which calls the
    /// extern's C function as Lean's C backend does: the irrelevant parameter left out, objects
    /// passed through, a scalar result boxed. A closure over that code is saved as one over the boxed
    /// version (spec 015 FR86).
    #[test]
    fn an_extern_without_its_wrapper_calls_its_c_function() {
        // Lean's runtime (the boxing and allocation the compiled code calls), as tests/live.rs
        // loads it: the toolchain's `libleanshared.so`, which `dlopen` loads into this process
        // (spec 035 FR12: no static thread-local storage).
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        // The C functions' names are no runtime import (`every_runtime_import_is_listed` reads
        // `lean_` and `slean_` names in this file).
        abi::register_symbol("extern_test_add_small", add_small as *const () as usize);
        abi::register_symbol("extern_test_size_and", size_and as *const () as usize);
        let mut decls = FxMap::default();
        decls.extend(extern_and_boxed(
            "Init.TestExt.add",
            "extern_test_add_small",
            vec![p(1, IrType::Object), p(2, IrType::Object)],
            IrType::Object,
        ));
        decls.extend(extern_and_boxed(
            "Init.TestExt.sizeAnd",
            "extern_test_size_and",
            vec![
                p(1, IrType::Erased),
                p(2, IrType::Object),
                p(3, IrType::Object),
            ],
            IrType::UInt32,
        ));
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls));
        let code = |n: &str| env.code(intern(&Name::from_dotted(n))).unwrap();
        let add = compile_extern_boxed(env.clone(), &code("Init.TestExt.add"))
            .expect("the first extern's boxed version");
        let (stands_for, _) = compiled_at(add).expect("what a closure over it stands for");
        assert!(stands_for.is(&code("Init.TestExt.add._boxed")));
        let size_and = compile_extern_boxed(env.clone(), &code("Init.TestExt.sizeAnd"))
            .expect("the second extern's boxed version");
        // SAFETY: the boxed versions take and return objects.
        unsafe {
            let add: extern "C" fn(Obj, Obj) -> Obj = std::mem::transmute(add);
            assert_eq!(
                abi::lean_unbox(add(abi::lean_box(12), abi::lean_box(18))),
                30
            );
            let size_and: extern "C" fn(Obj, Obj, Obj) -> Obj = std::mem::transmute(size_and);
            let s = abi::mk_string("héllo");
            STRING.store(s as usize, std::sync::atomic::Ordering::SeqCst);
            let r = size_and(abi::lean_box(0), s, abi::lean_box(1));
            assert_eq!(abi::lean_unbox(r), 1001);
        }
    }

    /// spec 015 FR79: compiled code calls the C function an extern names only where stock Lean's process
    /// has the code of the extern's module; elsewhere it asks the interpreter, which has none. The C
    /// function may be one the compiler has inline (an addition), or one of the process.
    #[test]
    fn an_extern_of_an_interpreted_module_is_not_its_c_function() {
        abi::register_symbol("extern_test_add_small", add_small as *const () as usize);
        for sym in ["lean_nat_add", "extern_test_add_small"] {
            let f = Name::from_dotted("Own.f");
            let decls = || {
                let params = vec![p(1, IrType::Object), p(2, IrType::Object)];
                extern_and_boxed("Own.f", sym, params, IrType::Object)
                    .into_iter()
                    .collect::<FxMap<_, _>>()
            };
            let callee = |env: Decls| {
                let env = Arc::new(env);
                let mut jit = Jit::new_tier(env.clone(), env, false).unwrap();
                // (an addition is computed in place of its call, spec 015 FR46)
                let adds = nat_op(&jit, &f).is_some();
                match jit.callee(&f, intern(&f)).unwrap() {
                    Callee::Interp(_) if !adds => "the interpreter",
                    Callee::Inline { .. } | Callee::Direct { .. } => "the C function",
                    _ => "something else",
                }
            };
            assert_eq!(
                callee(Decls::interpreted(decls())),
                "the interpreter",
                "{sym}"
            );
            assert_eq!(callee(Decls::new(decls())), "the C function", "{sym}");
        }
    }

    /// spec 003 FR25: a call of a user's function is of nothing else that this process has under the
    /// function's own name, but of a function of Lean's library it is of slean's.
    #[test]
    fn a_users_function_is_no_other_of_its_name() {
        abi::register_symbol("l_Own_g", add_small as *const () as usize);
        let g = Name::from_dotted("Own.g");
        let decls = || {
            let d = Decl::Fdecl {
                name: g.clone(),
                params: vec![p(1, IrType::Object), p(2, IrType::Object)],
                ty: IrType::Object,
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Ret(Arg::Var(1)),
                },
                info: Default::default(),
            };
            FxMap::from_iter([(g.clone(), Arc::new(d))])
        };
        let callee = |env: Decls| {
            let env = Arc::new(env);
            let mut jit = Jit::new_tier(env.clone(), env, false).unwrap();
            jit.callee(&g, intern(&g)).unwrap()
        };
        assert!(matches!(
            callee(Decls::interpreted(decls())),
            Callee::Interp(_)
        ));
        assert!(matches!(callee(Decls::new(decls())), Callee::Direct { .. }));
    }
}

#[cfg(test)]
mod scoped_root_tests {
    use super::test_env::Decls;
    use super::*;
    use crate::code::compile_in;
    use crate::types::{DeclInfo, FnBody, Param, Terminal};

    /// spec 015 FR78: a function of a precompiled module that ran often, whose name the environment
    /// gives another module's function, is left to the interpreter: nothing is compiled for it, nor
    /// the other function in its place.
    #[test]
    fn a_hot_function_is_not_compiled_from_another_of_its_name() {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let name = Name::from_dotted("ScopedRoot.help");
        let params = vec![Param {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        }];
        let decl = Arc::new(Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: IrType::Object,
            body: FnBody {
                instrs: Vec::new(),
                term: Terminal::Ret(Arg::Var(1)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: 1,
            },
        });
        let decls = [(name.clone(), decl.clone())].into_iter().collect();
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls));
        let hot = |scope| {
            let code = compile_in(scope, &decl).unwrap();
            compile_hot(env.clone(), &code, &Default::default());
            code.jit.get().cloned().flatten().is_some()
        };
        let others = || env.code(intern(&name)).unwrap().jit.get().is_some();
        let module = Scope::Module(intern(&Name::from_dotted("ScopedRoot")));
        assert!(!hot(module) && !others());
        // (the environment's own function of that name is compiled)
        hot(Scope::Env);
        assert!(others());
    }
}

#[cfg(test)]
mod release_order_tests {
    use super::test_env::Decls;
    use super::*;
    use crate::types::{DeclInfo, FnBody, Instr, Param, Terminal};
    use std::ffi::c_void;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    /// The slot the finalizer reads (an array's element, an object's field), and what it held
    /// when the finalizer ran.
    static SLOT: AtomicUsize = AtomicUsize::new(0);
    static SEEN: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn finalize(_: *mut c_void) {
        let slot = SLOT.load(SeqCst) as *const usize;
        // SAFETY: the test points `SLOT` at a slot of a live object before each release.
        SEEN.store(unsafe { *slot }, SeqCst);
    }

    extern "C" fn foreach(_: *mut c_void, _: Obj) {}

    /// An external object (`lean_alloc_external`) whose finalizer is [`finalize`].
    fn external() -> Obj {
        type Register = unsafe extern "C" fn(
            extern "C" fn(*mut c_void),
            extern "C" fn(*mut c_void, Obj),
        ) -> *mut c_void;
        // SAFETY: the runtime's `lean_register_external_class`, with lean.h's signature; the
        // object is `lean_alloc_external`'s: a small object of 24 bytes, header and two words.
        unsafe {
            let register: Register =
                std::mem::transmute(abi::lookup_symbol("lean_register_external_class"));
            let class = register(finalize, foreach);
            let o = abi::lean_alloc_small_object(24);
            (*o).m_rc = 1;
            (*o).m_tag = 254; // LeanExternal
            (*o).m_other = 0;
            *(o as *mut *mut c_void).add(1) = class;
            *(o as *mut *mut c_void).add(2) = std::ptr::null_mut();
            o
        }
    }

    fn p(x: VarId, ty: IrType) -> Param {
        Param {
            x,
            borrow: false,
            ty,
        }
    }

    /// `name params := let r := e; ret r`, `r` the variable after the parameters.
    fn fdecl(name: &str, params: Vec<Param>, e: Expr) -> (Name, Arc<Decl>) {
        let r = params.len() as VarId + 1;
        let n = Name::from_dotted(name);
        let d = Decl::Fdecl {
            name: n.clone(),
            params,
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(r, IrType::Object, e)],
                term: Terminal::Ret(Arg::Var(r)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: r,
            },
        };
        (n, Arc::new(d))
    }

    /// The unboxed entry of `name`, compiled just in time from `decls`.
    fn compiled(decls: &FxMap<Name, Arc<Decl>>, name: &str) -> usize {
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls.clone()));
        let code = env.code(intern(&Name::from_dotted(name))).unwrap();
        compile_hot(env, &code, &Default::default());
        code.jit.get().cloned().flatten().expect("compiled").unboxed
    }

    /// spec 015 FR45: a slot is overwritten before the value it held is released. That covers
    /// compiled code's `Array.uset` (an array's element replaced) and `reset` (an object's fields
    /// released), and the interpreter's `lean_ctor_release`. A finalizer the release runs (here
    /// the old value's, an external object's) sees the slot's new value, never the object it is
    /// freeing (alloc-proof's bug IR-2).
    #[test]
    fn a_slot_is_overwritten_before_its_old_value_is_released() {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        // The runtime's module initialization makes its registry of external classes; Lean's
        // own is not idempotent.
        static INIT: slean_base::sync::Once = slean_base::sync::Once::new();
        // SAFETY: the loaded runtime's function, which takes no arguments, run once.
        INIT.call_once(|| unsafe { abi::lean_initialize_runtime_module() });
        let uset = Name::from_dotted("T.uset");
        let mut decls = FxMap::default();
        decls.insert(
            uset.clone(),
            Arc::new(Decl::Extern {
                name: uset.clone(),
                params: vec![
                    p(1, IrType::Object),
                    p(2, IrType::USize),
                    p(3, IrType::Object),
                ],
                ty: IrType::Object,
                ext: vec![ExternEntry::Standard(
                    Name::from_dotted("c"),
                    "lean_array_uset".into(),
                )],
            }),
        );
        let args = vec![Arg::Var(1), Arg::Var(2), Arg::Var(3)];
        decls.extend([
            fdecl(
                "T.set",
                vec![
                    p(1, IrType::Object),
                    p(2, IrType::USize),
                    p(3, IrType::Object),
                ],
                Expr::Fap(uset, args),
            ),
            fdecl("T.reset", vec![p(1, IrType::Object)], Expr::Reset(1, 1)),
        ]);
        let set = compiled(&decls, "T.set");
        let reset = compiled(&decls, "T.reset");
        // SAFETY: the compiled functions have these signatures; the objects are live and
        // exclusive where the code releases them.
        unsafe {
            let a = abi::lean_alloc_array(1, 1);
            *abi::lean_array_cptr(a) = external();
            SLOT.store(abi::lean_array_cptr(a) as usize, SeqCst);
            let set: extern "C" fn(Obj, usize, Obj) -> Obj = std::mem::transmute(set);
            let v = abi::lean_box(7);
            let r = set(a, 0, v);
            assert_eq!(r, a);
            assert_eq!(
                SEEN.load(SeqCst),
                v as usize,
                "uset: the element is replaced first"
            );
            abi::lean_dec_ref(r);

            let x = abi::lean_alloc_ctor(0, 1, 0);
            abi::lean_ctor_set(x, 0, external());
            SLOT.store(abi::lean_ctor_obj_cptr(x) as usize, SeqCst);
            let reset: extern "C" fn(Obj) -> Obj = std::mem::transmute(reset);
            let r = reset(x);
            assert_eq!(r, x);
            assert_eq!(
                SEEN.load(SeqCst),
                abi::lean_box(0) as usize,
                "reset: the field is cleared first"
            );
            abi::lean_free_object(r);

            let y = abi::lean_alloc_ctor(0, 1, 0);
            abi::lean_ctor_set(y, 0, external());
            SLOT.store(abi::lean_ctor_obj_cptr(y) as usize, SeqCst);
            SEEN.store(0, SeqCst);
            abi::lean_ctor_release(y, 0);
            assert_eq!(
                SEEN.load(SeqCst),
                abi::lean_box(0) as usize,
                "lean_ctor_release: the field is cleared first"
            );
            abi::lean_free_object(y);
        }
    }
}
