//! Native code for IR declarations with Cranelift (milestone I2).
//!
//! Each declaration becomes a function with the C ABI that Lean's C backend gives it
//! (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.37.0): parameters of their C types with `void`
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
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;

use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, UserFuncName,
    condcodes::IntCC, types,
};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{CodegenError, Context};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{
    DataId, FuncId, Linkage, Module, ModuleError, ModuleReloc, ModuleRelocTarget,
    default_libcall_names,
};

use crate::abi::{
    self, Obj,
    Runtime::{self, *},
};
use crate::c_fn::{CFn, Counts};
use crate::code::{FnId, intern, name_of};
use crate::field_reads::{Read, Reads, Watched};
use crate::interp::{self, Env, Named, SharedEnv};
use crate::name::{Name, Owner};
use crate::native::{self, Kind};
use crate::numbers;
use crate::opt::judged::Judged;
use crate::opt::own::Granted;
use crate::opt::{loops, reuse};
use crate::types::*;
pub(crate) use convention::takes_as_passed;
use convention::{Convention, Target};
use places::Place;
use small::NatDef;

pub mod aot;
mod choices;
mod circles;
mod convention;
mod damage;
mod divisor;
pub(crate) mod escape;
mod frames;
mod given;
mod hands;
mod inline;
mod ir_dump;
mod known_words;
pub mod leans;
mod leaves;
mod moves;
pub(crate) mod ops;
mod perf_map;
mod places;
pub mod plugin;
mod registers;
pub mod rest;
pub mod runtime_computes;
pub mod shim;
mod slots;
mod small;
mod stack_alloc;
pub mod users;
#[cfg(test)]
mod written;
pub(crate) use stack_alloc::fits_frame;

/// What the compiler needs to know about the declarations it compiles and calls.
/// spec 003 FR21: `Send + Sync`: compiled batches and their compile threads keep it, so an
/// environment over a thread's objects is no `JitEnv` (a shared copy of it is: [`Env::shared`]).
pub trait JitEnv: Env + Send + Sync {
    /// The IR declaration of `f`, its body included.
    fn body(&self, f: &Name) -> Option<Arc<Decl>>;

    /// spec 046 FR11: the constant `c`, where its body is its value: not one that an initializer sets. `attribute [init f] c`
    /// after `c`'s definition leaves it a body, which nothing runs.
    fn constant(&self, c: &Name) -> Option<Arc<Decl>> {
        let d = self.body(c)?;
        (d.params().is_empty() && !self.has_init_attr(c)).then_some(d)
    }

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

    /// The imported module that declares `f`, for an environment that an object for a program is compiled in; none for any other.
    fn declared_in(&self, f: &Name) -> Option<Name> {
        let _ = f;
        None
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

/// A C function that compiled code calls by its name. Whatever the code generator calls so is one of these, besides what the IR itself names, and what
/// only an object's link finds ([`Translator::linked_func`]): so code that's compiled just in time finds each, in a program without names, too.
#[derive(Clone, Copy)]
pub(crate) enum InC {
    /// The runtime's ([`abi::of_the_runtime`]).
    Of(Runtime),
    /// slean-ir's own, whose address the module has ([`Jit::on`]).
    AddHeartbeats,
    /// The C library's, which every process has.
    Sqrt,
    Sqrtf,
}

impl From<Runtime> for InC {
    fn from(f: Runtime) -> InC {
        InC::Of(f)
    }
}

impl InC {
    fn name(self) -> &'static str {
        match self {
            InC::Of(f) => f.name(),
            InC::AddHeartbeats => "slean_ir_add_heartbeats",
            InC::Sqrt => "sqrt",
            InC::Sqrtf => "sqrtf",
        }
    }
}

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
#[repr(C)]
pub(crate) struct EntrySlot {
    addr: std::sync::atomic::AtomicUsize,
    /// The same once the function was compiled again thoroughly (spec 015 FR12), and 0 before: where its quick code goes on.
    thorough: std::sync::atomic::AtomicUsize,
    /// The code whose entry this is, kept alive so that no other code takes its address (the
    /// slots' key).
    code: Arc<crate::code::Code>,
    /// The first environment that compiled the code, or code that calls it ([`entry_slot`]).
    env: rt::HandleEnv,
}

impl EntrySlot {
    /// The address of the entry, which compiled code reads: the slot's own, and so its code's.
    pub(crate) fn key(&'static self) -> usize {
        self.addr.as_ptr() as usize
    }

    /// The slot with that key.
    ///
    /// # Safety
    /// It's one that [`EntrySlot::key`] gave.
    #[inline(always)]
    pub(crate) unsafe fn at(key: usize) -> &'static EntrySlot {
        // SAFETY: the caller's; the entry is the slot's first field, and no slot is ever freed.
        unsafe { &*(key as *const EntrySlot) }
    }

    /// The function's newest code, 0 before the first.
    #[inline(always)]
    pub(crate) fn entry(&self) -> usize {
        self.addr.load(std::sync::atomic::Ordering::Acquire)
    }

    pub(crate) fn code(&self) -> &Arc<crate::code::Code> {
        &self.code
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
                addr: std::sync::atomic::AtomicUsize::new(0),
                thorough: std::sync::atomic::AtomicUsize::new(0),
                code: code.clone(),
                env: env.clone(),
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
    known: &crate::interp::KnownCodes<'_>,
) {
    slean_base::mem::for_the_process(|| compile_hot_there(env, code, known))
}
fn compile_hot_there(
    env: Arc<dyn JitEnv>,
    code: &crate::code::Code,
    known: &crate::interp::KnownCodes<'_>,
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
    known: &crate::interp::KnownCodes<'_>,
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
        let mut its_names = code.names;
        if id != code.id {
            let Some((c, native)) = known(used) else {
                continue;
            };
            its_names = c.names;
            // Native code already (Lean's libraries, a plugin's): called directly.
            if native || c.calls.load(std::sync::atomic::Ordering::Relaxed) == 0 {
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
        let its = match known(used) {
            Some((c, _)) if id != code.id => Some(c),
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
        if id == code.id && n.owner().is_none() && !native::told_of(&**env, code, &n) {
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
        // spec 015 FR9: it has the values of the call from outside that it's in, and the interpreter knows which that is.
        if let Some((c, by)) = crate::fixed::comes_to(&**env, &n) {
            if id == code.id {
                return Err(format!(
                    "it can come to `{c}`, which each call computes anew: `{by}` may give something else"
                ));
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
        if id != code.id && known(used).is_some_and(|(c, _)| c.jit.get().is_some()) {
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
            let used = intern(&n.used_by(its_names));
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
    // Every entry slot first: quick code calls its own batch through them, and a closure goes to the entry of its function's slot, which has to be
    // there as soon as `Code::jit`, set below, says that there's code. (What was compiled before calls these functions from here on.)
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
    for &(n, ref c, unboxed, slot) in &published {
        if n.last_str() != Some("_boxed") || !addr.contains_key(&n.prefix()) {
            n_compiled += 1;
        }
        // (a boxed wrapper's own entry takes and returns objects: the interpreter runs it so, for
        // stub closures, which run the boxed version of a function)
        let boxed = boxed_version(&**env, n).and_then(|b| addr.get(&b).copied());
        let _ = c.jit.set(Some(crate::code::JitCode {
            unboxed,
            boxed,
            tells: jit.tells(n),
            slot,
        }));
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

/// The C function that a call of `f` is, if slean knows it ([`Signature::c_fn`]).
fn c_fn(env: &dyn JitEnv, f: &Name) -> Option<CFn> {
    env.signature(f)?.c_fn()
}

/// Whether compiled code has instructions of its own for the C function `sym`, and so never calls it (spec 015 FR117).
pub fn has_instructions(sym: &str) -> bool {
    CFn::of(sym).is_some_and(ops::has_machine_code)
}

/// Whether this process has the C function `sym`: `lean.h`'s inline one as compiled code writes it, or one
/// slean's own program or a loaded library defines.
pub fn has_c_function(sym: &str) -> bool {
    has_instructions(sym) || !abi::lookup_native(sym).is_null()
}

/// The boxed version of `extern` declaration `code` (`X._boxed`, which Lean's `ExplicitBoxing`
/// adds for every extern), compiled just in time and not registered: what the interpreter calls
/// for an extern this process has neither a boxed wrapper nor an own symbol of (the all-Rust
/// binary links no compiled Init or Std, spec 002 FR30). Its call of the extern goes to the C
/// function as Lean's C backend calls it (`emitSimpleExternalCall`: the irrelevant parameters
/// dropped, scalars passed and returned unboxed), or to its `lean.h` lowering ([`Jit::callee`]),
/// so it never calls itself. `None` for an extern without a C function this process has, or
/// without a boxed version. (A function of [`Signature::in_lean`]'s calls instructions the same way.)
pub fn compile_extern_boxed(env: Arc<dyn JitEnv>, code: &crate::code::Code) -> Option<usize> {
    slean_base::mem::for_the_process(|| compile_extern_boxed_there(env, code))
}
fn compile_extern_boxed_there(env: Arc<dyn JitEnv>, code: &crate::code::Code) -> Option<usize> {
    // spec 015 FR78: what is compiled is the function this environment gives the name, `code` itself.
    if !native::told_of(&*env, code, &code.name) {
        return None;
    }
    let called = env.signature(&code.name)?;
    if called.in_lean().is_none() {
        native::c_function(&called, code.names)?;
    }
    // (none of a loaded library's: it has its own)
    env.body(&code.name)?;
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
/// frames go on in it at their next run ([`Translator::count_run`]). A failure leaves the quick code in
/// place. Logged as `tier 2: <f> (...)` like [`compile_hot`]'s batches.
fn tier_up(slot: usize, f: FnId) {
    let Some(batch) = quick_batches().lock().unwrap().get(&slot).cloned() else {
        return;
    };
    let Some(env) = batch.env.get() else {
        return;
    };
    if batch
        .started
        .swap(true, std::sync::atomic::Ordering::AcqRel)
    {
        return;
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
                if let Some(slot) = publish(&jit, &c, unboxed) {
                    let release = std::sync::atomic::Ordering::Release;
                    slot.thorough.store(unboxed, release);
                    let _ = c.tier2.set(crate::code::JitCode {
                        unboxed,
                        boxed,
                        tells: jit.tells(n),
                        slot: slot.key(),
                    });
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
    /// into the calling code's `cell` (`[initialized, value]`), unless computing it panics ([`interp::panics`]): then the code asks here each time.
    /// The handle's cache holds a
    /// reference of its own, so the value outlives the interpreter that computed it, and the value
    /// is marked multi-threaded, since compiled code on any thread reads it through `cell`. It is
    /// not marked persistent: that would wait for every task the value holds (`lean_task_get`),
    /// a deadlock when one is still pending.
    pub unsafe extern "C-unwind" fn load(h: *const Handle, d: *const Named, cell: *mut u64) -> u64 {
        // SAFETY: called by compiled code with its handle, a constant it names (never freed) and
        // that constant's two-word cell (aligned for atomic access); the cached value holds a
        // reference of its own.
        unsafe {
            let v = held(h, &*d);
            if !interp::panics(&*d) {
                use std::sync::atomic::{AtomicU64, Ordering};
                (*(cell.add(1) as *const AtomicU64)).store(v, Ordering::Release);
                (*(cell as *const AtomicU64)).store(1, Ordering::Release);
            }
            v
        }
    }

    /// [`load`]'s value: the first one, which the handle holds.
    unsafe fn held(h: *const Handle, d: &Named) -> u64 {
        // SAFETY: `load`'s.
        unsafe {
            let f = d.f;
            let cached = (*h).consts.read().unwrap().get(&f).copied();
            if let Some(v) = cached.filter(|_| !interp::panics(d)) {
                return v;
            }
            with_interpreter_for(h, d, |i| {
                let v = i.load_const(f);
                let mut all = (*h).consts.write().unwrap();
                *all.entry(f).or_insert_with(|| {
                    if i.returns_obj(f) && !abi::lean_is_scalar(v as Obj) {
                        abi::lean_inc(v as Obj);
                        abi::lean_mark_mt(v as Obj);
                    }
                    v
                })
            })
        }
    }

    /// spec 015 FR9: the value of the constant `d`, borrowed as [`load`]'s, where that can hold a closure which holds an environment: the one that the
    /// evaluation has that runs now.
    pub unsafe extern "C-unwind" fn own_load(h: *const Handle, d: *const Named) -> u64 {
        // SAFETY: called by compiled code with its handle and a constant it names (never freed).
        unsafe {
            if let Some(v) = interp::own_constant(&*d, || own_env(h)) {
                return v;
            }
            match abi::session_hooks() {
                Some(_) => session_load(h, d),
                None => held(h, &*d),
            }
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

    /// [`pap`], where `d` has code compiled just in time, whose entry is kept at `slot`, which takes `params` objects and tells evaluations apart (spec
    /// 015 FR9): a closure that holds the environment of the evaluation that's on.
    pub unsafe extern "C-unwind" fn pap_at_home(
        h: *const Handle,
        d: *const Named,
        args: *mut Obj,
        n: u32,
        params: u32,
        slot: usize,
    ) -> Obj {
        // SAFETY: called by compiled code with `n` owned arguments, and with a slot's key. The evaluation that's on is one of an environment that
        // gives `d`: this code tells evaluations apart as well, so either the interpreter entered it, which asked for that, or a closure that holds
        // its environment.
        unsafe {
            let given = std::slice::from_raw_parts(args, n as usize);
            let made = interp::home::closure(slot, params as usize, given);
            made.unwrap_or_else(|| pap(h, d, args, n))
        }
    }

    pub unsafe extern "C-unwind" fn unreachable() -> ! {
        interp::throw("unreachable code")
    }

    pub unsafe extern "C-unwind" fn incomplete_case() -> ! {
        interp::throw(crate::code::INCOMPLETE_CASE)
    }

    /// Raises the interpreter error `msg` (`len` bytes of UTF-8).
    pub unsafe extern "C-unwind" fn throw(msg: *const u8, len: usize) -> ! {
        // SAFETY: the caller's bytes.
        unsafe { interp::slean_ir_throw(msg, len) }
    }

    /// Compiles the batch of `f`, which ran often in code compiled quickly, again thoroughly (spec
    /// 015 FR12), once.
    pub extern "C-unwind" fn tier_up(slot: u64, f: u32) {
        // (spec 015 FR2: Lean compiles nothing here)
        abi::without_heartbeats(|| super::tier_up(slot as usize, f));
    }

    /// Symbol names and addresses of the entry points.
    pub fn symbols() -> Vec<(&'static str, *const u8)> {
        vec![
            ("slean_ir_rt_call", call as *const u8),
            ("slean_ir_rt_load", load as *const u8),
            ("slean_ir_rt_session_load", session_load as *const u8),
            ("slean_ir_rt_own_load", own_load as *const u8),
            ("slean_ir_rt_pap", pap as *const u8),
            ("slean_ir_rt_pap_at_home", pap_at_home as *const u8),
            ("slean_ir_rt_unreachable", unreachable as *const u8),
            ("slean_ir_rt_incomplete_case", incomplete_case as *const u8),
            ("slean_ir_rt_throw", throw as *const u8),
            ("slean_ir_rt_tier_up", tier_up as *const u8),
            (
                "slean_ir_rt_field_read",
                crate::field_reads::tell as *const u8,
            ),
            ("slean_ir_rt_place_moves", crate::places::moves as *const u8),
            ("slean_ir_rt_place_made", crate::places::made as *const u8),
            ("slean_ir_rt_sees", crate::numbers::sees as *const u8),
            ("slean_ir_rt_looks", crate::numbers::looks_into as *const u8),
            (
                "slean_ir_rt_looks_opened",
                crate::numbers::looks_into_opened as *const u8,
            ),
            (
                "slean_ir_rt_cannot_look",
                crate::numbers::cannot_look as *const u8,
            ),
            ("slean_ir_rt_asked", crate::numbers::asked as *const u8),
            (
                "slean_ir_rt_made_anew",
                crate::numbers::made_anew as *const u8,
            ),
            (
                "slean_ir_rt_set_anew",
                crate::numbers::set_anew as *const u8,
            ),
            (
                "slean_ir_rt_made_like_one",
                crate::numbers::made_like_one as *const u8,
            ),
            (
                "slean_ir_rt_counts_on_otherwise",
                crate::numbers::counts_on_otherwise as *const u8,
            ),
        ]
    }
}

/// spec 046 FR12: the most range checks a case's dispatch chains; more runs of tags make a
/// `Switch` (a table, or a search tree).
const MAX_RANGE_CHECKS: usize = 3;

/// Those of a case's `entries` (each a tag and its block) that don't go to `otherwise` as every other tag does: what
/// must be compared.
fn apart_from(entries: &[(u128, ir::Block)], otherwise: ir::Block) -> Vec<(u128, ir::Block)> {
    let apart = entries.iter().filter(|&&(_, blk)| blk != otherwise);
    apart.copied().collect()
}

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

/// spec 015 FR10: the boxed version of the function `f`, by its name, where Lean's compiler makes one and `env` still has
/// it under that name ([`boxes`]). Only its code is entered in the place of `f`'s.
///
/// (One that's a boxed version itself has none, however many arguments it takes, and nobody is asked for it: whoever
/// compiles code that other runs find compiled asks a question that they would never ask, spec 043 FR34.)
fn boxed_version(env: &dyn JitEnv, f: &Name) -> Option<Name> {
    let d = env.signature(f)?;
    if !has_boxed_version(d.params(), d.result_type(), d.ext()) {
        return None;
    }
    // (its body names `f` as this does, whose function that is said with it; a signature may leave that out)
    let is_of = |b: &Name, f: &Name, d: &Signature| env.body(b).is_some_and(|b| boxes(&b, f, d));
    let of = (f.last_str() == Some("_boxed")).then(|| f.prefix());
    if of.is_some_and(|of| env.signature(&of).is_some_and(|d| is_of(f, &of, &d))) {
        return None;
    }
    let b = f.str("_boxed");
    is_of(&b, f, &d).then_some(b)
}

/// Whether the function `b` is what `ExplicitBoxing.mkBoxedVersion` makes of the function `g`, which `b` calls by `name`: it takes objects that it
/// owns, as the interpreter gives them to it (compiled code hasn't got a `void` parameter), calls `g` with them, each
/// unboxed where `g` takes a scalar, and returns what that returns, boxed where it is one. (The counts are its
/// compiler's, and balance.) Its name says nothing: a program may declare a function `g._boxed` too, in the place of the
/// one that Lean's compiler made.
pub fn boxes(b: &Decl, name: &Name, g: &impl Callable) -> bool {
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
            Instr::Vdecl(x, t, Expr::Fap(f, args)) if called.is_none() && f == name => {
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
        let checks = slean_base::thread::Builder::new().stack_size(1 << 30);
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
        let is_boxed = |d: &Decl| d.name().last_str() == Some("_boxed");
        let boxed = decls.iter().filter(|d| is_boxed(d));
        let pairs = boxed.filter_map(|b| Some((b, *by_name.get(&b.name().prefix())?)));
        let pairs: Vec<(&Decl, &Decl)> = pairs.collect();
        for (i, (b, g)) in pairs.iter().enumerate() {
            assert!(boxes(b, g.name(), *g), "{}", b.name());
            let another = pairs[(i + 1) % pairs.len()].1;
            assert!(
                pairs.len() < 2 || !boxes(b, another.name(), another),
                "{}",
                b.name()
            );
        }
        // Lean makes one of these functions, and of no other.
        for d in decls.iter().filter(|d| !is_boxed(d)) {
            let has = by_name.contains_key(&d.name().str("_boxed"));
            let says = has_boxed_version(d.params(), d.result_type(), d.ext());
            assert_eq!(says, has, "{}", d.name());
        }
        pairs.len()
    }
}

/// How generated code calls a function.
#[derive(Clone)]
enum Callee {
    /// A function of this module or a native one, by symbol, with its declaration and how it is called.
    Direct {
        func: FuncId,
        decl: Signature,
        how: Convention,
    },
    /// A native function reached through its boxed wrapper (`f._boxed`, every parameter an
    /// owned object), as the interpreter calls native code; `how` is the wrapper's.
    Boxed {
        func: FuncId,
        decl: Signature,
        how: Convention,
    },
    /// An `extern` whose C function `lean.h` defines inline, emitted inline ([`ops`]).
    Inline { f: CFn, decl: Signature },
    /// A function only the interpreter can run.
    Interp(Signature),
    /// A function compiled just in time earlier, at this address (its C signature), or, when it may
    /// be compiled again (spec 015 FR12's two tiers), at the address its entry slot holds then;
    /// a function of the batch being compiled through its slot, or `direct` while the slot is
    /// still empty. A slot read as empty falls back to `addr` or `direct`: never a call of 0.
    Absolute {
        addr: usize,
        decl: Signature,
        how: Convention,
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
        /// Functions whose unwind information isn't registered yet, each with where that is behind its beginning ([`frames`]).
        #[cfg(windows)]
        unwind: Vec<(FuncId, usize)>,
        /// spec 010 FR103: the users' functions defined whose code has no address yet, each with its size.
        users: Vec<(FuncId, usize)>,
        /// spec 015 FR35 (`SLEAN_DEBUG=perf-map`): the functions defined whose perf map entries
        /// wait for their address: each one's code size and name.
        perf: Vec<(FuncId, usize, String)>,
    },
    /// Into an object file ([`aot`]).
    Aot(Box<aot::Unit>),
}

/// The function being defined, and what's asked of it once anybody needs it.
struct Defined {
    judged: Judged,
    /// Which of its calls [`Judged::once`] finds ([`Jit::once`]).
    once: std::cell::OnceCell<crate::code::FxSet<VarId>>,
    /// Whether the check of ownership says yes to it as it is ([`Jit::right_to_hand_over`]).
    right: std::cell::OnceCell<bool>,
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
    /// of the shared helpers (large batches compiled quickly: [`RC_INLINE_MAX`]).
    inline_rc: bool,
    /// spec 015 FR66: whether the machine can choose by a subtraction's borrow ([`chooses_by_borrow`]).
    by_borrow: bool,
    /// spec 015 FR123: whether short numbers are divided apart from long ones ([`divides_short_apart`]).
    short_apart: bool,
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
    /// spec 046 FR3: the unit's functions returning a constructor in registers: their internal
    /// entries and layouts.
    mv: FxMap<FnId, (FuncId, Arc<crate::conv::mv::Layout>)>,
    /// spec 046 FR3: the layout the function being defined returns in registers (it is an internal
    /// entry), if any.
    mv_returns: Option<Arc<crate::conv::mv::Layout>>,
    /// spec 046 FR10: the inner entries of the unit's functions, and how many bytes of the stack they're given ([`circles`]).
    inner: FxMap<FnId, (FuncId, usize)>,
    /// spec 046 FR7: the unit's persistent closures capturing nothing, by function.
    static_closures: FxMap<FuncId, DataId>,
    /// spec 015 FR9: which of the batch's functions tell evaluations apart ([`crate::fixed::tells`]).
    tells: crate::code::FxSet<FnId>,
    /// spec 015 FR25: the constructors of the function being defined that live in its stack frame
    /// ([`Judged::frame`]).
    stack_ctors: crate::opt::own::InFrame,
    now: Option<Defined>,
    /// spec 015 FR24: which parameters of the functions compiled together leave what they are given untouched.
    promises: Arc<escape::Promises>,
    /// spec 015 FR23: the placeholders of the constructors scalar replacement removed, where the
    /// allocation's heartbeat is still charged (as `lean_alloc_small` counts one per object).
    alloc_charges: crate::code::FxSet<VarId>,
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
pub(crate) const fn constructor_header_rest(tag: u32, objs: u32, size: usize) -> u32 {
    (size as u32 & 0xffff) | ((objs & 0xff) << 16) | ((tag & 0xff) << 24)
}

/// Whether Cranelift's IR verifier checks each function compiled: in debug builds (so `cargo
/// test` checks every function the tests compile) and with `SLEAN_DEBUG=cranelift-verify`. It checks
/// the code without changing it, so object files do not depend on it.
fn verify_ir() -> bool {
    cfg!(debug_assertions) || slean_base::debug("cranelift-verify")
}

/// Why Cranelift made no code of `what`. An error that its verifier finds ([`verify_ir`]) is slean's, and is said on
/// standard error too: a function that isn't compiled just in time stays interpreted, and only the log says why.
fn not_compiled(what: impl std::fmt::Display, e: ModuleError) -> String {
    let why = format!("{what}: {e:?}");
    if of_the_verifier(&e) {
        slean_base::eprintln!("slean-ir: Cranelift's verifier: {why}");
    }
    why
}

/// spec 048 FR11: whether the registers and stack slots that each function's variables were given are held against what the function means
/// ([`registers::right`]): in debug builds, and with `SLEAN_DEBUG=registers`, which `cargo xtask slean` sets where it compiles Lean's
/// library. It checks the code without changing it, so object files do not depend on it.
fn check_registers() -> bool {
    cfg!(debug_assertions) || slean_base::debug("registers")
}

/// Compiles `ctx`'s function, `what`, as `func` of `module`, its registers checked if [`check_registers`]: one whose registers are wrong is
/// an error, like one that Cranelift doesn't compile, and so is one that the check wasn't shown.
fn define_code(
    module: &mut dyn Module,
    func: FuncId,
    ctx: &mut Context,
    what: impl std::fmt::Display,
) -> Result<Begins, String> {
    // (quick code is compiled again once it's hot, spec 015 FR12: its branches do until then)
    let algorithm = module.isa().flags().regalloc_algorithm();
    if algorithm != settings::RegallocAlgorithm::SinglePass {
        if let Err(why) = known_words::make(&mut ctx.func, module.isa()) {
            slean_base::logln!(
                "jit",
                "{what}: its tests stay, those too whose answer is known: {why}"
            );
        }
        if let Err(why) = choices::make(&mut ctx.func) {
            slean_base::logln!("jit", "{what}: its choices keep their branches: {why}");
        }
    }
    let mut compiles = || {
        let made = match module.isa() {
            isa if places::matter(isa) => define_in_place(module, func, ctx),
            isa if frames::are_told(isa) => frames::define(module, func, ctx),
            _ => module.define_function(func, ctx).map(|()| Begins(0)),
        };
        made.map_err(|e| not_compiled(&what, e))
    };
    let log = slean_base::log("registers");
    let is_quick = algorithm == settings::RegallocAlgorithm::SinglePass;
    let better = move |f: &regalloc2::Shown<'_>| made_better(f, is_quick);
    if !check_registers() && log.is_none() {
        return regalloc2::shown(std::rc::Rc::new(better), &mut compiles);
    }
    let said = std::rc::Rc::new(std::cell::Cell::new(None));
    let to = said.clone();
    let sees = move |f: &regalloc2::Shown<'_>| {
        // (what is compiled)
        let new = better(f);
        let made = new.as_ref().unwrap_or(f.made);
        let f = &regalloc2::Shown { made, ..*f };
        let before = to.take().unwrap_or(Ok(()));
        to.set(Some(before.and(registers::right(f))));
        if let Some(log) = &log {
            log.write(&registers::faults::lines(f));
        }
        new
    };
    let begins = regalloc2::shown(std::rc::Rc::new(sees), &mut compiles)?;
    let said = said.take();
    match said.unwrap_or(Err("nobody showed them".into())) {
        Ok(()) => Ok(begins),
        Err(why) => {
            let why = format!("{what}: its registers are wrong: {why}");
            slean_base::eprintln!("slean-ir: {why}");
            Err(why)
        }
    }
}

/// What the register allocator, the quick one or the thorough one, made of the function that is shown, with one slot for those that are never
/// needed at the same time (spec 015 FR125), and without the moves that change nothing (FR112). `None`: it stays.
fn made_better(f: &regalloc2::Shown<'_>, is_quick: bool) -> Option<regalloc2::Output> {
    if is_quick {
        // (compiled again once it's hot, FR12: its moves stay until then)
        return slots::shared(f, f.made, true);
    }
    let moved = moves::fewer(f).map(|edits| regalloc2::Output {
        edits,
        ..f.made.clone()
    });
    slots::shared(f, moved.as_ref().unwrap_or(f.made), false).or(moved)
}

/// How many bytes behind the beginning of what an object has of a function the function begins.
#[derive(Clone, Copy)]
struct Begins(u32);

/// Compiles `ctx`'s function as `func` of the object `module`, with as many bytes before it as its loops need to lie well
/// ([`places::of`]). Whoever writes the object has the function's symbol say where it begins.
fn define_in_place(
    module: &mut dyn Module,
    func: FuncId,
    ctx: &mut Context,
) -> Result<Begins, ModuleError> {
    ctx.compile(module.isa(), &mut Default::default())?;
    let code = ctx.compiled_code().expect("it was compiled");
    let least = code.buffer.min_alignment;
    let returns: Vec<u32> = code.buffer.call_sites().map(|c| c.ret_addr).collect();
    let place = places::of(code.code_buffer(), &code.bb_starts, &returns, least);
    // (nobody asks for one: at any multiple of what it needs)
    let place = place.unwrap_or(Place {
        align: least,
        behind: 0,
    });
    let of = |r| ModuleReloc::from_mach_reloc(r, &ctx.func, func);
    let linked: Vec<_> = code.buffer.relocs().iter().map(of).collect();
    // (x86-64's code has neither. They'd stay behind.)
    let within = |r: &ModuleReloc| matches!(r.name, ModuleRelocTarget::FunctionOffset(..));
    if code.constants.is_some() || linked.iter().any(within) {
        let why = "constants beside a function, or the address of a place in one";
        let why = CodegenError::Unsupported(why.into());
        return Err(ModuleError::Compilation(why));
    }
    put_in_place(module, func, place, code.code_buffer(), linked)
}

/// Puts the function `func` into the object `module` at `place`: its `code`, and what the linker writes there.
fn put_in_place(
    module: &mut dyn Module,
    func: FuncId,
    place: Place,
    code: &[u8],
    mut linked: Vec<ModuleReloc>,
) -> Result<Begins, ModuleError> {
    if let Some(log) = slean_base::log("places") {
        let all = module.declarations();
        log.write(&places::line(all, func, place, code, &linked));
    }
    let Place { align, behind } = place;
    linked.iter_mut().for_each(|r| r.offset += behind);
    let bytes = [&vec![places::NOTHING; behind as usize], code].concat();
    module.define_function_bytes(func, align.into(), &bytes, &linked)?;
    Ok(Begins(behind))
}

fn of_the_verifier(e: &ModuleError) -> bool {
    matches!(e, ModuleError::Compilation(CodegenError::Verifier(_)))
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
fn cranelift_settings(pic: bool, verify: bool) -> [(&'static str, &'static str); 9] {
    let b = |x: bool| if x { "true" } else { "false" };
    [
        ("use_colocated_libcalls", "false"),
        ("is_pic", b(pic)),
        ("opt_level", if pic { "speed" } else { "none" }),
        ("unwind_info", "true"),
        ("machine_code_cfg_info", b(pic)),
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

/// spec 035 FR42: the target that this process compiles object files for, where that's another one than this machine's. (Only a
/// build with the feature `every-platform`, which no release is, knows any.)
pub(crate) fn objects_for() -> Option<&'static str> {
    static TARGET: slean_base::sync::OnceLock<Option<String>> = slean_base::sync::OnceLock::new();
    let target = || {
        let asked = cfg!(feature = "every-platform");
        let asked = asked.then(|| slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.get());
        asked.flatten()?.into_string().ok()
    };
    TARGET.get_or_init(target).as_deref()
}

fn isa_of(pic: bool, quick: bool) -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
    isa_for(objects_for().filter(|_| pic), pic, quick)
}

/// [`isa_of`], for the target `target` rather than this machine's.
fn isa_for(
    target: Option<&str>,
    pic: bool,
    quick: bool,
) -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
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
    let builder = match target {
        Some(target) => cranelift_codegen::isa::lookup_by_name(target)
            .map_err(|e| format!("object files for {target}: {e}"))?,
        // spec 015 FR94: this CPU's own instructions are for code that runs here and nowhere else.
        None => cranelift_native::builder_with_options(!pic)
            .map_err(|e| format!("host not supported by cranelift: {e}"))?,
    };
    builder
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

/// spec 015 FR66: whether a choice by a subtraction's borrow is one instruction behind it. (Cranelift makes a number of the borrow first for
/// any machine but x86-64.)
fn chooses_by_borrow(isa: &dyn cranelift_codegen::isa::TargetIsa) -> bool {
    isa.name() == "x64"
}

/// spec 015 FR123: whether a division of 64 bits takes the machine longer than one of 32, also where the numbers are short: so it is on many
/// CPUs that have x86-64's instructions, and on none with ARM's.
fn divides_short_apart(isa: &dyn cranelift_codegen::isa::TargetIsa) -> bool {
    isa.name() == "x64"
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

/// The count of `o`, a tagged scalar perhaps if `check`. A scalar and a persistent object have none: they go on at `done`.
///
/// spec 015 FR62: whether the object is persistent (`m_rc` 0: a constant's value, what a module's initializer built) is asked first. That isn't
/// rare, and by one jump it's done, with no other code behind that, nor moves of the register allocator's, which places them in cold blocks.
fn count_of(b: &mut FunctionBuilder, o: ir::Value, check: bool, done: ir::Block) -> ir::Value {
    if check {
        let object = b.create_block();
        // (of a byte: a program has very many of these, and the instruction is 3 bytes shorter)
        let low = b.ins().ireduce(types::I8, o);
        let scalar = b.ins().band_imm_u(low, 1);
        b.ins().brif(scalar, done, &[], object, &[]);
        b.switch_to_block(object);
    }
    let rc = b.ins().load(types::I32, NOTRAP, o, 0);
    let counted = b.create_block();
    let persistent = b.ins().icmp_imm_s(IntCC::Equal, rc, 0);
    b.ins().brif(persistent, done, &[], counted, &[]);
    b.switch_to_block(counted);
    rc
}

/// `lean_inc_n` (`check`: `o` may be a tagged scalar), as `lean.h`'s `lean_inc_ref_n`:
/// single-threaded counts are incremented (wrapping into the sticky range on overflow),
/// thread-shared counts above `LEAN_RC_STICKY` atomically decremented, persistent and
/// stuck ones left alone.
fn emit_inc(b: &mut FunctionBuilder, o: ir::Value, n: RcAmount, check: bool) {
    let done = b.create_block();
    let rc = count_of(b, o, check, done);
    let [one, many, atomic] = [(); 3].map(|()| b.create_block());
    // (many threads')
    b.set_cold_block(many);
    b.set_cold_block(atomic);
    let shared = b.ins().icmp_imm_s(IntCC::SignedLessThan, rc, 0);
    b.ins().brif(shared, many, &[], one, &[]);
    b.switch_to_block(one);
    let rc2 = match n {
        RcAmount::Const(n) => b.ins().iadd_imm_s(rc, n as i64),
        RcAmount::Var(n) => b.ins().iadd(rc, n),
    };
    b.ins().store(NOTRAP, rc2, o, 0);
    b.ins().jump(done, &[]);
    b.switch_to_block(many);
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

/// `lean_dec` (`check`: `o` may be a tagged scalar) but for a last reference and a thread-shared one: `b` goes on in the block that these come
/// to, a cold one, with the count of `o`; and where everything goes on behind that.
fn emit_one_less(b: &mut FunctionBuilder, o: ir::Value, check: bool) -> (ir::Value, ir::Block) {
    let done = b.create_block();
    let rc = count_of(b, o, check, done);
    let [others, last] = [(); 2].map(|()| b.create_block());
    b.set_cold_block(last);
    let is_last = b.ins().icmp_imm_s(IntCC::SignedLessThanOrEqual, rc, 1);
    b.ins().brif(is_last, last, &[], others, &[]);
    b.switch_to_block(others);
    // (half as long as with -1 added)
    let one = b.ins().iconst(types::I32, 1);
    let rc2 = b.ins().isub(rc, one);
    b.ins().store(NOTRAP, rc2, o, 0);
    b.ins().jump(done, &[]);
    b.switch_to_block(last);
    (rc, done)
}

/// `lean_dec` (`check`: `o` may be a tagged scalar), calling `cold` (`lean_dec_ref_cold`) for a
/// last reference or a thread-shared one.
fn emit_dec(b: &mut FunctionBuilder, o: ir::Value, check: bool, cold: ir::FuncRef) {
    let (_, done) = emit_one_less(b, o, check);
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

/// The largest batch, in IR instructions, that counts references inline where it's compiled quickly (spec 015 FR11): Cranelift then compiles several times the instructions, which pays there only for
/// small batches, the hot loops and recursions of `#eval` programs among them. What has become hot and is compiled again thoroughly counts inline whatever its size: it runs up to a quarter faster than
/// with calls of the shared helpers, and compiles for half as long again.
const RC_INLINE_MAX: usize = 64;

/// What separates the symbol of an import from its address ([`Jit::declare_import_at`]).
const AT: char = '\0';

fn build_rc_helpers() -> Result<RcHelpers, String> {
    let mut builder = JITBuilder::with_isa(host_isa(false)?, default_libcall_names());
    builder.symbol_lookup_fn(Box::new(|name| {
        let p = abi::of_the_runtime(name);
        (!p.is_null()).then_some(p as *const u8)
    }));
    let mut module = JITModule::new(builder);
    let mut ctx = module.make_context();
    let mut fctx = FunctionBuilderContext::new();
    let mut cold_sig = module.make_signature();
    cold_sig.params.push(AbiParam::new(types::I64));
    let cold = module
        .declare_function(lean_dec_ref_cold.name(), Linkage::Import, &cold_sig)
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
        define_code(&mut module, slow, &mut ctx, "dec_slow")?;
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
        define_code(&mut module, id, &mut ctx, name)?;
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
        Jit::on(jit_isa(quick)?, env, interp_env, quick)
    }

    /// [`Jit::new_tier`], for the processor `isa`.
    fn on(
        isa: cranelift_codegen::isa::OwnedTargetIsa,
        env: Arc<dyn JitEnv>,
        interp_env: Arc<SharedEnv>,
        quick: bool,
    ) -> Result<Jit, String> {
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        for (name, p) in rt::symbols() {
            builder.symbol(name, p);
        }
        let heartbeats = interp::slean_ir_add_heartbeats as *const u8;
        builder.symbol(InC::AddHeartbeats.name(), heartbeats);
        builder.symbol_lookup_fn(Box::new(|name| {
            let p = match name.split_once(AT) {
                Some((_, at)) => {
                    std::ptr::with_exposed_provenance_mut(usize::from_str_radix(at, 16).ok()?)
                }
                None => abi::of_the_runtime(name),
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
        let by_borrow = chooses_by_borrow(module.isa());
        let short_apart = divides_short_apart(module.isa());
        let mut jit = Jit {
            ctx: module.make_context(),
            backend: Backend::Jit {
                module: Box::new(module),
                handle,
                unwind: Vec::new(),
                users: Vec::new(),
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
            by_borrow,
            short_apart,
            counts_runs: quick,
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
            ("slean_ir_rt_own_load", &[I64, I64], &[I64]),
            ("slean_ir_rt_pap", &[I64, I64, I64, I32], &[I64]),
            (
                "slean_ir_rt_pap_at_home",
                &[I64, I64, I64, I32, I32, I64],
                &[I64],
            ),
            ("slean_ir_rt_unreachable", &[], &[]),
            ("slean_ir_rt_incomplete_case", &[], &[]),
            ("slean_ir_rt_throw", &[I64, I64], &[]),
            ("slean_ir_rt_tier_up", &[I64, I32], &[]),
            ("slean_ir_rt_field_read", &[I64, I32], &[]),
            ("slean_ir_rt_place_moves", &[], &[]),
            ("slean_ir_rt_place_made", &[], &[]),
            ("slean_ir_rt_sees", &[I64], &[]),
            ("slean_ir_rt_looks", &[I64], &[]),
            ("slean_ir_rt_looks_opened", &[I64, I32], &[]),
            ("slean_ir_rt_cannot_look", &[], &[]),
            ("slean_ir_rt_asked", &[I64], &[I32]),
            ("slean_ir_rt_made_anew", &[I64], &[]),
            ("slean_ir_rt_set_anew", &[I64], &[]),
            ("slean_ir_rt_made_like_one", &[I64], &[]),
            ("slean_ir_rt_counts_on_otherwise", &[], &[]),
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

    /// spec 010 FR25: by which name code compiled here calls the runtime's function `name`. An object asks for slean's own, since C code that it's linked with can have a function of the other. (Just in time
    /// a function is called by its address.)
    fn asked_for(&self, name: &str) -> Arc<str> {
        let own = self.is_aot().then(|| abi::by_its_own_name(name));
        own.flatten().map_or_else(|| name.into(), |(own, _)| own)
    }

    /// spec 015 FR80: notes that this object calls the C function `sym` as Lean's own code means it, or, if
    /// `users`, that it is the function a declaration of the user's is exported as. One symbol is one
    /// function in a program: an object that means both cannot say so. (Nor for a function of the runtime, which an object asks for by another name ([`Jit::asked_for`]): what the module's C calls by the one is
    /// the user's function in stock Lean's program, or a C compiler refuses the module.)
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

    /// Whether `f` is a function of Lean's library, and runs as slean has it.
    fn is_leans_own(&self, f: &Name) -> bool {
        let code = self.env.given(f).filter(|c| c.is_leans());
        code.is_some_and(|c| !native::of(&*self.env, &c, None, "jit").entry.is_null())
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
        // (in the library's own module, too)
        if let Some(f) = decl.in_lean() {
            return Ok(Callee::Inline { f, decl });
        }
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
                    how: self.convention(&decl, false),
                    decl,
                    slot: Some(slot.key()),
                    direct: Some(*func),
                });
            }
            return Ok(Callee::Direct {
                func: *func,
                how: self.convention(&decl, false),
                decl,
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
        if let Some((sym, at)) = native::c_function(&decl, code.names) {
            let sym = sym.to_string();
            let p = match at {
                native::At::Here(p) => p,
                native::At::Inline(f) => return Ok(Callee::Inline { f, decl }),
            };
            // A C function with the declaration's own symbol takes every parameter, as the declarations Lean compiles
            // do and as the interpreter calls it (spec 015 FR1); any other C function takes Lean's C convention,
            // without the irrelevant parameters.
            let how = self.convention(&decl, sym != self.c_name(&decl));
            let func = self.declare_import_at(&sym, p, how.sig())?;
            return Ok(Callee::Direct { func, decl, how });
        }
        // Its own native code; an extern's is its wrapper.
        let own = native::of(&*self.env, &code, Some(caller), "jit");
        if decl.ext().is_none() && !own.entry.is_null() {
            let how = self.convention(&decl, false);
            let func = self.declare_import_at(&self.c_name(&decl), own.entry, how.sig())?;
            return Ok(Callee::Direct { func, decl, how });
        }
        if !own.boxed.is_null() {
            let bsym = slean_base::symbol::boxed(&self.env.symbol_stem(f));
            return self.boxed_callee(decl, &bsym, own.boxed);
        }
        if let Some(code_now) = code.jit_code()
            && let Some(slot) = self.entry_slot(&code)
        {
            // spec 015 FR12: through its entry slot when its batch may be compiled again, so that
            // callers compiled before call the thorough code too.
            return Ok(Callee::Absolute {
                addr: code_now.unboxed,
                how: self.convention(&decl, false),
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
        let how = self.boxed_convention(decl.params().len());
        let func = self.declare_import_at(bsym, p, how.sig())?;
        Ok(Callee::Boxed { func, decl, how })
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

    /// Declares the function `d` as defined by this compiler, under its C symbol. A function that only this module calls
    /// has a `$` in its symbol, which no name that a declaration is exported as can have: another module may export one
    /// as `d`'s symbol, and the calls of that one would go to `d`.
    fn declare_defined(&mut self, d: &Decl, linkage: Linkage) -> Result<(), String> {
        let mut sym = self.c_name(d);
        self.means_exported(d.name(), &sym);
        if linkage == Linkage::Local {
            sym.push('$');
        }
        let how = self.convention(d, false);
        let id = self
            .m()
            .declare_function(&sym, linkage, how.sig())
            .map_err(|e| format!("{sym}: {e}"))?;
        self.funcs.insert(sym.clone(), id);
        self.defined.insert(intern(d.name()), (id, sym));
        Ok(())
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

    /// spec 002 FR30: compiles the declarations `names` (function declarations; externs and constants are skipped),
    /// registers their symbols for the interpreter, and returns each compiled function's C symbol and address.
    /// Declarations they call that have no native code run in the interpreter.
    pub fn compile_addresses(&mut self, names: &[Name]) -> Result<Vec<(String, usize)>, String> {
        let compiled = self.compile_inner(names, true)?;
        Ok(compiled
            .into_iter()
            .map(|(n, a)| (self.defined[&intern(&n)].1.clone(), a))
            .collect())
    }

    /// Compiles `names` as [`Jit::compile_addresses`] does, without registering symbols (the interpreter
    /// finds the code through [`Code::jit`](crate::code::Code::jit): another declaration may get
    /// the same name later, as `#eval`'s `_eval` does). Returns each compiled function's address.
    pub fn compile_unregistered(&mut self, names: &[Name]) -> Result<Vec<(Name, usize)>, String> {
        self.compile_inner(names, false)
    }

    /// Compiles the one function declaration `n` (an extern's boxed version, which
    /// [`Jit::compile_addresses`] skips: [`compile_extern_boxed`]), local to this module and unregistered:
    /// its address.
    fn compile_one_unregistered(&mut self, n: &Name) -> Result<usize, String> {
        let Some(d) = Judged::given(&*self.env, n) else {
            return Err(format!("(interpreter) unknown declaration '{n}'"));
        };
        d.decl().binds_once()?;
        self.declare_defined(d.decl(), Linkage::Local)?;
        self.define(&d)?;
        let Backend::Jit { module, .. } = &mut self.backend else {
            return Err("compile: not a just-in-time compiler".into());
        };
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let (id, _) = &self.defined[&intern(n)];
        let p = module.get_finalized_function(*id);
        self.register_unwind_info()?;
        Ok(p as usize)
    }

    /// spec 015 FR18: for each of the functions `fs` one that has its C signature and calls it: what others call by
    /// address. Their addresses.
    pub(crate) fn compile_entries(&mut self, fs: &[Name]) -> Result<Vec<usize>, String> {
        let mut entries = Vec::with_capacity(fs.len());
        for f in fs {
            let d = self.env.signature(f);
            let d = d.ok_or_else(|| format!("(interpreter) unknown declaration '{f}'"))?;
            let how = self.convention(&d, false);
            // (a name of its own: a call of itself would be a loop)
            let entry = Decl::calling(f.str("_entry"), &d, f.clone());
            let symbol = self.c_name(&entry);
            let id = self
                .m()
                .declare_function(&symbol, Linkage::Local, how.sig());
            let id = id.map_err(|e| format!("{symbol}: {e}"))?;
            let entry = Judged::made(Arc::new(entry), &|g| self.called(g))?;
            self.define_as(&entry, id, how)?;
            entries.push(id);
        }
        let Backend::Jit { module, .. } = &mut self.backend else {
            return Err("compile: not a just-in-time compiler".into());
        };
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let at = |id: &FuncId| module.get_finalized_function(*id) as usize;
        let at = entries.iter().map(at).collect();
        self.register_unwind_info()?;
        Ok(at)
    }

    /// spec 015 FR23-FR25, FR126: each function of `todo` (a batch compiled together) with slots emptied, inlined, scalar
    /// replaced and planned for stack constructors over the batch, and the placeholders whose
    /// heartbeats are charged.
    fn optimize_batch(&self, todo: &[Judged]) -> Vec<(Judged, crate::code::FxSet<VarId>)> {
        let one = |(d, charges): (Judged, _)| {
            let planned = stack_alloc::plan(d.decl(), &self.promises);
            let new = planned.and_then(|(new, frame)| self.judge(&d, Arc::new(new), frame));
            (new.unwrap_or(d), charges)
        };
        // spec 010 FR70: what's marked linear has to be found shared there, wherever Lean's code has counted it once more.
        let as_counted = slean_base::env::LEAN_ABORT_ON_NONLINEAR.is_set();
        let emptied = |d: &Judged| {
            let new = (!as_counted).then(|| self.taken_out(d, false)).flatten();
            new.unwrap_or_else(|| d.clone())
        };
        let todo: Vec<Judged> = todo.iter().map(emptied).collect();
        self.all_inlined(&todo, todo.len())
            .into_iter()
            .map(one)
            .collect()
    }

    /// spec 015 FR23, spec 048 FR10: each of `funcs`, which are compiled together, with the code of small ones in the place of its calls
    /// of them ([`Jit::inlined`]), and the constructors that it doesn't make any more. A function comes behind those that it calls, so
    /// what's put into it has others' code in it already.
    ///
    /// Each step puts in the code that the functions have by then, as the proof has it (`Own.inlines_ok`). So one that is no longer to be
    /// put in the place of a call with others' code in it (it has grown too large, calls itself by that, or charges heartbeats for objects
    /// that it doesn't make any more, which go by its own variables) stays as it was until all the others are done, and gets that code
    /// in one last step with the others like it.
    ///
    /// The functions behind the first `its_own` are in the unit for these to call: imports', and copies for closures. Of those a function also gets what the code in it still calls, by further steps, [`inline::DEPTH`] in all,
    /// on one budget; but none that calls it in turn. So there's an order for the functions that are changed last, too: those that call others come before these. Those in a ring get the first step at once, when each has the
    /// others as they were; and what comes by further steps isn't in the ring, so its own turn is still to come.
    fn all_inlined(
        &self,
        funcs: &[Judged],
        its_own: usize,
    ) -> Vec<(Judged, crate::code::FxSet<VarId>)> {
        let decls: Vec<&Decl> = funcs.iter().map(|d| &**d.decl()).collect();
        let at: FxMap<&Name, usize> = (decls.iter().enumerate())
            .map(|(i, d)| (d.name(), i))
            .collect();
        let calls = |d: &&Decl| -> Vec<usize> {
            let calls = inline::calls_of(d);
            calls.iter().filter_map(|f| at.get(f).copied()).collect()
        };
        let calls: Vec<Vec<usize>> = decls.iter().map(calls).collect();
        let mut right = FxMap::default();
        let (order, ring) = inline::innermost_first(&calls);
        let mut with_others = |i: usize, code: &dyn Fn(usize) -> Arc<Decl>| {
            let by = decls[i].name();
            let callee = |f: &Name| at.get(f).map(|f| code(*f));
            let further = |f: &Name| {
                let f = at.get(f).filter(|f| **f >= its_own && ring[**f] != ring[i]);
                f.map(|f| code(*f))
            };
            let steps = match its_own < funcs.len() {
                true => inline::DEPTH,
                false => 1,
            };
            let mut with = |most: usize| {
                let mut growth = Default::default();
                let mut now = self.inlined(&funcs[i], &callee, most, &mut growth, &mut right)?;
                for _ in 1..steps {
                    let Ok((d, charges)) = &now else { break };
                    now = match self.inlined(d, &further, most, &mut growth, &mut right) {
                        None => break,
                        Some(Ok((new, more))) => Ok((new, charges.union(&more).copied().collect())),
                        Some(Err(why)) => {
                            slean_base::logln!(
                                "jit",
                                "inline: {by} refused: {why} (it has what the steps before put in)"
                            );
                            break;
                        }
                    };
                }
                Some(now)
            };
            let why = match with(inline::largest(funcs[i].decl()))? {
                Ok(new) => return Some(new),
                Err(why) => why,
            };
            let small = with(inline::SMALL_CALLEE).and_then(Result::ok);
            let but = small
                .as_ref()
                .map_or("", |_| " (it has small callees alone)");
            slean_base::logln!("jit", "inline: {by} refused: {why}{but}");
            small
        };
        let mut code: Vec<Arc<Decl>> = funcs.iter().map(|d| d.decl().clone()).collect();
        let mut all = vec![None; funcs.len()];
        let mut done = vec![false; funcs.len()];
        // Those that got the code of a function which comes behind them, since it's in a ring with them, or is called by one that is.
        let mut early = Vec::new();
        for i in order {
            let is_early = Cell::new(false);
            all[i] = with_others(i, &|f| {
                is_early.set(is_early.get() || f != i && !done[f]);
                code[f].clone()
            });
            done[i] = true;
            if let Some((new, charges)) = &all[i]
                && charges.is_empty()
                && inline::is_put_in_place(new.decl(), inline::MAX_CALLEE)
            {
                code[i] = new.decl().clone();
            } else if is_early.get() {
                early.push(i);
            }
        }
        // (the last step: of these alone what they call has other code by now)
        for i in early {
            all[i] = with_others(i, &|f| code[f].clone());
        }
        let was = |d: &Judged| (d.clone(), Default::default());
        let all = all.into_iter().zip(funcs);
        all.map(|(new, d)| new.unwrap_or_else(|| was(d))).collect()
    }

    /// spec 015 FR23, spec 048 FR10: `was` with the code of functions of up to `most` instructions in the place of calls, if there are any, and what that exposed made
    /// shorter: the constructors that aren't made any more are the second part. An error says why a check refuses it.
    /// `callee`: the code of the functions compiled together, as it is so far; `right`: which of them are known
    /// to be right; `growth`: what steps before this one have added. What is put in the place of a call is what the call would have run: both find a function by its name among
    /// those that this unit defines ([`Jit::callee`]).
    fn inlined(
        &self,
        was: &Judged,
        callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
        most: usize,
        growth: &mut inline::Growth,
        right: &mut FxMap<Name, bool>,
    ) -> Option<Result<(Judged, crate::code::FxSet<VarId>), String>> {
        // (one that asks the runtime does that where it's called; and a lookup in a map is known by its name, in the middle of another function it would
        // show where a key is: spec 043 FR38)
        let by = was.decl().name();
        let is_look = |f: &Name| self.env.is_look(f);
        let shows = |f: &Name| !self.is_aot() && numbers::shows_in(by, f, is_look);
        let callee = &|f: &Name| {
            let here = self.computed(f).is_none();
            let anew = || !self.is_aot() && numbers::makes_anew(self.env.body(f).as_deref());
            (here && !shows(f) && !anew()).then(|| callee(f)).flatten()
        };
        let new = Arc::new(inline::with_callees(was.decl(), callee, most, growth)?);
        let sigs = |f: &Name| self.called(f);
        if let Some(log) = slean_base::log("ir-inline") {
            log.write(&ir_dump::damaged_inline(
                was.decl(),
                &new,
                callee,
                self.path(),
                &*self.env,
                &sigs,
            ));
        }
        Some(was.inlined(new, callee, &sigs, right).and_then(|new| {
            let (new, charges) = inline::shorter(new.decl());
            let new = was.changed(Arc::new(new), Default::default(), &sigs);
            let new = new.map_err(|why| format!("by the first check: {why}"))?;
            Ok((new, charges))
        }))
    }

    /// The path that functions are compiled on, as [`ir_dump`] writes it.
    fn path(&self) -> ir_dump::Path {
        if !self.is_aot() {
            ir_dump::Path::Jit
        } else if self.executable() {
            ir_dump::Path::Executable
        } else {
            ir_dump::Path::Library
        }
    }

    /// `was` holding some of its objects once more than it has to, where `SLEAN_DEBUG=held-more` asks for that ([`crate::opt::held_more`]).
    fn holding_more(&self, was: &Judged) -> Option<Judged> {
        if !slean_base::debug("held-more") {
            return None;
        }
        let new = was.holding_more(&|f| self.called(f))?;
        if let Err(why) = &new {
            let name = was.decl().name();
            slean_base::logln!("jit", "as it was (holding more): {name}: {why}");
        }
        new.ok()
    }

    /// spec 015 FR124, FR126: `was` with the slots of its arrays emptied whose elements it changes and puts back; and, if `fields` says so, with the fields taken out
    /// that it never reads again.
    fn taken_out(&self, was: &Judged, fields: bool) -> Option<Judged> {
        let sigs = |f: &Name| self.called(f);
        let (new, refused) = was.taken_out(&sigs, fields)?;
        let name = was.decl().name();
        for why in refused {
            slean_base::logln!("jit", "take: {name} refused: {why}");
        }
        let (new, places) = new?;
        let fields: usize = places.fields.iter().map(|s| s.takes.len()).sum();
        let (slots, lengths) = (places.slots.len(), places.early.len());
        slean_base::logln!(
            "jit",
            "take: {name}: {fields} fields, {slots} slots, {lengths} lengths"
        );
        if let Some(log) = slean_base::log("ir-take") {
            let (old, new) = (was.decl(), new.decl());
            log.write(&ir_dump::damaged_take(
                old,
                new,
                &places,
                self.path(),
                &*self.env,
                &sigs,
            ));
        }
        Some(new)
    }

    /// spec 048 FR9: `new` in the place of `was`, with the constructors `frame` in its stack frame, unless the
    /// check refuses it: then the function is compiled as it was.
    fn judge(
        &self,
        was: &Judged,
        new: Arc<Decl>,
        frame: crate::opt::own::InFrame,
    ) -> Option<Judged> {
        let framed = if frame.is_empty() { "" } else { " (frame)" };
        let judged = was.changed(new, frame, &|f| self.called(f));
        if let Err(why) = &judged {
            slean_base::logln!("jit", "as it was{framed}: {}: {why}", was.decl().name());
        }
        judged.ok()
    }

    fn compile_inner(
        &mut self,
        names: &[Name],
        register: bool,
    ) -> Result<Vec<(Name, usize)>, String> {
        let mut todo = Vec::new();
        for n in names {
            let Some(given) = Judged::given(&*self.env, n) else {
                return Err(format!("(interpreter) unknown declaration '{n}'"));
            };
            let d = given.decl();
            if !matches!(&**d, Decl::Fdecl { .. }) || d.params().is_empty() {
                continue;
            }
            d.binds_once().map_err(|e| format!("{n}: {e}"))?;
            // The boxed wrapper of an `extern` only calls the extern: its native code is the C
            // wrapper compiled with the extern's implementation, if any. Compiling it here would
            // make it the extern's implementation (and call itself).
            if n.last_str() == Some("_boxed")
                && let Some(d) = self.env.signature(&n.prefix())
                && d.ext().is_some()
            {
                continue;
            }
            self.declare_defined(d, Linkage::Export)?;
            todo.push(given);
        }
        // spec 015 FR23-FR25 for a just-in-time batch: the batch is the unit, as a module is for
        // object code (its functions inlined into each other, their escape summary, the stack
        // constructors and the heartbeats of the allocations removed).
        let decls: Vec<Arc<Decl>> = todo.iter().map(|d| d.decl().clone()).collect();
        self.promises = Arc::new(escape::Promises::of(&decls, &|f| self.called(f)));
        for d in &decls {
            let id = intern(d.name());
            let of_lean = matches!(name_of(id).owner(), Some(Owner::Library | Owner::Build(_)));
            if !of_lean && crate::fixed::tells(&*self.env, d.name()) {
                self.tells.insert(id);
            }
        }
        for (d, charges) in self.optimize_batch(&todo) {
            self.alloc_charges = charges;
            let r = self.define(&d);
            self.alloc_charges.clear();
            r?;
        }
        let Backend::Jit { module, .. } = &mut self.backend else {
            return Err("compile: not a just-in-time compiler".into());
        };
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for d in &decls {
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

    /// spec 015 FR9: where the entry of the function `f`, compiled just in time, is kept for closures over it that go straight there
    /// ([`interp::home`]). (A loaded library's hold that library.)
    fn home_slot(&self, f: &Name) -> Option<usize> {
        let code = self.env.given(f).filter(|_| self.env.library() == 0)?;
        let slot = self.entry_slot(&code)?;
        interp::home::takes(code.params.len()).then(|| slot.key())
    }

    /// spec 015 FR9: whether the function `f`, of the batch or compiled before it, tells evaluations apart.
    fn tells(&self, f: &Name) -> bool {
        let id = intern(f);
        let before = || self.env.given(f).and_then(|code| code.jit_code());
        self.tells.contains(&id) || before().is_some_and(|jit| jit.tells)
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
        let add = self.asked_for(lean_add_heartbeats.name());
        Ok(self.funcs.get(&*add).copied())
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
        Ok(self.funcs.get(interp::THROW).copied())
    }

    /// What a closure over the function `c` refers to in object code: a function that takes objects alone, and how many. Nothing where `c` has
    /// none here: its closure is then made as the code runs, or that says why there's none.
    fn closed_over(&mut self, c: &Name) -> Result<Option<(FuncId, usize)>, String> {
        Ok(match self.callee(c, intern(c))? {
            Callee::Direct { func, decl, how } if how.is_a_closures(&decl) => {
                Some((func, decl.params().len()))
            }
            Callee::Boxed { func, decl, .. } => Some((func, decl.params().len())),
            _ => None,
        })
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
        aot::Words::closure(func, arity, 0).define(self, id, &sym)?;
        self.static_closures.insert(func, id);
        Ok(id)
    }

    /// spec 046 FR3: how `d`'s internal entry is called, which returns a constructor in registers: as its
    /// standard entry, but it returns the tag and `leaves` objects.
    fn mv_convention(&self, d: &impl Callable, leaves: usize) -> Convention {
        self.convention(d, false).returning(leaves)
    }

    /// spec 046 FR3: whether `d` can have an internal entry returning in registers: a function of the `tail` convention.
    pub(super) fn mv_eligible(&self, d: &Decl) -> bool {
        // (one that gives what the runtime's function gave it, gives an object)
        self.convention(d, false).is_tail() && self.computed(d.name()).is_none()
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
            let how = self.mv_convention(&d, layout.leaves);
            let id = self
                .m()
                .declare_function(&sym, Linkage::Local, how.sig())
                .map_err(|e| format!("{sym}: {e}"))?;
            self.mv.insert(intern(&n), (id, Arc::new(layout)));
        }
        Ok(())
    }

    /// Defines `d` ([`Jit::define`]); for a function returning a constructor in registers (spec
    /// 046 FR3), its internal entry with its body, and its standard entry building the object from
    /// the internal entry's registers. For one that has an inner entry (FR10) that one with its body, and its own.
    pub(super) fn define_planned(&mut self, judged: &Judged) -> Result<(), String> {
        let d = judged.decl();
        if let Some((inner, _)) = self.inner.get(&intern(d.name())).copied() {
            let how = self.convention(&**d, false);
            self.define_as(judged, inner, how)?;
            return self.define_outer(d);
        }
        let Some((mvf, layout)) = self.mv.get(&intern(d.name())).cloned() else {
            return self.define(judged);
        };
        let (std_func, _) = self.defined[&intern(d.name())].clone();
        self.mv_returns = Some(layout.clone());
        let how = self.mv_convention(&**d, layout.leaves);
        let r = self.define_as(judged, mvf, how);
        self.mv_returns = None;
        r?;
        let sig = self.convention(&**d, false).sig().clone();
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
    fn define(&mut self, d: &Judged) -> Result<(), String> {
        let (func, _) = self.defined[&intern(d.decl().name())].clone();
        let how = self.convention(&**d.decl(), false);
        self.define_as(d, func, how)
    }

    /// `d`, about to be defined, as `SLEAN_LOG=ir-dump` writes it (spec 048 FR1), and with promises put in on purpose, as
    /// `ir-promises` does (FR4).
    fn log_ir(&self, d: &Decl, mut jumps: Vec<VarId>) {
        let logs = ["ir-dump", "ir-promises"].map(slean_base::log);
        if logs.iter().all(Option::is_none) {
            return;
        }
        let sorted = |xs: &crate::code::FxSet<VarId>| {
            let mut v: Vec<VarId> = xs.iter().copied().collect();
            v.sort_unstable();
            v
        };
        let mut stack: Vec<(VarId, u32)> = self
            .stack_ctors
            .iter()
            .map(|(x, place)| (*x, *place))
            .collect();
        stack.sort_unstable();
        jumps.sort_unstable();
        // (a body that is there in two versions, spec 015 FR46, has each of its calls twice)
        jumps.dedup();
        let notes = ir_dump::Notes {
            jumps,
            stack,
            returned: self.mv_returns.as_ref().map(|l| l.ctors.clone()),
            once: self.once().map_or(Vec::new(), sorted),
        };
        let [dump, promises] = logs;
        let (path, sigs) = (self.path(), |f: &Name| self.called(f));
        if let Some(log) = dump {
            log.write(&ir_dump::lines(d, path, &notes, &*self.env, &sigs));
        }
        if let Some(log) = promises {
            log.write(&ir_dump::promised(d, path, &notes, &*self.env, &sigs));
        }
    }

    /// What the comparison of two codes takes for granted of `f`, a function of C's.
    fn granted(&self, f: &Name) -> Granted {
        let s = self.env.signature(f);
        let c = s.as_ref().and_then(|s| Some((s, s.c_fn()?)));
        c.map_or(Granted::default(), |(s, c)| Granted::of(c, s))
    }

    /// What the ownership checker knows of `f`: its signature, and what it promises.
    fn called(&self, f: &Name) -> Option<Rc<crate::opt::own::Sig>> {
        let mut s = crate::opt::own::sig(&self.env.signature(f)?);
        s.untouched = self.promises.of_function(f);
        // ([`rt::load`], [`interp::session_constant`]: held, and not made persistent)
        s.counted = !self.is_aot();
        Some(Rc::new(s))
    }

    /// `d` with fewer counts ([`crate::opt::rc_opt`]), in an executable: none of the constants `persistent`, which are the unit's
    /// own (spec 046 FR13). `d` as it is where the comparison of the two refuses it (spec 048 FR9).
    fn fewer_counts(&self, d: &Judged, persistent: &dyn Fn(&Name) -> bool) -> Option<Judged> {
        let new = crate::opt::rc_opt::optimize_rc(d.decl(), &|f| c_fn(&*self.env, f));
        let new = crate::conv::persistent::drop_rc(&new, persistent).unwrap_or(new);
        // spec 046 FR16: what a `case` has found out isn't made as a number (frontend's pass, which the comparison judges with the counts)
        let gives_a_bit = |f: &Name| c_fn(&*self.env, f).is_some_and(ops::gives_a_bit);
        let new = Arc::new(crate::opt::known::known(&new, &gives_a_bit).unwrap_or(new));
        if new == *d.decl() {
            return None;
        }
        self.same("counts", d, new)
    }

    /// spec 046 FR15: `d`, which has another function's loop in it now, going on straight from where the loop gives `true` or `false`
    /// ([`crate::opt::rc_opt::thread_answers`]). `d` as it is where the comparison of the two refuses it.
    fn answers_threaded(&self, d: &Judged) -> Option<Judged> {
        let new = (d.frame().is_empty()).then(|| crate::opt::rc_opt::thread_answers(d.decl()))?;
        self.same("answers", d, Arc::new(new?))
    }

    /// `new`, which the pass `pass` made of `d`, if the comparison of the two codes says that it does what `d` does (spec 048 FR8).
    fn same(&self, pass: &str, d: &Judged, new: Arc<Decl>) -> Option<Judged> {
        let (sigs, granted) = (|f: &Name| self.called(f), |f: &Name| self.granted(f));
        if let Some(log) = slean_base::log("ir-damage") {
            let (old, env) = (d.decl(), &*self.env);
            log.write(&ir_dump::damaged_change(
                old, &new, None, env, &sigs, &granted,
            ));
        }
        let judged = d.same(new, &sigs, &granted);
        if let Err(why) = &judged {
            slean_base::logln!("jit", "{pass}: {} refused: {why}", d.decl().name());
        }
        judged.ok()
    }

    /// `d` with its loop's state in variables, in an executable, unless it has objects in its frame (the check
    /// of the two codes doesn't know them) or returns one in registers.
    fn unpack_loop(&self, d: &Judged) -> Option<Judged> {
        if !self.executable()
            || !d.frame().is_empty()
            || !self.alloc_charges.is_empty()
            || self.mv_returns.is_some()
        {
            return None;
        }
        let new = loops::propose(d.decl())?;
        let (sigs, granted) = (|f: &Name| self.called(f), |f: &Name| self.granted(f));
        let name = d.decl().name();
        let judged = d.unpacked(&new, &sigs, &granted);
        match &judged {
            Ok(_) => slean_base::logln!("jit", "loop: {name}: {}", new.state().text()),
            Err(why) => slean_base::logln!("jit", "loop: {name} refused: {why}"),
        }
        if let Some(log) = slean_base::log("ir-damage") {
            log.write(&ir_dump::damaged_change(
                d.decl(),
                new.decl(),
                Some(&new),
                &*self.env,
                &sigs,
                &granted,
            ));
        }
        judged.ok()
    }

    /// `d` with new objects written into the cells it frees, in an executable, unless it has objects
    /// in its frame or returns one in registers.
    fn reuse_cells(&mut self, d: &Judged) -> Option<Judged> {
        if !self.executable() || !d.frame().is_empty() || self.mv_returns.is_some() {
            return None;
        }
        let new = reuse::propose(d.decl())?;
        let sigs = |f: &Name| self.called(f);
        let name = d.decl().name();
        match d.reused(&new, &sigs) {
            Ok(judged) => {
                slean_base::logln!("jit", "reuse: {name}: {} cells", new.cells().len());
                if let Some(log) = slean_base::log("ir-damage") {
                    let (old, waiting) = (d.decl(), new.waiting());
                    let damaged = ir_dump::damaged(old, judged.decl(), waiting, &*self.env, &sigs);
                    log.write(&damaged);
                }
                Some(judged)
            }
            Err(why) => {
                slean_base::logln!("jit", "reuse: {name} refused: {why}");
                None
            }
        }
    }

    /// Defines `func`, which is called as `how`, with the body of `d`.
    fn define_as(&mut self, d: &Judged, func: FuncId, how: Convention) -> Result<(), String> {
        // spec 048 FR5, FR7: the last changes to a function's code: what the checks saw is what is lowered.
        let unpacked = self.unpack_loop(d);
        let d = unpacked.as_ref().unwrap_or(d);
        let reused = self.reuse_cells(d);
        let d = reused.as_ref().unwrap_or(d);
        self.stack_ctors.clone_from(d.frame());
        self.now = Some(Defined {
            judged: d.clone(),
            once: Default::default(),
            right: Default::default(),
        });
        let r = self.define_judged(d.decl(), func, how);
        self.stack_ctors.clear();
        self.now = None;
        r
    }

    /// spec 048 FR18: the calls of the function being defined that change an array which nothing else holds ([`Judged::once`]), so that
    /// what is lowered in their place needs not ask. Few functions have a call that could be one: where the first is lowered, all are
    /// worked out.
    fn once(&self) -> Option<&crate::code::FxSet<VarId>> {
        let d = self.now.as_ref()?;
        let once = || d.judged.once(&|f: &Name| self.called(f));
        Some(d.once.get_or_init(once))
    }

    /// Whether `a` and `b`, the same code up to the names that they bind, ask in the same places whether something else holds an array
    /// ([`Jit::once`]). One alternative of a `case` may know that nothing does where the other one doesn't.
    fn asks_alike(&self, a: &FnBody, b: &FnBody) -> bool {
        fn of(b: &FnBody, once: &crate::code::FxSet<VarId>, out: &mut Vec<bool>) {
            for i in &b.instrs {
                match i {
                    Instr::Vdecl(x, _, Expr::Fap(..)) => out.push(once.contains(x)),
                    Instr::Jdecl(_, _, b) => of(b, once, out),
                    _ => {}
                }
            }
            if let Terminal::Case { alts, .. } = &b.term {
                alts.iter().for_each(|a| of(a.body(), once, out));
            }
        }
        self.once().is_none_or(|once| {
            let [a, b] = [a, b].map(|b| {
                let mut out = Vec::new();
                of(b, once, &mut out);
                out
            });
            a == b
        })
    }

    /// spec 043 FR20: whether the check of ownership says that each object which somebody may look into by `reads` has all its parts there. Asked where the
    /// first such look is lowered, of the whole function.
    fn right_to_look(&self, reads: &Reads) -> bool {
        let Some(Defined { judged: d, .. }) = &self.now else {
            return false;
        };
        let sigs = |f: &Name| self.called(f);
        let said = crate::opt::own::whole(d.decl(), d.frame(), reads, &sigs);
        if let Err(why) = &said {
            slean_base::logln!("jit", "reads: {} refused: {why}", d.decl().name());
        }
        said.is_ok()
    }

    /// spec 015 FR130: whether the check of ownership says yes to the function being defined, as it is.
    fn right_to_hand_over(&self) -> bool {
        let Some(Defined { judged, right, .. }) = &self.now else {
            return false;
        };
        *right.get_or_init(|| {
            let said = judged.right(&|f: &Name| self.called(f));
            if let Err(why) = &said {
                let name = judged.decl().name();
                slean_base::logln!("jit", "hands: {name} refused: {why}");
            }
            said.is_ok()
        })
    }

    /// The code of `d`, which a [`Judged`] has, for `func`, which is called as `how`.
    fn define_judged(&mut self, d: &Decl, func: FuncId, how: Convention) -> Result<(), String> {
        // spec 015 FR97: what is lowered binds each number once, as what came in did ([`Jit::compile_inner`]):
        // a pass that copies a body gives what it binds new numbers.
        d.binds_once().map_err(|e| format!("{}: {e}", d.name()))?;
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
        ctx.func.signature = how.sig().clone();
        ctx.func.name = UserFuncName::user(0, func.as_u32());
        self.counter = self
            .counts_runs
            .then(|| &*Box::leak(Box::new(std::sync::atomic::AtomicU32::new(0))));
        {
            let virt = if self.mv_returns.is_some() {
                crate::conv::mv::returned_ctors(body)
            } else {
                Default::default()
            };
            // (nobody is told of what an object file's code reads)
            let reads = match self.is_aot() {
                true => Reads::default(),
                false => Reads::of(body),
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
                asks: Default::default(),
                reads,
                right_to_look: Default::default(),
                its_own: numbers::its_own(name, params, d.result_type(), body),
                tells_numbers: Default::default(),
                anew: Default::default(),
                asked: None,
                facts: Facts::default(),
                hb: 0,
                versioned: 0,
                slow_counts: Vec::new(),
                virt,
                multi: FxMap::default(),
                jumps: Vec::new(),
                given: None,
                incomplete: None,
                places: FxMap::default(),
                gvs: FxMap::default(),
                frefs: FxMap::default(),
            };
            t.function(body, &how)?;
            t.define_incomplete_case()?;
            let Translator { mut b, jumps, .. } = t;
            self.log_ir(d, jumps);
            b.seal_all_blocks();
            b.finalize(target);
        }
        if !self.is_aot() {
            far_references(&mut ctx.func);
        }
        if let Some(log) = slean_base::log("code") {
            log.write(&ir_dump::code(&name.to_string(), &ctx.func));
        }
        self.define_code(func, &mut ctx, name)?;
        let size = ctx.compiled_code().map_or(0, |c| c.code_buffer().len());
        // (Lean runs the others as machine code, its own library's and a precompiled one's)
        let owner = name_of(self.env.id(name)).owner();
        if let Backend::Jit { users, .. } = &mut self.backend
            && !matches!(owner, Some(Owner::Library | Owner::Build(_)))
        {
            users.push((func, size));
        }
        if perf_map::enabled() {
            let tier = if self.counts_runs { 1 } else { 2 };
            if let Backend::Jit { perf, .. } = &mut self.backend {
                perf.push((func, size, format!("[jit{tier}] {name}")));
            }
        }
        self.m().clear_context(&mut ctx);
        self.ctx = ctx;
        self.fctx = fctx;
        Ok(())
    }

    /// Compiles `ctx`'s function, `what`, as `func`, and keeps what belongs to it ([`Jit::record_unwind`]).
    fn define_code(
        &mut self,
        func: FuncId,
        ctx: &mut Context,
        what: impl std::fmt::Display,
    ) -> Result<(), String> {
        let begins = define_code(self.m(), func, ctx, &what)?;
        if let Backend::Aot(u) = &mut self.backend {
            u.begins.push((func, begins));
        }
        self.record_unwind(func, ctx)
            .map_err(|e| format!("{what}: {e}"))
    }

    /// Keeps the unwind information of `func`, just defined from `ctx`, so that interpreter
    /// errors (Rust panics) and C++ exceptions unwind through compiled frames: just in time it is
    /// registered once the code has its address; object files carry it in `.eh_frame` (Unix) or
    /// `.pdata`/`.xdata` (Windows x64 SEH, spec 035 FR11).
    fn record_unwind(&mut self, func: FuncId, ctx: &Context) -> Result<(), String> {
        let code_len = ctx.compiled_code().map_or(0, |c| c.code_buffer().len());
        if let Backend::Aot(u) = &mut self.backend {
            u.by_address.extend(aot::by_address(ctx));
        }
        let info = ctx
            .compiled_code()
            .map(|c| c.create_unwind_info(self.m_ref().isa()))
            .transpose()
            .map_err(|e| format!("{e:?}"))?
            .flatten();
        #[cfg(not(windows))]
        {
            use cranelift_codegen::isa::unwind::UnwindInfo;
            match (&mut self.backend, info) {
                (Backend::Jit { unwind, .. }, Some(UnwindInfo::SystemV(i))) => {
                    unwind.push((func, i))
                }
                (Backend::Aot(u), Some(UnwindInfo::SystemV(i))) => u.unwind.push((func, i)),
                (Backend::Aot(u), Some(UnwindInfo::WindowsX64(i))) => {
                    u.win_unwind.push((func, code_len, aot::frame_of(&i)));
                }
                _ => {}
            }
        }
        #[cfg(windows)]
        {
            let Some(cranelift_codegen::isa::unwind::UnwindInfo::WindowsX64(info)) = info else {
                return Ok(());
            };
            match &mut self.backend {
                Backend::Jit { unwind, .. } => unwind.push((func, frames::behind(code_len))),
                Backend::Aot(u) => u.win_unwind.push((func, code_len, aot::frame_of(&info))),
            }
        }
        Ok(())
    }

    /// A function of the signature `sig` whose `code` was written by hand, and has nothing on the stack. The linker writes there what `at` says.
    fn define_by_hand(
        &mut self,
        sig: &ir::Signature,
        code: &[u8],
        at: ModuleReloc,
    ) -> Result<FuncId, ModuleError> {
        let place = Place {
            align: 16,
            behind: 0,
        };
        let func = self.m().declare_anonymous_function(sig)?;
        match &mut self.backend {
            // (Windows takes a function that it's told nothing of for one that has nothing on the stack)
            Backend::Jit { .. } => {
                self.m()
                    .define_function_bytes(func, place.align.into(), code, &[at])?;
            }
            Backend::Aot(u) => {
                let begins = put_in_place(&mut u.module, func, place, code, vec![at])?;
                u.begins.push((func, begins));
                u.win_unwind.push((func, code.len(), aot::NO_FRAME.into()));
            }
        }
        Ok(func)
    }

    /// Registers the unwind information of the functions finalized since the last call with the
    /// system unwinder (`__register_frame` on Unix; `RtlAddFunctionTable` on Windows x64), notes where the users' are
    /// ([`users`]), and lists them in perf's map under `SLEAN_DEBUG=perf-map` (spec 015 FR35).
    fn register_unwind_info(&mut self) -> Result<(), String> {
        let Backend::Jit {
            module,
            unwind,
            users,
            perf,
            ..
        } = &mut self.backend
        else {
            return Ok(());
        };
        for (func, size) in users.drain(..) {
            users::note(module.get_finalized_function(func) as usize, size);
        }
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
            let mut all = unwind.drain(..);
            all.try_for_each(|(func, at)| frames::tell(module.get_finalized_function(func), at))
        }
    }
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
    /// The definitions of the function's variables that say something of small numbers (spec 015 FR46, spec 047 FR3).
    defs: FxMap<VarId, NatDef>,
    asks: leaves::Asks,
    /// What each read of an object's field is, and what the check says of the looks into objects ([`Jit::right_to_look`]).
    reads: Reads,
    right_to_look: std::cell::OnceCell<bool>,
    /// What [`numbers::its_own`] says of the function, and of what it sees it tells ([`Translator::how_it_tells`]).
    its_own: Option<crate::code::FxSet<VarId>>,
    tells_numbers: std::cell::OnceCell<numbers::How>,
    /// [`Translator::makes_anew`]
    anew: std::cell::OnceCell<bool>,
    /// Whether its caller asks about them by himself, where it's the form that a closure has of a function: worked out as it begins
    /// ([`Translator::ask_who_calls`]).
    asked: Option<ir::Value>,
    /// What the code being emitted knows of its variables (the block's [`Facts`]).
    facts: Facts,
    /// spec 015 FR2: the heartbeats counted in the current straight-line run and not charged yet, or taken back
    /// ([`Translator::flush_heartbeats`]).
    hb: i64,
    /// spec 047 FR17: the counts behind the operation on numbers that is emitted next, of its operands, for its slow path
    /// to take: in its fast path they are small.
    slow_counts: Vec<Instr>,
    /// The instructions that versions have duplicated in the function so far (spec 015 FR46).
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
    /// The registers and the bytes of the stack that this function is compiled with, where these aren't its own parameters'
    /// ([`Translator::makes_room_for_jumps`]).
    given: Option<given::Given>,
    /// The block of a case's value that no alternative names, once there is a case without a default.
    incomplete: Option<ir::Block>,
    /// The slot of each place in the frame that an object is made at (spec 015 FR25).
    places: FxMap<u32, ir::StackSlot>,
    gvs: FxMap<cranelift_module::DataId, ir::GlobalValue>,
    frefs: FxMap<FuncId, ir::FuncRef>,
}

/// Join points in scope: their block and parameters.
type JpScope = FxMap<JoinPointId, (ir::Block, Vec<VarId>)>;

/// What the code knows of its variables where it runs: a block's, inherited by the blocks it
/// queues.
#[derive(Clone, Default)]
struct Facts {
    /// spec 015 FR42: the variables whose constructor is known (Lean's RC pass's `ctorInfo`,
    /// `ExplicitRC.addDec`), with that constructor's number of object fields, the second half of its
    /// objects' header and whether they say where a map has its keys ([`numbers::is_of_a_map`]): one a heap constructor made (`ctor`, `reuse`), and a `case`'s discriminant in
    /// its constructor's alternative. A `setTag` takes its variable out: the object is another
    /// constructor's then, with another header even where the number of fields is the same. No header in
    /// a block that the alternatives of several constructors share (spec 046 FR12).
    ctors: FxMap<VarId, (u32, Option<(u32, bool)>)>,
    /// spec 015 FR46: the variables known to be small natural numbers, by the test of each one's tag on the way here, with
    /// their room `h`: the number plus `h` is still small (at most `LEAN_MAX_SMALL_NAT`).
    small: FxMap<VarId, u64>,
    /// spec 015 FR46: here runs a version for numbers that aren't all small, as they hardly ever are.
    general: bool,
    /// spec 015 FR49: the small numbers this code boxed, each with the value it boxed, which their
    /// unboxing ([`Translator::unbox_small`]) gives back rather than shifting the box.
    unboxed: FxMap<ir::Value, ir::Value>,
    /// The results of this code's comparisons that come from one of two paths, the instruction's or that of the
    /// runtime's function for big numbers or long strings: 0 or 1 by either.
    bools: crate::code::FxSet<ir::Value>,
    /// spec 015 FR49: the declared variables whose value is such a box, with the value it boxed:
    /// read in another block, a variable comes back as a new value (the block's parameter until
    /// the block is sealed), which [`Translator::get`] makes known as the same box.
    boxed_vars: FxMap<VarId, ir::Value>,
}

/// The bodies left to translate: each with its block, the join points in its scope and what is known there.
type Work<'f> = Vec<(ir::Block, &'f FnBody, JpScope, Facts)>;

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
                    if let Some(d) = NatDef::of(self.jit, e) {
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
        self.asks.is_read(x);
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
                self.c_call(lean_inc_heartbeat, &[], types::INVALID, &[]);
            }
            // An object's (a library's, a shim's): through its helper, which needs no slean-ir
            // entry ([`Jit::heartbeats_helper`]).
            n if self.jit.is_aot() => {
                let v = self.b.ins().iconst(types::I64, n);
                match self.jit.heartbeats_helper() {
                    Ok(id) => {
                        let f = self.func_ref(id);
                        self.b.ins().call(f, &[v]);
                    }
                    Err(e) => interp::throw(e),
                }
            }
            n => {
                let v = self.b.ins().iconst(types::I64, n);
                self.c_call(InC::AddHeartbeats, &[types::I64], types::INVALID, &[v]);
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
        let name = self.jit.asked_for(lean_add_heartbeats.name());
        let add = match self.jit.funcs.get(&*name) {
            Some(&id) => id,
            None => {
                let id = self
                    .jit
                    .m()
                    .declare_function(&name, Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("{name}: {e}")));
                self.jit.funcs.insert(name.to_string(), id);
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
        // (fewer than none, a box taken back: Lean's runtime can't)
        let more = self.b.ins().icmp(IntCC::SignedLessThan, i, n);
        let body = self.b.create_block();
        self.b.ins().brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        self.c_call(lean_inc_heartbeat, &[], types::INVALID, &[]);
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
        let throw = match self.jit.funcs.get(interp::THROW) {
            Some(&id) => id,
            None => {
                let id = self
                    .jit
                    .m()
                    .declare_function(interp::THROW, Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("slean_ir_throw: {e}")));
                self.jit.funcs.insert(interp::THROW.to_string(), id);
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
        self.c_call(lean_internal_panic, &[types::I64], types::INVALID, &[msg]);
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

    /// The C function `f`, with parameters `params` and result `ret` (`types::INVALID` for none).
    fn c_func(&mut self, f: impl Into<InC>, params: &[ir::Type], ret: ir::Type) -> ir::FuncRef {
        self.by_name(f.into().name(), params, ret)
    }

    /// The function that has the name `name` in C where this object is linked: no code that's compiled just in time has one.
    fn linked_func(&mut self, name: &str, params: &[ir::Type], ret: ir::Type) -> ir::FuncRef {
        assert!(self.jit.is_aot(), "{name}: only a link finds it");
        self.by_name(name, params, ret)
    }

    fn by_name(&mut self, name: &str, params: &[ir::Type], ret: ir::Type) -> ir::FuncRef {
        self.jit.means(name, false);
        let name = &*self.jit.asked_for(name);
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

    /// Ends a path that the program should never take: with the interpreter's error `msg`, raised by
    /// the helper `rt` just in time and by `slean_ir_throw` in a shim's object (its code stands in for
    /// the interpreter). In a program's or a library's object it's a panic, `unreachable`'s the
    /// runtime's, as Lean's C backend has it (spec 017 DEC-10); an incomplete case's says so, and is
    /// the interpreter's error where `lean` runs the library (`interp::raise_incomplete_case`).
    fn fail(&mut self, rt: &str, msg: &str) -> Result<(), String> {
        if !self.jit.executable() {
            match self.jit.is_aot() {
                true => self.throw_in_object(msg)?,
                false => drop(self.call_rt(rt, &[])),
            }
        } else if msg == crate::code::UNREACHABLE {
            self.linked_call("lean_internal_panic_unreachable", &[], types::INVALID, &[]);
        } else {
            let said = self.jit.cstring(msg)?;
            let said = self.data_addr(said);
            self.c_call(lean_internal_panic, &[types::I64], types::INVALID, &[said]);
        }
        self.b.ins().trap(ir::TrapCode::unwrap_user(1));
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

    /// Calls the C function `f` (parameters `params`, result `ret`, `types::INVALID` for none).
    fn c_call(
        &mut self,
        f: impl Into<InC>,
        params: &[ir::Type],
        ret: ir::Type,
        args: &[ir::Value],
    ) -> Option<ir::Value> {
        let f = self.c_func(f, params, ret);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c).first().copied()
    }

    /// The same of a function that a link finds ([`Translator::linked_func`]).
    fn linked_call(
        &mut self,
        name: &str,
        params: &[ir::Type],
        ret: ir::Type,
        args: &[ir::Value],
    ) -> Option<ir::Value> {
        let f = self.linked_func(name, params, ret);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c).first().copied()
    }

    fn function(&mut self, body: &FnBody, how: &Convention) -> Result<(), String> {
        self.makes_room_for_jumps(body, how)?;
        let entry = self.b.create_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        let params = self.params.clone();
        for p in &params {
            self.var(p.x, &p.ty);
        }
        self.declare_vars(body);
        self.ask_what_is_left(body);
        let cps: Vec<VarId> = params.iter().filter(|p| how.has(p)).map(|p| p.x).collect();
        let given = self.b.block_params(entry).to_vec();
        let given = self.its_own(how, given);
        let args = self.args_given(how, given, cps.len());
        for (x, v) in cps.iter().zip(args) {
            self.set(*x, v);
        }
        for p in &params {
            if matches!(p.ty, IrType::Void) {
                let v = self.b.ins().iconst(types::I64, 1);
                self.set(p.x, v);
            }
        }
        self.ask_the_runtime()?;
        self.ask_who_calls();
        let header = self.b.create_block();
        self.b.ins().jump(header, &[]);
        self.b.switch_to_block(header);
        self.header = Some(header);
        // spec 015 FR12: a run of the function, or a turn of its loop, counted
        if let Some(counter) = self.jit.counter {
            self.count_run(counter);
        }
        let mut work = Work::new();
        self.body(body, JpScope::default(), Facts::default(), &mut work)?;
        while let Some((blk, b, scope, facts)) = work.pop() {
            self.b.switch_to_block(blk);
            match facts.general {
                true => self.cold_code(|t| t.body(b, scope, facts, &mut work))?,
                false => self.body(b, scope, facts, &mut work)?,
            }
        }
        self.asks.none_missed()
    }

    /// spec 043 FR20, spec 017 FR72: the function reads these fields of `y`, one right behind the other, each into its variable
    /// ([`crate::field_reads::of_one`]). Tells whoever watches one, where `y` has a shape that's watched, in this order and before the
    /// first is read. No test where the code knows the second half of `y`'s header, another's: under a `case` on it, as every loop over
    /// a tree or a list is (binarytrees was 14% slower with one). Ahead-of-time code has none.
    ///
    /// For nearly every other object that's one comparison and a jump that isn't taken ([`crate::field_reads::apart`]), and all else is
    /// out of the way. (With one comparison for each header, at each read, loops under `lean --run` took up to 1.4 times as long as before
    /// when five more fields were watched, Dec 29, 2026: in a short loop a jump more, or three instructions, is a tenth of it.)
    fn tell_reads(&mut self, y: VarId, reads: &[(u32, VarId)]) {
        if self.jit.is_aot() || self.multi.contains_key(&y) {
            return;
        }
        let known = self.facts.ctors.get(&y).and_then(|known| known.1);
        let known = known.map(|(header, _)| header);
        let mut asked: Vec<(Vec<&Watched>, Read)> = Vec::new();
        for &(i, x) in reads {
            if self.reads.how(x) == Read::LetGo {
                continue;
            }
            let moved = self.reads.moved(x);
            let watched = crate::field_reads::to_test(i);
            let watched =
                watched.filter(|w| known.is_none_or(|k| k == w.header) && w.is_told(moved));
            let watched: Vec<&Watched> = watched.collect();
            if !watched.is_empty() {
                asked.push((watched, self.looks(x)));
            }
        }
        // (an object has all the fields that are read of it)
        let fields = reads.iter().map(|(i, _)| i + 1).max().unwrap_or(0);
        let headers = asked.iter().flat_map(|(watched, _)| watched);
        let headers = headers.map(|w| w.header);
        let mut headers: Vec<u32> = headers
            .filter(|h| crate::field_reads::fields_of(*h) >= fields)
            .collect();
        headers.sort_unstable();
        headers.dedup();
        if headers.is_empty() {
            return;
        }
        let o = self.get(y);
        // The header's second half.
        let head = self.b.ins().load(types::I32, NOTRAP, o, 4);
        let may_be_one = match headers[..] {
            [one] => (self.b.ins()).icmp_imm_u(IntCC::Equal, head, i64::from(one)),
            _ => {
                let (by, least) = crate::field_reads::apart(&headers, fields);
                let product = self.b.ins().imul_imm_u(head, i64::from(by));
                let at_least = IntCC::UnsignedGreaterThanOrEqual;
                (self.b.ins()).icmp_imm_u(at_least, product, i64::from(least))
            }
        };
        let [ask, read] = [(); 2].map(|()| self.b.create_block());
        self.b.set_cold_block(ask);
        self.b.ins().brif(may_be_one, ask, &[], read, &[]);
        self.b.switch_to_block(ask);
        self.cold_code(|t| {
            for (watched, how) in &asked {
                t.tell_read(o, head, watched, *how);
            }
            t.b.ins().jump(read, &[]);
        });
        self.b.switch_to_block(read);
    }

    /// The same, of the read of one field, which these watch: goes on once those of them are told whose object `o` is; `head` is the second half of its header.
    ///
    /// The state of a loop has the shape of a structure that's watched wherever it's a pair, or three or four values: what tells
    /// that structure from it is asked here ([`Jit::inline_rc`]), and else by who is called.
    fn tell_read(&mut self, o: ir::Value, head: ir::Value, watched: &[&Watched], how: Read) {
        let Some(i) = watched.first().map(|w| w.field) else {
            return;
        };
        let mut headers: Vec<u32> = watched.iter().map(|w| w.header).collect();
        headers.sort_unstable();
        headers.dedup();
        let here = self.jit.inline_rc;
        let like_a_state = |header: &u32| {
            let fields = crate::field_reads::fields_of(*header);
            here && (2..=4).contains(&fields) && header >> 24 == 0
        };
        let (small, others): (Vec<u32>, Vec<u32>) = headers.into_iter().partition(like_a_state);
        let [told, read] = [(); 2].map(|()| self.b.create_block());
        let is = |t: &mut Self, header: u32| {
            (t.b.ins()).icmp_imm_u(IntCC::Equal, head, i64::from(header))
        };
        for header in small {
            let [has, next] = [(); 2].map(|()| self.b.create_block());
            let is = is(self, header);
            self.b.ins().brif(is, has, &[], next, &[]);
            self.b.switch_to_block(has);
            for w in watched.iter().filter(|w| w.header == header) {
                let not = self.b.create_block();
                w.asked(how).for_each(|h| self.go_on_if_held(o, h, not));
                self.b.ins().jump(told, &[]);
                self.b.switch_to_block(not);
            }
            self.b.ins().jump(read, &[]);
            self.b.switch_to_block(next);
        }
        let any = others.into_iter().fold(None, |any, header| {
            let is = is(self, header);
            Some(any.map_or(is, |any| self.b.ins().bor(any, is)))
        });
        match any {
            Some(any) => _ = self.b.ins().brif(any, told, &[], read, &[]),
            None => _ = self.b.ins().jump(read, &[]),
        }
        self.b.switch_to_block(told);
        let opened = match how {
            Read::Opened => crate::field_reads::OPENED,
            _ => 0,
        };
        let field = self.b.ins().iconst(types::I32, i64::from(i | opened));
        self.call_rt("slean_ir_rt_field_read", &[o, field]);
        self.b.ins().jump(read, &[]);
        self.b.switch_to_block(read);
    }

    /// spec 043 FR38: of which numbers of fresh names that it sees the function tells ([`crate::numbers`]). Asked first where the first is lowered that it may see.
    /// (Nobody is told of what an object file's code sees.)
    fn how_it_tells(&self) -> &numbers::How {
        self.tells_numbers.get_or_init(|| {
            let f = name_of(self.self_id);
            match !self.jit.is_aot() && numbers::is_to_tell() {
                true => numbers::How::of(f, self.its_own.as_ref(), || self.jit.env.is_look(f)),
                false => numbers::How::Nothing,
            }
        })
    }

    /// The same, of what `x` holds.
    fn tells_of(&self, x: VarId) -> bool {
        self.how_it_tells().tells_of(x) != numbers::Tells::No
    }

    /// The same: tells of what `e`, of type `t`, sees, which `x` gets, if it's something of the kind: a load of a word, a call whose answer is for this function to ask
    /// about, or a read of a field of a map's object.
    fn tell_what_it_sees(&mut self, x: VarId, e: &Expr, t: &IrType) {
        let seen: Vec<Arg> = match e {
            Expr::Proj(i, y) if !self.multi.contains_key(y) => return self.tell_look(x, *i, *y),
            Expr::SProj(n, 0, y) if *t == IrType::UInt8 => return self.tell_look(x, *n, *y),
            Expr::SProj(_, _, y) if *t == IrType::UInt64 && self.looks(x) == Read::Opened => {
                if self.tells_of(*y) {
                    self.tell_number(*y, "slean_ir_rt_cannot_look", &[]);
                }
                return;
            }
            Expr::SProj(_, _, y) if *t == IrType::UInt64 => vec![Arg::Var(*y)],
            Expr::Fap(f, ys)
                if !ys.is_empty() && numbers::is_for_its_caller(f, *t == IrType::UInt64) =>
            {
                let Some(called) = self.jit.env.signature(f) else {
                    return;
                };
                let is_object = |p: &Param| cl_ty(&p.ty) == types::I64 && !p.ty.is_scalar();
                let of = called.params().iter().zip(ys);
                of.filter(|(p, _)| is_object(p)).map(|(_, y)| *y).collect()
            }
            _ => return,
        };
        for y in seen {
            if let Arg::Var(x) = y
                && !self.multi.contains_key(&x)
                && self.tells_of(x)
            {
                let o = self.get(x);
                self.tell_number(x, "slean_ir_rt_sees", &[o]);
            }
        }
    }

    /// The same, where `prefix` is put into the first field of an object that may be taken for a generator, ([`numbers::made_like_one`]): nobody has to be asked where that's no name.
    fn tell_of_one_like_it(&mut self, prefix: ir::Value) {
        let [object, other, ask, on] = [(); 4].map(|()| self.b.create_block());
        self.b.set_cold_block(ask);
        let is_scalar = self.b.ins().band_imm_u(prefix, 1);
        self.b.ins().brif(is_scalar, on, &[], object, &[]);
        self.b.switch_to_block(object);
        // (the header's second half)
        let head = self.b.ins().load(types::I32, NOTRAP, prefix, 4);
        let is = numbers::NAMES.map(i64::from);
        let first = (self.b.ins()).icmp_imm_u(IntCC::Equal, head, is[0]);
        self.b.ins().brif(first, ask, &[], other, &[]);
        self.b.switch_to_block(other);
        let second = (self.b.ins()).icmp_imm_u(IntCC::Equal, head, is[1]);
        self.b.ins().brif(second, ask, &[], on, &[]);
        self.b.switch_to_block(ask);
        self.call_rt("slean_ir_rt_made_like_one", &[prefix]);
        self.b.ins().jump(on, &[]);
        self.b.switch_to_block(on);
    }

    /// The same, of a number that's read of `y` and only counted on from, if `y` is a generator of one of these `kinds` ([`numbers::counts_on`]).
    fn tell_on(&mut self, y: VarId, kinds: u8) {
        if kinds == 0 || self.jit.is_aot() || !numbers::is_to_tell() {
            return;
        }
        let o = self.get(y);
        // (the header's second half)
        let head = self.b.ins().load(types::I32, NOTRAP, o, 4);
        let on = self.b.create_block();
        for header in numbers::headers_of(kinds) {
            let next = self.b.create_block();
            let is = (self.b.ins()).icmp_imm_u(IntCC::Equal, head, i64::from(header));
            self.b.ins().brif(is, on, &[], next, &[]);
            self.b.switch_to_block(next);
        }
        self.call_rt("slean_ir_rt_counts_on_otherwise", &[]);
        self.b.ins().jump(on, &[]);
        self.b.switch_to_block(on);
    }

    /// The same, of a read of field `i` of `y`, which gives `x`; the one behind the last is for what it has beside objects.
    fn tell_look(&mut self, x: VarId, i: u32, y: VarId) {
        let known = self.facts.ctors.get(&y).and_then(|known| known.1);
        let how = self.reads.how(x);
        if let Some(kinds) = self.reads.counts.on.get(&x).copied() {
            return self.tell_on(y, kinds);
        }
        let tells_of_maps = self.tells_of(y);
        let forms: Vec<(u32, numbers::Of, Vec<abi::Held>)> = numbers::of_a_map(i)
            .filter(|(_, of, _)| match of {
                numbers::Of::AMap => tells_of_maps,
                numbers::Of::Generator => self.how_it_tells().tells_of_generators(),
            })
            .collect();
        // (what's let go of is nothing that anybody sees)
        if forms.is_empty()
            || known.is_some_and(|(_, is_of_a_map)| !is_of_a_map)
            || how == Read::LetGo
        {
            return;
        }
        let how = self.looks(x);
        let o = self.get(y);
        let [tells, on] = [(); 2].map(|()| self.b.create_block());
        self.b.set_cold_block(tells);
        // (the header's second half, and what its fields have to hold, or the one that's read)
        let head = self.b.ins().load(types::I32, NOTRAP, o, 4);
        for (header, _, holds) in forms {
            let next = self.b.create_block();
            let ask = self.b.create_block();
            let is = (self.b.ins()).icmp_imm_u(IntCC::Equal, head, i64::from(header));
            self.b.ins().brif(is, ask, &[], next, &[]);
            self.b.switch_to_block(ask);
            let asked = holds
                .iter()
                .filter(|h| how == Read::Whole || u32::from(h.field) == i);
            asked.for_each(|h| self.go_on_if_held(o, h, next));
            self.b.ins().jump(tells, &[]);
            self.b.switch_to_block(next);
        }
        self.b.ins().jump(on, &[]);
        self.b.switch_to_block(tells);
        match how {
            Read::Opened => {
                let i = self.b.ins().iconst(types::I32, i64::from(i));
                self.tell_number(y, "slean_ir_rt_looks_opened", &[o, i]);
            }
            _ => self.tell_number(y, "slean_ir_rt_looks", &[o]),
        }
        self.b.ins().jump(on, &[]);
        self.b.switch_to_block(on);
    }

    /// What the read is that gives `x` ([`Reads::how`]): of an object that has all its parts only where the check of ownership says so, too.
    fn looks(&self, x: VarId) -> Read {
        let right = || self.jit.right_to_look(&self.reads);
        match self.reads.how(x) {
            _ if self.reads.is_opened(x) => Read::Opened,
            Read::Whole if !*self.right_to_look.get_or_init(right) => Read::Opened,
            how => how,
        }
    }

    /// The same: calls `rt`, which tells, where the function tells of what it sees of `x`.
    fn tell_number(&mut self, x: VarId, rt: &str, args: &[ir::Value]) {
        let may_be_asked = self.how_it_tells().tells_of(x) == numbers::Tells::UnlessAsked;
        let Some(asked) = self.asked.filter(|_| may_be_asked) else {
            self.call_rt(rt, args);
            return;
        };
        let [tells, on] = [(); 2].map(|()| self.b.create_block());
        self.b.ins().brif(asked, on, &[], tells, &[]);
        self.b.set_cold_block(tells);
        self.b.switch_to_block(tells);
        self.call_rt(rt, args);
        self.b.ins().jump(on, &[]);
        self.b.switch_to_block(on);
    }

    /// Whether the function makes a generator of names anew ([`numbers::Counts::anew`]): by its code before any pass, which may have left no more of that than what's done in a cell.
    fn makes_anew(&self) -> bool {
        !self.jit.is_aot()
            && *self.anew.get_or_init(|| {
                let given = self.jit.env.body(name_of(self.self_id));
                self.reads.counts.anew && numbers::is_to_tell()
                    || numbers::makes_anew(given.as_deref())
            })
    }

    /// The same: whether the caller asks by himself, before the function, in the form that a closure has, does anything ([`slean_base::numbers::asks_itself`]).
    fn ask_who_calls(&mut self) {
        let f = name_of(self.self_id);
        if f.last_str() == Some("_boxed")
            && !matches!(self.how_it_tells(), numbers::How::Nothing)
            && let Some((func, _)) = self.jit.defined.get(&self.self_id)
        {
            let own = self.func_ref(*func);
            let own = self.b.ins().func_addr(types::I64, own);
            self.asked = self.call_rt("slean_ir_rt_asked", &[own]);
        }
    }

    /// Goes on in a new block where `o` holds that, and to `not` where it doesn't.
    fn go_on_if_held(&mut self, o: ir::Value, h: &abi::Held, not: ir::Block) {
        let [object, on] = [(); 2].map(|()| self.b.create_block());
        let at = 8 + 8 * i32::from(h.field);
        let held = self.b.ins().load(types::I64, NOTRAP, o, at);
        if h.boxed == abi::Boxed::Zero {
            let other = self.b.create_block();
            let is_zero = self.b.ins().icmp_imm_u(IntCC::Equal, held, 1);
            self.b.ins().brif(is_zero, on, &[], other, &[]);
            self.b.switch_to_block(other);
        }
        let boxed = self.b.ins().band_imm_u(held, 1);
        let to = if h.boxed == abi::Boxed::Any { on } else { not };
        self.b.ins().brif(boxed, to, &[], object, &[]);
        self.b.switch_to_block(object);
        let tag = self.b.ins().load(types::I8, NOTRAP, held, 7);
        let above = self.b.ins().iadd_imm_s(tag, -i64::from(h.first));
        let most = i64::from(h.last - h.first);
        let is = (self.b.ins()).icmp_imm_u(IntCC::UnsignedLessThanOrEqual, above, most);
        if h.a_files {
            let string = self.b.create_block();
            self.b.ins().brif(is, string, &[], not, &[]);
            self.b.switch_to_block(string);
            let marks = self.b.ins().load(types::I8, NOTRAP, held, 6);
            let any = &raw const abi::ANY_MAY_BE_A_FILES;
            let any = self.b.ins().iconst(types::I64, any as usize as i64);
            let any = self.b.ins().load(types::I8, NOTRAP, any, 0);
            let marks = self.b.ins().bor(marks, any);
            let mark = i64::from(abi::STRING_IS_A_FILES);
            let is = self.b.ins().band_imm_u(marks, mark);
            self.b.ins().brif(is, on, &[], not, &[]);
        } else {
            self.b.ins().brif(is, on, &[], not, &[]);
        }
        self.b.switch_to_block(on);
    }

    /// spec 015 FR12: counts a run (a call, or a loop iteration: the header is where self tail calls jump) in `counter`, has the
    /// function's batch compiled again thoroughly at the [`tier2_runs`]th, and goes on in that code as soon as it's there, whichever
    /// thread compiled it. The count is a plain load and store: a lost increment only delays it.
    ///
    /// It ends there. Of many threads in one loop, each wrote the line of memory at every turn that the others had just written, and only
    /// the one that counted the last run ever left: a loop that 176 threads ran took up to 40 times as long.
    fn count_run(&mut self, counter: &'static std::sync::atomic::AtomicU32) {
        let own = self.jit.env.code(self.self_id);
        let slot = own.and_then(|c| self.jit.entry_slot(&c));
        let [counts, counted, last, better, body] = [(); 5].map(|()| self.b.create_block());
        for cold in [counted, last, better] {
            self.b.set_cold_block(cold);
        }
        let addr = counter as *const _ as usize as i64;
        let addr = self.b.ins().iconst(types::I64, addr);
        let n = self.b.ins().load(types::I32, NOTRAP, addr, 0);
        let n = self.b.ins().iadd_imm_u(n, 1);
        let runs = i64::from(tier2_runs());
        let below = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, n, runs);
        self.b.ins().brif(below, counts, &[], counted, &[]);
        self.b.switch_to_block(counts);
        self.b.ins().store(NOTRAP, n, addr, 0);
        self.b.ins().jump(body, &[]);
        self.b.switch_to_block(counted);
        let is_last = self.b.ins().icmp_imm_u(IntCC::Equal, n, runs);
        self.b.ins().brif(is_last, last, &[], better, &[]);
        self.b.switch_to_block(last);
        self.b.ins().store(NOTRAP, n, addr, 0);
        let key = slot.map_or(0, EntrySlot::key);
        let key = self.b.ins().iconst(types::I64, key as i64);
        let f = self.b.ins().iconst(types::I32, i64::from(self.self_id));
        self.call_rt("slean_ir_rt_tier_up", &[key, f]);
        self.b.ins().jump(better, &[]);
        self.b.switch_to_block(better);
        // The rest of this run, and of its loop, in the thorough code: called with the parameters as they are now (owned ones
        // passed on, borrowed ones still held by this frame).
        let decl = self.jit.env.signature(name_of(self.self_id));
        match (slot, decl) {
            (Some(slot), Some(decl)) => {
                let target = self.entry_in(slot.thorough.as_ptr() as usize);
                let rest = self.b.create_block();
                self.b.set_cold_block(rest);
                self.b.ins().brif(target, rest, &[], body, &[]);
                self.b.switch_to_block(rest);
                let how = self.jit.convention(&decl, false);
                let args = decl.params().iter().filter(|p| how.has(p));
                let args = args.map(|p| self.get(p.x)).collect();
                let args = self.pass(&how, args);
                let c = self.call_as(&how, Target::At(target), &args);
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
        work: &mut Work<'f>,
    ) -> Result<(), String> {
        self.facts = facts;
        // spec 015 FR46: a comparison at the end goes with the `case` on it
        let compared = self.compared(b);
        let end = compared.as_ref().map_or(b.instrs.len(), |c| c.at);
        // spec 047 FR17: the counts that an operation before them has emitted
        let mut emitted = 0;
        // spec 043 FR20: the reads of one object of which the first has told
        let mut told = 0;
        // spec 015 FR130: the counts that go with the release of an object behind them
        let mut hands = hands::Hands::default();
        for (k, instr) in b.instrs[..end].iter().enumerate() {
            if k < emitted {
                continue;
            }
            if hands.is_over(k) && matches!(instr, Instr::Inc { .. }) {
                hands = self.hands(&b.instrs[..end], k);
            }
            if hands.has(k) {
                continue;
            }
            if let Instr::Dec { x, .. } = instr
                && hands.is_release(k)
            {
                let (objs, _) = self.facts.ctors[x];
                self.hand_over(&hands, *x, objs);
                continue;
            }
            match instr {
                // (the remainder's code has answered it)
                Instr::Vdecl(x, _, _) if self.asks.answers(*x) => {}
                Instr::Vdecl(x, t, e) => {
                    self.tell_what_it_sees(*x, e, t);
                    // (an object file is for any process, and one that records nothing would ask for nothing)
                    if let Expr::Ctor(i, _) | Expr::Reuse(_, i, ..) = e
                        && !self.jit.is_aot()
                        && crate::places::makes_one(i)
                    {
                        self.call_rt("slean_ir_rt_place_made", &[]);
                    }
                    if let Expr::Ctor(i, ys) | Expr::Reuse(_, i, _, ys) = e
                        && let Some(prefix) = numbers::prefix_of_one(i, ys)
                        && self.makes_anew()
                    {
                        let prefix = self.arg(prefix);
                        self.call_rt("slean_ir_rt_made_anew", &[prefix]);
                    }
                    if let Expr::Ctor(i, ys) | Expr::Reuse(_, i, _, ys) = e
                        && let Some(prefix) = numbers::like_one(i, ys)
                        && !self.jit.is_aot()
                        && numbers::is_to_tell()
                    {
                        let prefix = self.arg(prefix);
                        self.tell_of_one_like_it(prefix);
                    }
                    if let Expr::Proj(_, y) = e
                        && k >= told
                    {
                        let reads = crate::field_reads::of_one(&b.instrs[k..], *y);
                        told = k + reads.len();
                        self.tell_reads(*y, &reads);
                    }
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
                        && let Some(&place) = self.jit.stack_ctors.get(x)
                    {
                        let v = self.stack_ctor(place, i, ys);
                        self.set(*x, v);
                        continue;
                    }
                    if let Some(v) = self.small_sum(*x, e) {
                        self.set(*x, v);
                        self.note_boxed(*x, v);
                        continue;
                    }
                    let behind = &b.instrs[k + 1..][..self.counts_behind(b, k, e)];
                    self.slow_counts = behind.to_vec();
                    let (to, v) = match (self.asks.of(*x), e) {
                        (Some(asked), Expr::Fap(_, ys)) => (asked.answer, self.answer(asked, ys)),
                        _ => (*x, self.expr(*x, e, t)?),
                    };
                    if std::mem::take(&mut self.slow_counts).is_empty() {
                        emitted = k + 1 + behind.len();
                    }
                    self.set(to, v);
                    self.note_boxed(to, v);
                    if let Expr::Ctor(i, _) | Expr::Reuse(_, i, _, _) = e
                        && i.is_ref()
                    {
                        let header = crate::field_reads::header_of(i);
                        // (whatever it is, the function has put into it all that it can read there)
                        self.facts.ctors.insert(*x, (i.size, Some((header, false))));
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
                    let on = &self.reads.counts.on;
                    let counts = y.var().is_some_and(|y| on.contains_key(&y));
                    if !counts && self.makes_anew() {
                        self.call_rt("slean_ir_rt_set_anew", &[o]);
                    }
                    let v = self.arg(y);
                    if *i == 0 && y.var().is_some() && !self.jit.is_aot() && numbers::is_to_tell() {
                        self.tell_of_one_like_it(v);
                    }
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
                Instr::Inc { x, .. } if self.multi.contains_key(x) => {
                    return Err(format!("inc of x_{x} held in registers"));
                }
                Instr::Inc { .. } | Instr::Dec { .. } => self.count(instr),
                // spec 046 FR3: a value held in registers has no object to free.
                Instr::Del(x) if self.multi.contains_key(x) => {}
                // (an object of the frame goes with the frame)
                Instr::Del(x) if self.jit.stack_ctors.contains_key(x) => {}
                Instr::Del(x) => {
                    // `lean_del_object`: the variable may hold a tagged scalar.
                    let o = self.get(*x);
                    let free = self.b.create_block();
                    let done = self.b.create_block();
                    let scalar = self.b.ins().band_imm_u(o, 1);
                    self.b.ins().brif(scalar, done, &[], free, &[]);
                    self.b.switch_to_block(free);
                    self.c_call(lean_free_object, &[types::I64], types::INVALID, &[o]);
                    self.b.ins().jump(done, &[]);
                    self.b.switch_to_block(done);
                }
            }
        }
        // spec 015 FR2: every path out of the run charges what it counted, before it branches,
        // jumps, returns or raises
        self.flush_heartbeats();
        match &b.term {
            Terminal::Case { tid, alts, .. } if let Some(c) = &compared => {
                self.compared_case(c, (tid, alts), &scope, work);
            }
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
            Terminal::Case { tid, x, x_ty, alts } => {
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
                            let is_of_a_map = numbers::is_of_a_map(&i.name);
                            f.ctors.insert(*x, (i.size, Some((header, is_of_a_map))));
                        }
                        f
                    })
                    .collect();
                // As Lean's interpreter runs a case: `lean_obj_tag` compared with the constructor of
                // each alternative, and its error where none has it. Lean's compiler leaves out an
                // alternative that it believes never comes, by a proof or by what a constant was
                // declared as, whatever an initializer sets that to; then a value nobody names comes.
                // Where every constructor is named, only C code can give such a value (a `bool` that is
                // 4), and what stock Lean runs as C goes on with the last alternative (`CaseOf::last`).
                // spec 046 FR12: alternatives that are the same code up to the names they bind,
                // and know the same of the discriminant, share one block (clang's tail merging
                // of C's identical cases).
                let knows = |a: &Alt| match a {
                    Alt::Ctor(i, _) if object && i.is_ref() => Some(i.size),
                    _ => None,
                };
                let rep: Vec<usize> = (0..alts.len())
                    .map(|k| {
                        (0..k)
                            .find(|&j| {
                                let (a, b) = (alts[j].body(), alts[k].body());
                                knows(&alts[j]) == knows(&alts[k])
                                    && crate::conv::alpha::alpha_eq(a, b)
                                    && self.jit.asks_alike(a, b)
                            })
                            .unwrap_or(k)
                    })
                    .collect();
                // A block that alternatives of other constructors share knows the number of fields alone: which header
                // the object has there, the code of the block can't say (a watched field's read would go untold).
                let mut facts_in = facts_in;
                for k in 0..alts.len() {
                    if rep[k] != k || !rep.iter().enumerate().any(|(j, &r)| r == k && j != k) {
                        continue;
                    }
                    if let Some(known) = facts_in[k].ctors.get_mut(x) {
                        known.1 = None;
                    }
                }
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
                let default = alts.iter().position(|a| matches!(a, Alt::Default(_)));
                let otherwise = match (default, blocks.last()) {
                    (Some(d), _) => blocks[d],
                    (None, Some(&last)) if tid.last => last,
                    _ => self.incomplete_case(),
                };
                let named = |refs: Option<bool>| -> Vec<(u128, ir::Block)> {
                    let alts = alts.iter().zip(&blocks);
                    let of = |i: &CtorInfo| refs.is_none_or(|r| r == i.is_ref());
                    alts.filter_map(|(a, &blk)| match a {
                        Alt::Ctor(i, _) if of(i) => Some((i.cidx as u128, blk)),
                        _ => None,
                    })
                    .collect()
                };
                // spec 046 FR14: a case on an object tests whether it is a scalar first, as a constructor
                // that holds nothing at run time is, then compares its constructor, those of its own
                // kind first. The discriminant's type says nothing of its kind: with a field of type
                // `Void` a constructor is a scalar, and the type an `obj` (#45).
                if object {
                    let v = self.get(*x);
                    let (scalars, objects) = (named(Some(false)), named(Some(true)));
                    if scalars.iter().chain(&objects).all(|e| e.1 == otherwise) {
                        self.b.ins().jump(otherwise, &[]);
                    } else {
                        // (Cranelift puts the blocks behind a branch's second target first: the scalars'
                        // code lies next, and an object's alternative next to its comparison.)
                        let (sb, ob) = (self.b.create_block(), self.b.create_block());
                        let scalar = self.b.ins().band_imm_u(v, 1);
                        let is_object = self.b.ins().icmp_imm_u(IntCC::Equal, scalar, 0);
                        self.b.ins().brif(is_object, ob, &[], sb, &[]);
                        self.b.switch_to_block(sb);
                        let tag = self.scalar_tag(v);
                        self.dispatch_kinds(tag, &scalars, &objects, otherwise, default.is_none());
                        self.b.switch_to_block(ob);
                        let tag = self.b.ins().uload8(types::I32, NOTRAP, v, 7);
                        self.dispatch_kinds(tag, &objects, &scalars, otherwise, default.is_none());
                    }
                } else {
                    let tag = if let Some(t) = held {
                        // spec 046 FR3: a value held in registers carries its tag
                        t
                    } else if matches!(cl_ty(x_ty), types::I64 | types::I32) {
                        self.get(*x)
                    } else {
                        let v = self.get(*x);
                        self.b.ins().uextend(types::I32, v)
                    };
                    match named(None)[..] {
                        // (what a comparison of this code's gave: 0 or 1, and nothing else)
                        [(0, no), (1, yes)] | [(1, yes), (0, no)] if self.is_bool(tag) => {
                            self.b.ins().brif(tag, yes, &[], no, &[]);
                        }
                        ref named => self.dispatch(tag, &apart_from(named, otherwise), otherwise),
                    }
                }
                for (k, ((a, blk), f)) in alts.iter().zip(blocks).zip(facts_in).enumerate() {
                    if rep[k] == k {
                        work.push((blk, a.body(), scope.clone(), f));
                    }
                }
            }
            Terminal::Unreachable => {
                self.fail("slean_ir_rt_unreachable", crate::code::UNREACHABLE)?;
            }
        }
        Ok(())
    }

    /// Emits `counts`, each an `inc` or a `dec`.
    fn count_all(&mut self, counts: &[Instr]) {
        for i in counts {
            self.count(i);
        }
    }

    /// Emits the count `i`, an `inc` or a `dec`.
    fn count(&mut self, i: &Instr) {
        match i {
            // spec 046 FR3: a value held in registers is exclusive: its `dec` releases its fields.
            Instr::Dec { x, n, .. } if self.multi.contains_key(x) => {
                let leaves = self.multi[x].1.clone();
                for _ in 0..*n {
                    for &l in &leaves {
                        self.dec(l, true);
                    }
                }
            }
            // spec 015 FR46: a small number has no reference count, and what a literal leaves is one.
            Instr::Inc { x, .. } | Instr::Dec { x, .. }
                if self.facts.small.contains_key(x) || self.asks.of(*x).is_some() => {}
            Instr::Inc { x, n, check, .. } => {
                let o = self.get(*x);
                self.inc(o, *n, *check);
            }
            Instr::Dec { x, n, check, .. } => {
                match self.facts.ctors.get(x) {
                    // (Just in time a case has only told the constructor, not that the value
                    // is an object.)
                    Some(&(objs, _)) if *n == 1 && self.jit.inline_rc => {
                        let o = self.get(*x);
                        self.dec_ref_known(o, objs, *check && !self.jit.is_aot());
                    }
                    _ => {
                        for _ in 0..*n {
                            let o = self.get(*x);
                            self.dec(o, *check);
                        }
                    }
                }
            }
            _ => unreachable!("a count"),
        }
    }

    /// spec 046 FR12: a branch on `tag` to the blocks of `entries` (each a tag and its block),
    /// every other tag going to `otherwise`. One entry is one branch on its tag; few runs of
    /// consecutive tags going to one block are a chain of range checks, as clang lowers such a
    /// switch, not a table.
    fn dispatch(&mut self, tag: ir::Value, entries: &[(u128, ir::Block)], otherwise: ir::Block) {
        if entries.is_empty() {
            self.b.ins().jump(otherwise, &[]);
            return;
        }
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

    /// spec 046 FR14: [`Translator::dispatch`] of a scalar or of an object with constructor `tag`: among
    /// the alternatives of its `own` kind, then among the `others`, whose constructors it never has where
    /// Lean's code made it. (C code may give an object without fields for a constructor that has none,
    /// where `lean.h` has a scalar, and Lean's code takes it.) `named`: the alternatives name each value
    /// that Lean's code gives, so that `own` has it.
    fn dispatch_kinds(
        &mut self,
        tag: ir::Value,
        own: &[(u128, ir::Block)],
        others: &[(u128, ir::Block)],
        otherwise: ir::Block,
        named: bool,
    ) {
        let others = apart_from(others, otherwise);
        if own.is_empty() || others.is_empty() {
            let own = apart_from(own, otherwise);
            self.dispatch(tag, if own.is_empty() { &others } else { &own }, otherwise);
            return;
        }
        let rest = self.b.create_block();
        if named {
            self.b.set_cold_block(rest);
        }
        if let &[(k, blk)] = own {
            let another = self.b.ins().icmp_imm_u(IntCC::NotEqual, tag, k as i64);
            self.b.ins().brif(another, rest, &[], blk, &[]);
        } else {
            self.dispatch(tag, own, rest);
        }
        self.b.switch_to_block(rest);
        self.dispatch(tag, &others, otherwise);
    }

    /// Whether `v` is 0 or 1 by the instruction that made it, a comparison ([`Facts::bools`]), widened
    /// or not.
    fn is_bool(&self, v: ir::Value) -> bool {
        use ir::{InstructionData as I, Opcode as O};
        let dfg = &self.b.func.dfg;
        match dfg.value_def(v) {
            ir::ValueDef::Result(inst, 0) => match dfg.insts[inst] {
                I::IntCompare { .. } | I::FloatCompare { .. } => true,
                I::Unary {
                    opcode: O::Uextend,
                    arg,
                } => self.is_bool(arg),
                _ => false,
            },
            _ => self.facts.bools.contains(&v),
        }
    }

    /// Where a case goes with a value that none of its alternatives names: one block of the function,
    /// made at the first ([`Translator::define_incomplete_case`]).
    fn incomplete_case(&mut self) -> ir::Block {
        *self.incomplete.get_or_insert_with(|| {
            let blk = self.b.create_block();
            self.b.set_cold_block(blk);
            blk
        })
    }

    /// The code of [`Translator::incomplete_case`]'s block, if there is one.
    fn define_incomplete_case(&mut self) -> Result<(), String> {
        if let Some(blk) = self.incomplete {
            self.b.switch_to_block(blk);
            self.fail("slean_ir_rt_incomplete_case", crate::code::INCOMPLETE_CASE)?;
        }
        Ok(())
    }

    /// The constructor that the scalar `v` stands for, 32 bits as `lean_obj_tag` gives it: a `Switch`
    /// on a 64-bit value first tests that it fits a jump table's index.
    fn scalar_tag(&mut self, v: ir::Value) -> ir::Value {
        let u = self.b.ins().ushr_imm_u(v, 1);
        self.b.ins().ireduce(types::I32, u)
    }

    /// `lean_inc_n` (`check`: `o` may be a tagged scalar) for a constant `n`: inline, or a call of the shared helper
    /// ([`Jit::inline_rc`]).
    ///
    /// spec 015 FR102: at most [`abi::LEAN_RC_INC_MAX`] at a time, as `lean_inc_ref_n` has it: a count that such a step
    /// takes too far stays where it is for good, a longer step could take it past there, to one that frees the object.
    fn inc(&mut self, o: ir::Value, n: u32, check: bool) {
        if check && self.is_boxed_scalar_const(o) {
            return;
        }
        // (it fits: 65,536)
        const MOST: u32 = abi::LEAN_RC_INC_MAX as u32;
        let mut left = n;
        while left > MOST {
            self.inc_step(o, MOST, check);
            left -= MOST;
        }
        self.inc_step(o, left, check);
    }

    fn inc_step(&mut self, o: ir::Value, n: u32, check: bool) {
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
    /// ([`Jit::inline_rc`]).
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
        let cold = self.c_func(lean_dec_ref_cold, &[types::I64], types::INVALID);
        emit_dec(&mut self.b, o, check, cold);
    }

    /// spec 015 FR42: `lean_dec_ref_known(o, objs)`, a heap object whose constructor has `objs`
    /// object fields: exclusive, each field's `lean_dec` and the object freed
    /// (`lean_free_object`) here, as cold code (FR62); otherwise `lean_dec_ref` (`check`: `o` may be a tagged scalar).
    fn dec_ref_known(&mut self, o: ir::Value, objs: u32, check: bool) {
        let (rc, done) = emit_one_less(&mut self.b, o, check);
        self.cold_code(|t| {
            let [free, many] = [(); 2].map(|()| t.b.create_block());
            let excl = t.b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
            t.b.ins().brif(excl, free, &[], many, &[]);
            t.b.switch_to_block(free);
            for i in 0..objs {
                let f = t.b.ins().load(types::I64, NOTRAP, o, (8 + 8 * i) as i32);
                t.dec(f, true);
            }
            t.c_call(lean_free_object, &[types::I64], types::INVALID, &[o]);
            t.b.ins().jump(done, &[]);
            t.b.switch_to_block(many);
            t.c_call(lean_dec_ref_cold, &[types::I64], types::INVALID, &[o]);
            t.b.ins().jump(done, &[]);
        });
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
            self.c_call(lean_alloc_object, &[types::I64], types::I64, &[szv])
                .unwrap()
        } else {
            let szv = self.b.ins().iconst(types::I32, sz1 as i64);
            self.c_call(
                lean_alloc_small_object_core,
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

    /// spec 048 FR5: constructor `i` written into the cell `o`, which is this function's alone, but for what is `left` there as
    /// it is.
    fn write_cell(&mut self, o: ir::Value, i: &CtorInfo, left: &Left, ys: &[Arg]) {
        if !left.tag {
            // `m_other`, the number of objects, with `m_tag`: what a release goes by. (The count is 1, and `m_cs_sz` stays
            // the cell's own, for the allocator.)
            let rest = constructor_header_rest(i.cidx, i.size, 0) >> 16;
            let rest = self.b.ins().iconst(types::I16, i64::from(rest));
            self.b.ins().store(NOTRAP, rest, o, 6);
        }
        for (k, a) in (0..).zip(ys) {
            if !left.fields.contains(&k) {
                let v = self.arg(a);
                self.b.ins().store(NOTRAP, v, o, 8 + 8 * k as i32);
            }
        }
    }

    /// spec 015 FR25: constructor `i` at this `place` in this function's stack frame, persistent (`m_rc` 0: `inc`/`dec`
    /// skip it, no callee takes it as exclusive), for the calls that never let it escape.
    fn stack_ctor(&mut self, place: u32, i: &CtorInfo, ys: &[Arg]) -> ir::Value {
        let size = 8 + 8 * i.size;
        let slot = *self.places.entry(place).or_insert_with(|| {
            let kind = ir::StackSlotKind::ExplicitSlot;
            self.b
                .create_sized_stack_slot(StackSlotData::new(kind, 0, 3))
        });
        // (as large as the largest object that's ever there)
        let slots = &mut self.b.func.sized_stack_slots;
        slots[slot].size = slots[slot].size.max(size);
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
            && !self.passes_stack_object(ys);
        if !tail && !crate::conv::mv::taken_apart(b, k, x, same) {
            return Ok(false);
        }
        // (a map's object that this function looks into has to be one: spec 043 FR38)
        let of_a_map = |i: &CtorInfo| numbers::is_of_a_map(&i.name);
        if !tail && layout.ctors.iter().any(of_a_map) && self.tells_of(x) {
            return Ok(false);
        }
        let fr = self.func_ref(func);
        let how = self.jit.mv_convention(&decl, layout.leaves);
        let args = self.pass_args(&how, &decl, ys);
        self.flush_heartbeats();
        if tail {
            self.jump_as(&how, fr, &args)?;
            return Ok(true);
        }
        let c = self.call_as(&how, Target::Function(fr), &args);
        let rs = self.b.inst_results(c).to_vec();
        self.multi.insert(x, (rs[0], rs[1..].to_vec()));
        Ok(true)
    }

    /// spec 015 FR25: whether a call with the arguments `ys` takes an object of this frame's. A jump
    /// gives the frame to the callee, and the next turn of a loop builds its own in the same place,
    /// so such a tail call stays a call, as in Lean's C, which releases the object after it.
    fn passes_stack_object(&self, ys: &[Arg]) -> bool {
        ys.iter()
            .any(|a| matches!(a, Arg::Var(y) if self.jit.stack_ctors.contains_key(y)))
    }

    /// spec 046 FR10: `let x := f ys; ret x`, the function's last instruction, as a jump to `f`
    /// (`return_call`), which reuses this function's frame, as C compilers do with Lean's C (a
    /// chain of such calls, mutual recursion through them included, runs in constant stack). Only
    /// from a function of the `tail` calling convention ([`Jit::tail_compatible`]) to another of
    /// the same result type, called directly; not with an argument that is an object of this frame
    /// (spec 015 FR25), which the jump gives to the callee's, nor where heartbeats are charged after
    /// the call. The other objects of the frame are gone by then: the check has them gone at every
    /// return, and nothing comes between the call and its `ret`. Whether it emitted the jump.
    fn tail_call(&mut self, f: &Name, ys: &[Arg]) -> Result<bool, String> {
        // (a call without arguments reads a constant)
        if ys.is_empty() || self.passes_stack_object(ys) {
            return Ok(false);
        }
        let Callee::Direct { func, decl, how } = self.callee(f)? else {
            return Ok(false);
        };
        if !self.jumps_to(&how) {
            return Ok(false);
        }
        // (one of its circle)
        let bytes = self.given.map_or(0, given::Given::bytes);
        let func = match self.jit.inner.get(&intern(f)) {
            Some((inner, its)) if *its <= bytes => *inner,
            _ => func,
        };
        let fr = self.func_ref(func);
        let args = self.pass_args(&how, &decl, ys);
        self.flush_heartbeats();
        self.jump_as(&how, fr, &args)?;
        Ok(true)
    }

    /// spec 046 FR10: `let x := f ys; ret x` for a closure `f`, the function's last instruction, as a jump to
    /// `lean_apply_<n>`, which jumps to the closure's code when the call saturates it (spec 010 FR60): a chain of
    /// continuations runs in constant stack. Only from a function of the `tail` convention returning an object, with
    /// arguments that are all in registers and none an object of this frame. Whether it emitted the jump.
    fn tail_apply(&mut self, x: VarId, ys: &[Arg]) -> Result<bool, String> {
        let how = self.jit.runtime_convention(1 + ys.len());
        let Some(apply) = Runtime::apply(ys.len()) else {
            return Ok(false);
        };
        if !self.jumps_to(&how) || self.passes_stack_object(ys) {
            return Ok(false);
        }
        // spec 015 FR2: the closure's code may read the heartbeats
        self.flush_heartbeats();
        let mut args = vec![self.get(x)];
        args.extend(ys.iter().map(|a| self.arg(a)));
        let types = vec![types::I64; args.len()];
        let apply = self.c_func(apply, &types, types::I64);
        let args = self.pass(&how, args);
        self.jump_as(&how, apply, &args)?;
        Ok(true)
    }

    /// `f ys`, which `x` is bound to, if a variable is.
    fn full_app(
        &mut self,
        x: Option<VarId>,
        f: &Name,
        ys: &[Arg],
        t: &IrType,
    ) -> Result<ir::Value, String> {
        let callee = self.callee(f)?;
        // spec 015 FR2: a call that may read the heartbeats, or never return, comes after the run's
        // charges; a primitive emitted inline does neither
        if !matches!(callee, Callee::Inline { .. }) {
            self.flush_heartbeats();
        }
        match callee {
            Callee::Direct { func, decl, how } => {
                let fr = self.func_ref(func);
                let args = self.pass_args(&how, &decl, ys);
                self.flush_heartbeats();
                let c = self.call_as(&how, Target::Function(fr), &args);
                let r = self.b.inst_results(c)[0];
                Ok(r)
            }
            Callee::Inline { f, decl } => {
                let mut args = Vec::new();
                let mut known = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void | IrType::Erased) {
                        continue;
                    }
                    args.push(self.arg(a));
                    known.push(self.known(a));
                }
                let code =
                    ops::code(f).ok_or_else(|| format!("no machine code for `{}`", f.symbol()))?;
                let changes = matches!(f.counts(), Counts::Changes { .. });
                let once = || {
                    self.jit
                        .once()
                        .zip(x)
                        .is_some_and(|(xs, x)| xs.contains(&x))
                };
                let once = changes && once();
                Ok(self.run(
                    code,
                    &ops::Args {
                        values: &args,
                        known: &known,
                        once,
                    },
                ))
            }
            Callee::Absolute {
                addr,
                decl,
                how,
                slot,
                direct,
            } => {
                let args = self.pass_args(&how, &decl, ys);
                let Some(s) = slot else {
                    let target = self.b.ins().iconst(types::I64, addr as i64);
                    let c = self.call_as(&how, Target::At(target), &args);
                    return Ok(self.b.inst_results(c)[0]);
                };
                let p = self.entry_in(s);
                let Some(func) = direct else {
                    // An empty slot: the address the function had when this code was compiled.
                    let known = self.b.ins().iconst(types::I64, addr as i64);
                    let empty = self.b.ins().icmp_imm_u(ir::condcodes::IntCC::Equal, p, 0);
                    let target = self.b.ins().select(empty, known, p);
                    let c = self.call_as(&how, Target::At(target), &args);
                    return Ok(self.b.inst_results(c)[0]);
                };
                // A function of this batch: its own code here while its slot is still empty.
                let indirect = self.b.create_block();
                let local = self.b.create_block();
                let join = self.b.create_block();
                self.b.set_cold_block(local);
                self.b.ins().brif(p, indirect, &[], local, &[]);
                self.b.switch_to_block(indirect);
                let c = self.call_as(&how, Target::At(p), &args);
                let r = self.b.inst_results(c)[0];
                let ty = self.b.func.dfg.value_type(r);
                self.b.append_block_param(join, ty);
                self.b.ins().jump(join, &[r.into()]);
                self.b.switch_to_block(local);
                let fr = self.func_ref(func);
                let c = self.call_as(&how, Target::Function(fr), &args);
                let r = self.b.inst_results(c)[0];
                self.b.ins().jump(join, &[r.into()]);
                self.b.switch_to_block(join);
                Ok(self.b.block_params(join)[0])
            }
            Callee::Boxed { func, decl, how } => {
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
                let args = self.pass(&how, args);
                let c = self.call_as(&how, Target::Function(fr), &args);
                let r = self.b.inst_results(c)[0];
                // spec 015 FR2: the boxes made here are no heartbeats
                let made = Boxes::of(decl.params(), decl.result_type());
                self.hb -= i64::from(made.args + made.result);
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
                    let p = self.entry_in(slot.key());
                    self.b.ins().brif(p, native, &[], interp, &[]);
                    self.b.switch_to_block(native);
                    let how = self.jit.convention(&decl, false);
                    let args = self.pass_args(&how, &decl, ys);
                    let c = self.call_as(&how, Target::At(p), &args);
                    let r = self.b.inst_results(c)[0];
                    self.b.ins().jump(join, &[r.into()]);
                    self.b.switch_to_block(interp);
                    join
                });
                let mut slots = Vec::new();
                for a in ys {
                    let v = self.arg(a);
                    slots.push(given::as_bits(&mut self.b, v));
                }
                let arr = self.spill(&slots);
                let h = self.handle();
                let d = self.named(f);
                let r = self.call_rt("slean_ir_rt_call", &[h, d, arr]).unwrap();
                let r = given::of_bits(&mut self.b, r, ty);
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
                    slots.push(given::as_bits(&mut self.b, v));
                }
                let arr = self.spill(&slots);
                let h = self.handle();
                let d = self.named(f);
                let r = self.call_rt("slean_ir_rt_call", &[h, d, arr]).unwrap();
                Ok(given::of_bits(&mut self.b, r, cl_ty(t)))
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
        // spec 015 FR9: one that can hold a closure which holds an environment is the running evaluation's
        if crate::fixed::holds_one_that_tells(&*self.jit.env, f) {
            let h = self.handle();
            let d = self.named(f);
            let v = self.call_rt("slean_ir_rt_own_load", &[h, d]).unwrap();
            return Ok(given::of_bits(&mut self.b, v, ty));
        }
        // In a process running sessions, its value is the calling session's (spec 044 OQ1: it may
        // hold that session's `[init]` values), which the runtime keeps by session.
        if abi::session_hooks().is_some() {
            let h = self.handle();
            let d = self.named(f);
            let v = self.call_rt("slean_ir_rt_session_load", &[h, d]).unwrap();
            return Ok(given::of_bits(&mut self.b, v, ty));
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
        Ok(given::of_bits(&mut self.b, r, ty))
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

    /// The value of `e`, which `x` is bound to.
    fn expr(&mut self, x: VarId, e: &Expr, t: &IrType) -> Result<ir::Value, String> {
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
            Expr::Reuse(x, i, left, ys) if left.cell => {
                let o = self.get(*x);
                self.write_cell(o, i, left, ys);
                o
            }
            Expr::Reuse(x, i, left, ys) => {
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
                self.write_cell(o, i, left, ys);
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
            Expr::Proj(i, y) | Expr::UProj(i, y) => {
                let o = self.get(*y);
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
                    let place = self.reads.places.get(&x);
                    if place.is_some_and(|all| all.iter().all(|f| self.jit.is_leans_own(f))) {
                        // (so that the very next call is the one that's meant)
                        self.flush_heartbeats();
                        self.call_rt("slean_ir_rt_place_moves", &[]);
                    }
                    self.full_app(Some(x), c, ys, t)?
                }
            }
            Expr::Pap(c, ys) => {
                // spec 015 FR2: as a call (the interpreter's `pap` for a function it runs)
                self.flush_heartbeats();
                // spec 015 FR9: a closure over one that tells evaluations apart holds the environment that it's made in.
                let tells = self.jit.tells(c);
                let home = tells.then(|| self.jit.home_slot(c)).flatten();
                let callee = match self.callee(c)? {
                    // spec 015 FR10: a function that the program declares under the name of a boxed version, say, is
                    // closed over as the interpreter does it.
                    Callee::Direct { decl, how, .. } | Callee::Absolute { decl, how, .. }
                        if !how.is_a_closures(&decl) || tells && home.is_none() =>
                    {
                        Callee::Interp(decl)
                    }
                    callee => callee,
                };
                if let (Callee::Direct { decl, .. } | Callee::Absolute { decl, .. }, Some(slot)) =
                    (&callee, home)
                {
                    let params = decl.params().len();
                    let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                    let args = self.spill(&vals);
                    let (h, d) = (self.handle(), self.named(c));
                    let [n, params] =
                        [ys.len(), params].map(|n| self.b.ins().iconst(types::I32, n as i64));
                    let slot = self.b.ins().iconst(types::I64, slot as i64);
                    let all = [h, d, args, n, params, slot];
                    return Ok(self.call_rt("slean_ir_rt_pap_at_home", &all).unwrap());
                }
                // spec 046 FR7: a closure capturing nothing of a function compiled here or
                // linked by symbol is one persistent object of the unit, allocated never.
                if ys.is_empty()
                    && let Callee::Direct { func, decl, .. } | Callee::Boxed { func, decl, .. } =
                        &callee
                {
                    let (func, arity) = (*func, decl.params().len());
                    // (no heartbeat: Lean's `lean_alloc_closure` counts none)
                    let id = self.jit.static_closure(func, arity)?;
                    return Ok(self.data_addr(id));
                }
                let (fptr, arity) = match &callee {
                    Callee::Direct { func, decl, .. } | Callee::Boxed { func, decl, .. } => {
                        let fr = self.func_ref(*func);
                        (self.b.ins().func_addr(types::I64, fr), decl.params().len())
                    }
                    Callee::Absolute {
                        addr,
                        decl,
                        slot,
                        direct,
                        ..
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
                if let Some(apply) = Runtime::apply(vals.len()) {
                    // spec 015 FR26: `lean_apply_<n>`, as the C backend calls it: the arguments in
                    // registers, no array spilled for `lean_apply_n` to unpack.
                    let mut args = vec![f];
                    args.extend(&vals);
                    let tys = vec![types::I64; args.len()];
                    return Ok(self.c_call(apply, &tys, types::I64, &args).unwrap());
                }
                let arr = self.spill(&vals);
                let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                self.c_call(
                    lean_apply_n,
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

    /// spec 015 FR38: the entry that is kept at `slot` ([`EntrySlot::key`], or [`EntrySlot::thorough`]'s address), or 0. Another thread may have compiled the function
    /// just now, and stored its entry last ([`publish`]): who gets that gets all that the code refers to, such as objects and the
    /// cells of the constants that it reads. x86-64 orders its loads by itself, any other processor only where it's asked to.
    fn entry_in(&mut self, slot: usize) -> ir::Value {
        let orders_itself = self.jit.m_ref().isa().name() == "x64";
        let at = self.b.ins().iconst(types::I64, slot as i64);
        match orders_itself {
            true => self.b.ins().load(types::I64, NOTRAP, at, 0),
            false => acquire_flag(&mut self.b, types::I64, at),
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
        let p = self.entry_in(s);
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
            .c_call(lean_alloc_object, &[types::I64], types::I64, &[szv])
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

    /// spec 015 FR11: what the verifier finds is known from Cranelift's other refusals: here a function that returns one of
    /// two words, and one that is there already.
    #[test]
    fn what_the_verifier_finds_is_known() {
        let mut flags = settings::builder();
        for (k, v) in cranelift_settings(false, true) {
            flags.set(k, v).unwrap();
        }
        let host = cranelift_native::builder().unwrap();
        let isa = host.finish(settings::Flags::new(flags)).unwrap();
        let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
        let mut define = |returned: usize| {
            let mut ctx = module.make_context();
            let words = [AbiParam::new(types::I64); 2];
            ctx.func.signature.returns.extend(words);
            let id = module.declare_function("two", Linkage::Export, &ctx.func.signature);
            let mut fctx = FunctionBuilderContext::new();
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.switch_to_block(entry);
            b.seal_block(entry);
            let values: Vec<_> = (0..returned)
                .map(|i| b.ins().iconst(types::I64, i as i64))
                .collect();
            b.ins().return_(&values);
            b.finalize(module.target_config());
            module.define_function(id.unwrap(), &mut ctx)
        };
        assert!(of_the_verifier(&define(1).unwrap_err()));
        define(2).unwrap();
        assert!(!of_the_verifier(&define(2).unwrap_err()));
    }

    /// spec 035 FR42: an object is for the platform that's named, in its format, by a build of slean that knows its processor, and
    /// one that doesn't says so.
    #[test]
    fn object_code_is_for_the_target_that_is_named() {
        use cranelift_object::object::BinaryFormat;
        let format = |target: &str| {
            let isa = super::isa_for(Some(target), true, false)?;
            let object = cranelift_object::ObjectBuilder::new(
                isa,
                "m",
                cranelift_module::default_libcall_names(),
            );
            let object = cranelift_object::ObjectModule::new(object.map_err(|e| e.to_string())?);
            Ok::<_, String>(object.finish().object.format())
        };
        let known = |target: &str, is: BinaryFormat| match format(target) {
            Ok(format) => assert_eq!(format, is, "{target}"),
            // (this build of slean knows this machine's processor alone, and says so)
            Err(why) => {
                assert!(
                    !cfg!(feature = "every-platform") && why.contains(target),
                    "{why}"
                );
                assert!(!target.starts_with(std::env::consts::ARCH), "{why}");
            }
        };
        for arch in ["x86_64", "aarch64"] {
            known(&format!("{arch}-unknown-linux-gnu"), BinaryFormat::Elf);
            known(&format!("{arch}-apple-darwin"), BinaryFormat::MachO);
        }
        known("x86_64-pc-windows-gnu", BinaryFormat::Coff);
    }

    /// spec 015 FR113: a function says where it begins in an object for x86-64's Linux and Windows, and nowhere else.
    #[test]
    fn a_function_has_a_place_of_its_own_where_its_said() {
        let matter = |target: &str, pic| {
            let isa = super::isa_for(Some(target), pic, false).ok()?;
            Some(super::places::matter(&*isa))
        };
        for (target, says) in [
            ("x86_64-unknown-linux-gnu", true),
            ("x86_64-pc-windows-gnu", true),
            ("x86_64-apple-darwin", false),
            ("aarch64-unknown-linux-gnu", false),
            ("aarch64-apple-darwin", false),
        ] {
            // (this build of slean may know this machine's processor alone)
            let of = matter(target, true);
            assert!(of.is_none_or(|matters| matters == says), "{target}");
            assert!(of.is_some() || !target.starts_with(std::env::consts::ARCH));
            assert_ne!(matter(target, false), Some(true), "{target}");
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
                slean_base::thread::spawn(move || {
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

    /// spec 015 FR38: on a processor that doesn't order its loads by itself, code reads each entry slot with an acquire load: to call a
    /// function compiled before, one of the same batch and one that's interpreted still, for a closure, and to go on in the thorough
    /// code of the function itself.
    #[test]
    fn entries_are_read_with_acquire_loads_on_arm64() {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let name = |f: &str| Name::from_dotted(&format!("entrySlotTest.arm64.{f}"));
        let decl = |f: &str| function(&format!("entrySlotTest.arm64.{f}"), &[]);
        let mut calls = (*decl("calls")).clone();
        let Decl::Fdecl { body, info, .. } = &mut calls else {
            unreachable!()
        };
        let one = || vec![Arg::Var(1)];
        let reads = [
            Expr::Fap(name("before"), one()),
            Expr::Fap(name("beside"), one()),
            Expr::Fap(name("interpreted"), one()),
            Expr::Pap(name("before"), Vec::new()),
        ];
        let set = |(i, e)| Instr::Vdecl(i as u32 + 2, IrType::Object, e);
        body.instrs = reads.into_iter().enumerate().map(set).collect();
        body.term = Terminal::Ret(Arg::Var(5));
        info.max_var = 5;
        let decls = [
            Arc::new(calls),
            decl("before"),
            decl("beside"),
            decl("interpreted"),
        ];
        for target in ["aarch64-apple-darwin", "aarch64-unknown-linux-gnu"] {
            let env = environment(&decls.iter().collect::<Vec<_>>(), &mut FxMap::default());
            let before = env.given(&name("before")).unwrap();
            let entry = crate::code::JitCode {
                unboxed: 0x1000,
                boxed: None,
                tells: false,
                slot: 0,
            };
            before.jit.set(Some(entry)).unwrap();
            let isa = isa_for(Some(target), false, true).unwrap();
            let mut jit = Jit::on(isa, env.clone(), env, true).unwrap();
            let batch = [name("calls"), name("beside")];
            let of = jit.compile_unregistered(&batch).unwrap();
            let (from, to) = (of[0].1, of[1].1);
            assert!(from < to && to - from < 1 << 16, "{from:x} {to:x}");
            // SAFETY: the code of `calls`, which that of `beside` follows; nothing changes it.
            let words = unsafe { std::slice::from_raw_parts(from as *const u32, (to - from) / 4) };
            // `ldar x…, [x…]`
            let acquires = words.iter().filter(|w| **w & 0xffff_fc00 == 0xc8df_fc00);
            assert_eq!(acquires.count(), 5, "{target}: {words:x?}");
        }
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

    /// What the test `name` of this module gives in a process of its own, where slean looks at its own steps: whether it's right, and what it says.
    /// (The switch is read once.) `None`: that's this process.
    fn rechecked(name: &str) -> Option<(bool, String)> {
        if std::env::var_os("SLEAN_DEBUG").is_some() {
            return None;
        }
        let mut own = std::process::Command::new(std::env::current_exe().unwrap());
        let own = own.args(["--exact", "--nocapture"]);
        let own = own.arg(format!("jit::entry_slot_tests::{name}"));
        let out = own.env("SLEAN_DEBUG", "recheck").output();
        let out = out.expect("it runs");
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        Some((out.status.success(), said))
    }

    /// What a closure over a function gives for 7 that's made while others can call the function's compiled code and its [`Code::jit`] doesn't say
    /// yet that there is any. The function gives back what it gets. `before`: what's done to its slot before the closure runs.
    fn of_a_closure_made_early(before: impl FnOnce(&EntrySlot)) -> usize {
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(&stock)).expect("its runtime");
        /// What's the function's compiled code here.
        extern "C" fn native(x: abi::Obj) -> abi::Obj {
            x
        }
        let d = function("entrySlotTest.same", &[]);
        let env = environment(&[&d], &mut FxMap::default());
        let code = env.given(d.name()).unwrap();
        let jit = Jit::new(env.clone(), env.clone()).unwrap();
        let slot = publish(&jit, &code, native as *const () as usize).expect("its slot");
        assert!(code.jit.get().is_none(), "nobody has said so yet");
        let of = interp::with_interpreter(env, None, |_| {
            // SAFETY: the function takes and gives an object.
            let c = unsafe { interp::home::closure(slot.key(), 1, &[]) };
            let c = c.expect("there is an entry");
            before(slot);
            // SAFETY: a new closure that lacks one argument.
            unsafe { abi::lean_apply_n(c, 1, [abi::lean_box(7)].as_mut_ptr()) }
        });
        abi::lean_unbox(of)
    }

    /// spec 015 FR9: whoever compiles a function has others call its entry first and says then in the function's code that there is one. A closure that
    /// somebody makes in between goes to the same function, and `SLEAN_DEBUG=recheck` has nothing against it.
    #[test]
    fn a_closure_made_before_its_functions_code_says_that_its_compiled_is_right() {
        const NAME: &str =
            "a_closure_made_before_its_functions_code_says_that_its_compiled_is_right";
        match rechecked(NAME) {
            Some((is_right, said)) => assert!(is_right, "{said}"),
            None => assert_eq!(of_a_closure_made_early(|_| ()), 7),
        }
    }

    /// The same: it has against one that goes where no code is.
    #[test]
    fn a_closure_that_goes_where_no_code_is_is_stopped() {
        match rechecked("a_closure_that_goes_where_no_code_is_is_stopped") {
            Some((is_right, said)) => {
                assert!(!is_right && said.contains("would go straight"), "{said}");
            }
            None => {
                let gone = |slot: &EntrySlot| slot.addr.store(0, Ordering::Release);
                of_a_closure_made_early(gone);
            }
        }
    }

    /// spec 015 FR12: code compiled quickly counts its runs up to the [`tier2_runs`]th, and no further. From then on it looks at each
    /// run whether the function's thorough code is there, and goes on in that: here nobody compiles it, and it comes later, as from
    /// another thread.
    #[test]
    fn quick_code_goes_on_in_the_thorough_code_whoever_compiled_it() {
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(&stock)).expect("its runtime");
        extern "C" fn thorough(_: abi::Obj) -> abi::Obj {
            abi::lean_box(5)
        }
        let decl = function("entrySlotTest.goesOn", &[]);
        let env = environment(&[&decl], &mut FxMap::default());
        let mut jit = Jit::new_tier(env.clone(), env.clone(), true).unwrap();
        let of = jit.compile_unregistered(&[decl.name().clone()]).unwrap();
        // SAFETY: the function's code, which takes an object and returns it.
        let quick: extern "C" fn(abi::Obj) -> abi::Obj = unsafe { std::mem::transmute(of[0].1) };
        let runs = |n: u32| (0..n).all(|_| quick(abi::lean_box(3)) == abi::lean_box(3));
        let count = || jit.counter.unwrap().load(Ordering::Relaxed);
        assert!(runs(1000));
        assert_eq!(count(), 1000);
        assert!(runs(tier2_runs() + 1000));
        assert_eq!(count(), tier2_runs());
        let slot = entry_slot(
            &env.given(decl.name()).unwrap(),
            &held(&env),
            &mut Default::default(),
        );
        slot.unwrap()
            .thorough
            .store(thorough as *const () as usize, Ordering::Release);
        assert_eq!(quick(abi::lean_box(3)), abi::lean_box(5));
        assert_eq!(count(), tier2_runs());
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
            jit.inline_rc = !quick || size <= RC_INLINE_MAX;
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
pub(crate) mod test_env {
    use super::*;
    use crate::code::Code;

    /// An environment holding a few declarations, nothing else: what the JIT's tests compile.
    /// Each declaration's code is made once, so what the JIT records on it is there for the test.
    pub(crate) struct Decls {
        decls: FxMap<Name, Arc<Decl>>,
        codes: slean_base::sync::Mutex<FxMap<FnId, Arc<Code>>>,
        /// Whether they are of a library stock Lean's process has the native code of.
        linked: bool,
        /// Its number, no other environment's.
        number: usize,
        /// Whether it waits for every name ([`Env::waits_for`]).
        waits: bool,
        /// The world of their module.
        world: crate::code::World,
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
                world: crate::code::HERE,
            }
        }

        /// Declarations of a module whose IR stock Lean interprets.
        pub(super) fn interpreted(decls: FxMap<Name, Arc<Decl>>) -> Self {
            Self::of(decls, Default::default(), false)
        }

        /// Declarations whose externs are the C functions of stock Lean's process that they name.
        pub(crate) fn interpreted_in_lean(decls: FxMap<Name, Arc<Decl>>) -> Self {
            Self::of(decls, Default::default(), true)
        }

        /// These declarations with the codes `codes`.
        pub(super) fn sharing(self, codes: FxMap<FnId, Arc<Code>>) -> Self {
            Self::of(self.decls, codes, self.linked)
        }

        /// These declarations as those of a module that's imported.
        pub(crate) fn imported(self) -> Self {
            let world = crate::code::HERE + 1;
            Decls { world, ..self }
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
            let d = self.decls.get(name_of(f))?;
            let mut codes = self.codes.lock().unwrap();
            let compiled = || {
                let mut code = crate::code::compile(d).unwrap();
                code.world = self.world;
                Arc::new(code)
            };
            Some(codes.entry(f).or_insert_with(compiled).clone())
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
mod judge_tests {
    use super::test_env::Decls;
    use super::*;

    /// spec 048 FR9: a constant that code compiled just in time reads is an object of the interpreter's, counted like
    /// any other. So the check says no to a pass that leaves out what counts it, as one may in an executable.
    #[test]
    fn a_constants_counts_are_checked_just_in_time() {
        let decl = |f: &str, params, instrs, ret| {
            let term = Terminal::Ret(ret);
            Arc::new(Decl::Fdecl {
                name: Name::from_dotted(f),
                params,
                ty: IrType::Object,
                body: FnBody { instrs, term },
                info: Default::default(),
            })
        };
        let set = |x, e| Instr::Vdecl(x, IrType::Object, e);
        let pair = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let made = set(1, Expr::Ctor(pair, vec![Arg::Erased; 2]));
        let k = decl("T.k", vec![], vec![made], Arg::Var(1));
        let one = Param {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        };
        // T.f (x_1 : Object) := let x_2 := T.k; …
        let f = |then: Vec<Instr>, ret| {
            let read = set(2, Expr::Fap(k.name().clone(), vec![]));
            decl("T.f", vec![one.clone()], [vec![read], then].concat(), ret)
        };
        let (x, n, check, persistent) = (2, 1, true, true);
        let inc = || Instr::Inc {
            x,
            n,
            check,
            persistent,
        };
        let dec = || Instr::Dec {
            x,
            n,
            check,
            persistent,
        };
        let was = f(vec![inc()], Arg::Var(2));
        let decls = [k.clone(), was.clone()].map(|d| (d.name().clone(), d));
        let env = Arc::new(Decls::interpreted(decls.into_iter().collect()));
        let jit = Jit::new_tier(env.clone(), env.clone(), false).unwrap();
        let given = Judged::given(&*env, was.name()).unwrap();
        let taken = |then, ret| {
            let new = f(then, ret);
            jit.judge(&given, new, Default::default()).is_some()
        };
        let field = || set(3, Expr::Proj(0, 2));
        assert!(taken(vec![inc()], Arg::Var(2)));
        assert!(taken(vec![inc(), dec()], Arg::Var(1)));
        assert!(!taken(vec![], Arg::Var(2)), "given away, not counted");
        assert!(!taken(vec![dec()], Arg::Var(1)), "released, not counted");
        assert!(!taken(vec![field()], Arg::Var(3)), "its field given away");
    }
}

#[cfg(test)]
mod all_inlined_tests {
    use super::test_env::Decls;
    use super::*;

    const WORD: IrType = IrType::UInt64;

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: WORD,
        }
    }

    /// `let x := f ys`.
    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        Instr::Vdecl(x, WORD, Expr::Fap(Name::from_dotted(f), ys))
    }

    /// The function `f` of `x_1`, a word, that gives `x_ret` behind `instrs`.
    fn function(f: &str, instrs: Vec<Instr>, ret: VarId) -> Arc<Decl> {
        Arc::new(Decl::Fdecl {
            name: Name::from_dotted(f),
            params: vec![param(1)],
            ty: WORD,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(ret)),
            },
            info: DeclInfo {
                max_var: 99,
                ..Default::default()
            },
        })
    }

    /// What each of `funcs` calls when they are compiled together, in their order.
    fn calls(funcs: &[Arc<Decl>]) -> Vec<Vec<String>> {
        calls_with(funcs, funcs.len())
    }

    /// [`calls`], where those behind the first `its_own` are there for these to call.
    fn calls_with(funcs: &[Arc<Decl>], its_own: usize) -> Vec<Vec<String>> {
        let decls = funcs.iter().map(|d| (d.name().clone(), d.clone()));
        let mut decls: FxMap<Name, Arc<Decl>> = decls.collect();
        // (the library's own, whose machine code is ours)
        let words = ["UInt64.add", "UInt64.mul"].map(|f| {
            let c = format!("lean_{}", f.to_lowercase().replace('.', "_"));
            let ext = vec![ExternEntry::Standard(Name::from_dotted("c"), c)];
            Decl::Extern {
                name: Name::from_dotted(f),
                params: vec![param(1), param(2)],
                ty: WORD,
                ext,
            }
        });
        decls.extend(words.map(|d| (d.name().clone(), Arc::new(d))));
        let env = Arc::new(Decls::new(decls));
        let mut jit = Jit::new_tier(env.clone(), env.clone(), false).unwrap();
        let of = |d: &Arc<Decl>| Judged::given(&*env, d.name()).unwrap();
        let given: Vec<Judged> = funcs.iter().map(of).collect();
        for d in &given {
            jit.declare_defined(d.decl(), Linkage::Local).unwrap();
        }
        let all = jit.all_inlined(&given, its_own);
        let called = |(d, _): &(Judged, _)| {
            let calls = inline::calls_of(d.decl());
            calls.iter().map(Name::to_string).collect()
        };
        all.iter().map(called).collect()
    }

    /// spec 015 FR23: a function whose callees call others in turn calls none of them, in whichever order the module has them. (Each
    /// had one level of it, so the third function of a chain stayed a call: a program's `rnd`, which only calls `mix`, in a loop's body.)
    #[test]
    fn the_innermost_calls_come_first() {
        let twice = function("M.twice", vec![call(2, "UInt64.add", &[1, 1])], 2);
        let four = function(
            "M.four",
            vec![call(2, "M.twice", &[1]), call(3, "M.twice", &[2])],
            3,
        );
        let more = function(
            "M.more",
            vec![call(2, "M.four", &[1]), call(3, "UInt64.mul", &[2, 1])],
            3,
        );
        let most = function(
            "M.most",
            vec![call(2, "M.more", &[1]), call(3, "M.four", &[2])],
            3,
        );
        let add = |n: usize| vec!["UInt64.add".to_string(); n];
        let mul = || vec!["UInt64.mul".to_string()];
        let expected = [
            add(1),
            add(2),
            [add(2), mul()].concat(),
            [add(2), mul(), add(2)].concat(),
        ];
        let funcs = [twice, four, more, most];
        assert_eq!(calls(&funcs), expected);
        let turned = |mut v: Vec<Vec<String>>| {
            v.reverse();
            v
        };
        let mut backwards = funcs;
        backwards.reverse();
        assert_eq!(turned(calls(&backwards)), expected);
    }

    /// A callee that's too large with others' code in it, or calls itself by that, is put in place as it was.
    #[test]
    fn what_grew_too_large_or_goes_in_a_ring_is_put_in_place_as_it_was() {
        let ten_times = |f: &str, g: &str, ys: fn(VarId) -> Vec<VarId>| {
            let instrs = (1..=10).map(|x| call(x + 1, g, &ys(x)));
            function(f, instrs.collect(), 11)
        };
        let ten = ten_times("M.ten", "UInt64.add", |x| vec![x, 1]);
        let hundred = ten_times("M.hundred", "M.ten", |x| vec![x]);
        let first = |f: &str, g: &str| {
            function(f, vec![call(2, g, &[1]), call(3, "UInt64.mul", &[2, 1])], 3)
        };
        let top = first("M.top", "M.hundred");
        let all = calls(&[ten, hundred, top]);
        assert_eq!(all[1], vec!["UInt64.add"; 100]);
        assert_eq!(all[2], [vec!["M.ten"; 10], vec!["UInt64.mul"]].concat());
        // two functions that call each other: each has the other's code, once
        let ring = calls(&[first("M.a", "M.b"), first("M.b", "M.a")]);
        assert_eq!(ring[0], ["M.a", "UInt64.mul", "UInt64.mul"]);
        assert_eq!(ring[1], ["M.b", "UInt64.mul", "UInt64.mul"]);
    }

    /// One that only calls another function, as a boxed version does, has that one's code if it's small, and else calls it.
    #[test]
    fn what_only_calls_another_function_has_no_large_ones_code() {
        let adds = |f: &str, n: u32| {
            let instrs = (1..=n).map(|x| call(x + 1, "UInt64.add", &[x, 1]));
            function(f, instrs.collect(), n + 1)
        };
        let boxed = |f: &str, of: &str| {
            let Decl::Fdecl { name, info, .. } = &*function(f, vec![], 1) else {
                unreachable!()
            };
            let param = Param {
                ty: IrType::Object,
                ..param(1)
            };
            let instrs = vec![
                Instr::Vdecl(2, WORD, Expr::Unbox(1)),
                Instr::Dec {
                    x: 1,
                    n: 1,
                    check: true,
                    persistent: false,
                },
                call(3, of, &[2]),
                Instr::Vdecl(4, IrType::Object, Expr::Box(WORD, 3)),
            ];
            Arc::new(Decl::Fdecl {
                name: name.clone(),
                params: vec![param],
                ty: IrType::Object,
                body: FnBody {
                    instrs,
                    term: Terminal::Ret(Arg::Var(4)),
                },
                info: info.clone(),
            })
        };
        let small = inline::SMALL_CALLEE as u32 - 1;
        let all = calls(&[
            adds("M.small", small),
            adds("M.large", small + 1),
            boxed("M.small._boxed", "M.small"),
            boxed("M.large._boxed", "M.large"),
            function(
                "M.does",
                vec![
                    call(2, "M.large", &[1]),
                    call(3, "UInt64.mul", &[2, 1]),
                    call(4, "UInt64.mul", &[3, 1]),
                ],
                4,
            ),
        ]);
        assert_eq!(all[2], vec!["UInt64.add"; small as usize]);
        assert_eq!(all[3], ["M.large"]);
        assert!(!all[4].contains(&"M.large".to_string()));
    }

    /// A function that the checks refuse with its larger callees in it has the small ones' code all the same.
    #[test]
    fn what_is_refused_with_larger_callees_has_the_small_ones() {
        let twice = function("M.twice", vec![call(2, "UInt64.add", &[1, 1])], 2);
        // (it releases an object that it only borrows: the check of ownership says no to it, and so to whoever has its code)
        let mut instrs: Vec<Instr> = (2..=30)
            .map(|x| call(x + 1, "UInt64.mul", &[x, x]))
            .collect();
        instrs.push(Instr::Dec {
            x: 1,
            n: 1,
            check: true,
            persistent: false,
        });
        let Decl::Fdecl { name, info, .. } = &*function("M.wrong", vec![], 1) else {
            unreachable!()
        };
        let object = |borrow| Param {
            borrow,
            ty: IrType::Object,
            ..param(1)
        };
        let of = |name: &Name, params: Vec<Param>, instrs: Vec<Instr>, ret: VarId| {
            Arc::new(Decl::Fdecl {
                name: name.clone(),
                params,
                ty: WORD,
                body: FnBody {
                    instrs,
                    term: Terminal::Ret(Arg::Var(ret)),
                },
                info: info.clone(),
            })
        };
        let wrong = of(name, vec![object(true), param(2)], instrs, 31);
        let does = vec![call(3, "M.twice", &[2]), call(4, "M.wrong", &[1, 3])];
        let both = of(
            &Name::from_dotted("M.both"),
            vec![object(true), param(2)],
            does,
            4,
        );
        let all = calls(&[twice, wrong, both]);
        assert_eq!(all[2], ["UInt64.add", "M.wrong"]);
    }

    /// Larger callees have a budget of their own: however many a function calls, its small ones go in.
    #[test]
    fn larger_callees_keep_no_small_one_out() {
        let instrs = (1..=40).map(|x| call(x + 1, "UInt64.mul", &[x, 1]));
        let large = function("M.large", instrs.collect(), 41);
        let small = function("M.small", vec![call(2, "UInt64.add", &[1, 1])], 2);
        let mut instrs: Vec<Instr> = (1..=20).map(|x| call(x + 1, "M.large", &[x])).collect();
        instrs.extend((21..=40).map(|x| call(x + 1, "M.small", &[x])));
        let most = function("M.most", instrs, 41);
        let all = calls(&[large, small, most]);
        let of = |f: &str| all[2].iter().filter(|g| *g == f).count();
        assert_eq!((of("M.small"), of("UInt64.add")), (0, 20));
        // (of the 20 larger ones 9 go in, of 41 each)
        assert_eq!((of("M.large"), of("UInt64.mul")), (11, 9 * 40));
    }

    /// spec 015 FR23: of an import's functions a function gets what the code in it still calls, too, by further steps, on one budget; but none that calls it in turn, which would have another code by then than the
    /// proof says.
    #[test]
    fn what_an_imports_code_calls_goes_in_by_further_steps() {
        // `f` calls `g`, and multiplies `n` times
        let of = |f: &str, g: &str, n: u32| {
            let muls = (2..2 + n).map(|x| call(x + 1, "UInt64.mul", &[x, 1]));
            // (that one takes two)
            let given = if g == "UInt64.add" { &[1, 1][..] } else { &[1] };
            let instrs = std::iter::once(call(2, g, given)).chain(muls);
            function(f, instrs.collect(), 2 + n)
        };
        let with = |f: &str, n: usize| {
            let muls = vec!["UInt64.mul".to_string(); n];
            [vec![f.to_string()], muls].concat()
        };
        // (two of these are too much for one place, so each goes in as it was, and the steps bring them one by one)
        let chain = [
            of("M.f", "N.a", 1),
            of("N.a", "N.b", 31),
            of("N.b", "N.c", 31),
            of("N.c", "N.d", 31),
            of("N.d", "N.e", 31),
            of("N.e", "UInt64.add", 31),
        ];
        assert_eq!(calls(&chain)[0], with("N.b", 1 + 31));
        assert_eq!(calls_with(&chain, 1)[0], with("N.d", 1 + 3 * 31));
        // (the module's own come by the first step alone)
        let its_own = calls_with(&chain, 3);
        assert_eq!(its_own[0], with("N.b", 1 + 31));
        assert_eq!(its_own[2], with("UInt64.add", 4 * 31));
        // a ring: the first step has what the other one is by then, and no further one goes round
        let ring = [
            of("M.f", "N.a", 1),
            of("N.a", "N.b", 1),
            of("N.b", "N.a", 1),
        ];
        let (once, further) = (calls(&ring), calls_with(&ring, 1));
        assert_eq!(further[1..], once[1..]);
        assert_eq!((&once[0], &further[0]), (&with("N.b", 2), &with("N.b", 4)));
        // ten calls of one with 42 instructions, which calls such a one: nine fit, whichever step they come by
        let instrs = (1..=10).map(|x| call(x + 1, "N.large", &[x]));
        let most = function("M.most", instrs.collect(), 11);
        let large = [of("N.large", "N.more", 40), of("N.more", "UInt64.add", 40)];
        let all = calls_with(&[vec![most], large.to_vec()].concat(), 1);
        let count = |f: &str| all[0].iter().filter(|g| *g == f).count();
        let muls = count("UInt64.mul");
        assert_eq!((count("N.large"), count("N.more"), muls), (1, 9, 9 * 40));
    }

    /// Each step puts in the code that the functions have by then, as the proof has it. Of three in a ring the third comes first, when the
    /// first has no other's code yet. That makes it too large to be put in the place of a call, so it's changed in the last step alone,
    /// and has there what the first one has become.
    #[test]
    fn a_function_in_a_ring_gets_the_code_that_the_others_have_by_the_last_step() {
        // `f` calls `g`, and multiplies `n` times
        let of = |f: &str, g: &str, n: u32| {
            let muls = (2..2 + n).map(|x| call(x + 1, "UInt64.mul", &[x, 1]));
            let instrs = std::iter::once(call(2, g, &[1])).chain(muls);
            function(f, instrs.collect(), 2 + n)
        };
        let all = calls(&[
            of("M.first", "M.second", 2),
            of("M.second", "M.third", 4),
            of("M.third", "M.first", 58),
        ]);
        let with = |f: &str, n: usize| {
            let muls = vec!["UInt64.mul".to_string(); n];
            [vec![f.to_string()], muls].concat()
        };
        assert_eq!(all[0], with("M.third", 2 + 4));
        // (the third one's as it was: that is not changed before the last step)
        assert_eq!(all[1], with("M.first", 4 + 58));
        assert_eq!(all[2], with("M.third", 58 + 2 + 4));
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
                let adds = c_fn(&*jit.env, &f).is_some();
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

    /// spec 015 FR121: the interpreter calls a C function of `lean.h` on the values of its slots only where compiled code would call it (FR79),
    /// with the arguments that the C function has, in its order; one of other types than the C function's never.
    #[test]
    fn a_c_function_is_called_on_values_only_where_stock_lean_links_it() {
        use crate::c_fn::{CFn, Word, WordOp};
        let [difference, less] =
            [WordOp::Sub, WordOp::DecLt].map(|op| CFn::Word(Word::U64, op).symbol());
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let types = |of: &[IrType]| {
            let params = of.iter().enumerate();
            params
                .map(|(i, t)| p(i as u32 + 1, t.clone()))
                .collect::<Vec<_>>()
        };
        let (o, w, erased) = (IrType::Object, IrType::UInt64, IrType::Erased);
        // (the declaration's types, its C function, what it gives of 7 and 3, whatever stands for the erased ones)
        for (params, ret, sym, gives) in [
            (
                types(&[w.clone(), w.clone()]),
                w.clone(),
                difference.as_str(),
                Some(4),
            ),
            (
                types(&[erased.clone(), w.clone(), erased.clone(), w.clone()]),
                w.clone(),
                difference.as_str(),
                Some(4),
            ),
            (
                types(&[w.clone(), w.clone()]),
                IrType::UInt8,
                less.as_str(),
                Some(0),
            ),
            (
                types(&[w.clone(), o.clone()]),
                w.clone(),
                difference.as_str(),
                None,
            ),
            (types(&[w.clone()]), w.clone(), difference.as_str(), None),
            (
                types(&[w.clone(), w.clone()]),
                o.clone(),
                difference.as_str(),
                None,
            ),
            (
                types(&[w.clone(), w.clone()]),
                w.clone(),
                "extern_test_add_small",
                None,
            ),
        ] {
            let decls = || extern_and_boxed("Own.w", sym, params.clone(), ret.clone()).into_iter();
            let on = |env: Decls| {
                let code = env.code(intern(&Name::from_dotted("Own.w"))).unwrap();
                let found = native::of(&env, &code, None, "test").on_values;
                let numbers: Vec<u64> = match params.len() {
                    4 => vec![99, 7, 99, 3],
                    _ => vec![7, 3],
                };
                // SAFETY: a function on numbers alone.
                found.then(|| unsafe { code.on_values.as_ref().unwrap().call(|i| numbers[i]) })
            };
            assert_eq!(on(Decls::new(decls().collect())), gives, "{sym} {params:?}");
            assert_eq!(on(Decls::interpreted(decls().collect())), None, "{sym}");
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

    /// spec 015 FR122: `Int.toNat` is instructions where it's the library's, which only looks at its number. A module's own function
    /// of that name (a file with `prelude` may declare one) is what it says it is.
    #[test]
    fn a_modules_own_to_nat_is_no_instructions() {
        let f = Name::from_dotted("Int.toNat");
        let has_instructions = |env: fn(FxMap<Name, Arc<Decl>>) -> Decls, borrow| {
            let ty = IrType::TObject;
            let d = Decl::Fdecl {
                name: f.clone(),
                params: vec![Param {
                    borrow,
                    ..p(1, ty.clone())
                }],
                ty,
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Ret(Arg::Var(1)),
                },
                info: Default::default(),
            };
            let env = Arc::new(env(FxMap::from_iter([(f.clone(), Arc::new(d))])));
            let mut jit = Jit::new_tier(env.clone(), env, false).unwrap();
            matches!(
                jit.callee(&f, intern(&f)),
                Ok(Callee::Inline {
                    f: CFn::Int(crate::c_fn::IntOp::ToNat),
                    ..
                })
            )
        };
        assert!(has_instructions(Decls::new, true));
        assert!(!has_instructions(Decls::new, false));
        assert!(!has_instructions(Decls::interpreted, true));
    }
}

#[cfg(test)]
mod scoped_root_tests {
    use super::test_env::Decls;
    use super::*;
    use crate::code::compile_in;
    use crate::name::Owner;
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
        let hot = |names| {
            let code = compile_in(names, &decl).unwrap();
            compile_hot(env.clone(), &code, &|_| None);
            code.jit.get().cloned().flatten().is_some()
        };
        let others = || env.code(intern(&name)).unwrap().jit.get().is_some();
        let module = Owner::Module(intern(&Name::from_dotted("ScopedRoot")));
        assert!(!hot(Some(module)) && !others());
        // (the environment's own function of that name is compiled)
        hot(None);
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

    /// The unboxed entry of `name`, compiled again thoroughly from `decls`, as what has become hot is.
    fn compiled_thoroughly(decls: &FxMap<Name, Arc<Decl>>, name: &str) -> usize {
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls.clone()));
        let name = Name::from_dotted(name);
        let size = ir_size(match &*decls[&name] {
            Decl::Fdecl { body, .. } => body,
            Decl::Extern { .. } => unreachable!(),
        });
        let (jit, all) = compile_batch(&env, std::slice::from_ref(&name), size, false).unwrap();
        assert!(jit.inline_rc, "{size} instructions");
        keep(jit);
        all.iter().find(|(f, _)| *f == name).expect("compiled").1
    }

    /// The unboxed entry of `name`, compiled just in time from `decls`.
    fn compiled(decls: &FxMap<Name, Arc<Decl>>, name: &str) -> usize {
        let env: Arc<dyn JitEnv> = Arc::new(Decls::new(decls.clone()));
        let code = env.code(intern(&Name::from_dotted(name))).unwrap();
        compile_hot(env, &code, &|_| None);
        code.jit.get().cloned().flatten().expect("compiled").unboxed
    }

    /// spec 015 FR102: `inc[n] x` in compiled code counts as `lean_inc_ref_n` does: `n` more, or, where that is more than
    /// the count can say, one that nothing changes any more. In steps, for `n` past `LEAN_RC_INC_MAX`, by the helper
    /// that large batches call which are compiled quickly, and by the instructions of small ones and of those that are compiled again thoroughly (FR11).
    #[test]
    fn an_inc_never_takes_a_count_round_to_a_live_one() {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let max = abi::LEAN_RC_INC_MAX as u32;
        // (in one step, the last one would take the greatest count to one of many threads)
        for n in [1, max, max + 1, 3 * max + 5, (1 << 28) + 2] {
            for (instructions, compiled) in [
                (0, compiled as fn(&_, &_) -> _),
                (100, compiled),
                (100, compiled_thoroughly),
            ] {
                // T.inc (x_1) := let x_2 := 7; let x_3 := 7; …; inc[n] x_1; ret x_1
                let (name, seven) = fdecl("T.inc", vec![p(1, IrType::Object)], Expr::Unbox(1));
                let Decl::Fdecl { params, info, .. } = (*seven).clone() else {
                    unreachable!()
                };
                let seven = Expr::Lit(LitVal::Num(Nat::Small(7)), LitObj::default());
                let each = |x: VarId| Instr::Vdecl(x + 2, IrType::Tagged, seven.clone());
                let mut instrs: Vec<Instr> = (0..instructions).map(each).collect();
                instrs.push(Instr::Inc {
                    x: 1,
                    n,
                    check: true,
                    persistent: false,
                });
                let decl = Decl::Fdecl {
                    name: name.clone(),
                    params,
                    ty: IrType::Object,
                    body: FnBody {
                        instrs,
                        term: Terminal::Ret(Arg::Var(1)),
                    },
                    info: DeclInfo {
                        max_var: instructions + 1,
                        ..info
                    },
                };
                let decls = [(name, Arc::new(decl))].into_iter().collect();
                let inc = compiled(&decls, "T.inc");
                // SAFETY: the compiled function has this signature.
                let inc: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(inc) };
                let after = |rc: i32| {
                    // SAFETY: a live object of this test's alone, whose count is what the test says.
                    unsafe {
                        let o = abi::lean_alloc_ctor(0, 1, 0);
                        abi::lean_ctor_set(o, 0, abi::lean_box(0));
                        (*o).m_rc = rc;
                        assert_eq!(inc(o), o);
                        std::mem::replace(&mut (*o).m_rc, 1)
                    }
                };
                let by = i32::try_from(n).unwrap();
                let stays = |rc: i32| rc <= abi::LEAN_RC_STICKY;
                // One thread's: `n` more, up to the greatest count there is.
                assert_eq!(after(1), 1 + by);
                assert_eq!(after(i32::MAX - by), i32::MAX);
                for rc in [i32::MAX - by + 1, i32::MAX] {
                    assert!(stays(after(rc)), "{rc} and {n}: {}", after(rc));
                }
                // Many threads', which counts down, and one that nothing changes: a persistent object's, a stuck one's.
                assert_eq!(after(-1), -1 - by);
                assert!(stays(after(abi::LEAN_RC_STICKY + 1)));
                for rc in [0, abi::LEAN_RC_STICKY, i32::MIN] {
                    assert_eq!(after(rc), rc);
                }
            }
        }
    }

    /// spec 015 FR116: two alternatives of a `case` that are the same code share a block (spec 046 FR12), but not where one of them knows that
    /// nothing else holds an array and the other one has to ask: `case isShared x_1 of false => x_1.uset x_2 x_3 | true => x_1.uset x_2 x_3`.
    #[test]
    fn an_alternative_that_has_to_ask_shares_no_block_with_one_that_does_not() {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let uset = Name::from_dotted("T.uset");
        let three = || {
            vec![
                p(1, IrType::Object),
                p(2, IrType::USize),
                p(3, IrType::Object),
            ]
        };
        let ext = Decl::Extern {
            name: uset.clone(),
            params: three(),
            ty: IrType::Object,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("c"),
                "lean_array_uset".into(),
            )],
        };
        let alt = |cidx: u32, x: VarId| {
            let args = vec![Arg::Var(1), Arg::Var(2), Arg::Var(3)];
            let set = Instr::Vdecl(x, IrType::Object, Expr::Fap(uset.clone(), args));
            let body = FnBody {
                instrs: vec![set],
                term: Terminal::Ret(Arg::Var(x)),
            };
            let c = CtorInfo {
                name: Name::from_dotted(["Bool.false", "Bool.true"][cidx as usize]),
                cidx,
                size: 0,
                usize: 0,
                ssize: 0,
            };
            Alt::Ctor(c, body)
        };
        let f = Decl::Fdecl {
            name: Name::from_dotted("T.f"),
            params: three(),
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(4, IrType::UInt8, Expr::IsShared(1))],
                term: Terminal::Case {
                    tid: Name::from_dotted("UInt8").into(),
                    x: 4,
                    x_ty: IrType::UInt8,
                    alts: vec![alt(0, 5), alt(1, 6)],
                },
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: 6,
            },
        };
        let mut decls = FxMap::default();
        decls.insert(uset.clone(), Arc::new(ext));
        decls.insert(f.name().clone(), Arc::new(f));
        let set = compiled(&decls, "T.f");
        // SAFETY: the compiled function has this signature, and the objects are live.
        unsafe {
            let set: extern "C" fn(Obj, usize, Obj) -> Obj = std::mem::transmute(set);
            let a = abi::lean_alloc_array(1, 1);
            *abi::lean_array_cptr(a) = abi::lean_box(5);
            abi::lean_inc_ref(a);
            let r = set(a, 0, abi::lean_box(7));
            assert_ne!(r, a, "an array that somebody else holds was changed");
            assert_eq!(*abi::lean_array_cptr(a), abi::lean_box(5));
            assert_eq!(set(r, 0, abi::lean_box(9)), r, "nobody else holds this one");
        }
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
