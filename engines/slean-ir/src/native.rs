//! spec 015 FR93: how a declaration runs. The interpreter, code compiled just in time and object code ask here, with
//! the declaration: for the C function that a call of an extern is ([`c_function`]), and for the native code of its own
//! that this process has ([`of`]). Nothing else looks for either, so that a declaration runs as one thing, whoever
//! calls it. One that has neither runs by its definition; an extern has none, and running it is an error
//! ([`runs_nothing`]).

use crate::abi;
use crate::c_fn::CFn;
use crate::code::{Code, FnId, name_of};
use crate::interp::Env;
use crate::jit::ops;
use crate::name::{Name, Owner};
use crate::types::{Callable as _, Signature};
use std::ffi::c_void;

/// What a declaration is whose native code is looked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A function whose definition the environment has.
    Function,
    /// One it has the signature of: an extern, or a function of a module read without its definitions.
    Signature,
    /// A constant whose definition the environment has.
    Constant,
    /// One it has the type of.
    Variable,
}

impl Kind {
    /// The kind of a declaration with `params` parameters, of which the environment has the signature alone
    /// where `is_extern`.
    pub fn of(params: usize, is_extern: bool) -> Kind {
        match (params, is_extern) {
            (0, false) => Kind::Constant,
            (0, true) => Kind::Variable,
            (_, false) => Kind::Function,
            (_, true) => Kind::Signature,
        }
    }

    pub fn is_constant(self) -> bool {
        matches!(self, Kind::Constant | Kind::Variable)
    }
}

/// A declaration's own native code ([`of`]), null where this process has none.
#[derive(Clone, Copy, Debug)]
pub struct Native {
    /// Its boxed version's, where it has one ([`crate::types::has_boxed_version`]): of an extern, the wrapper that Lean's
    /// compiler makes of it.
    pub boxed: *mut c_void,
    /// Its own: a function's C entry, a constant's variable.
    pub entry: *mut c_void,
    /// spec 015 FR121: whether a call of it is the C function that its code has for the interpreter ([`Code::on_values`]).
    pub on_values: bool,
}

// SAFETY: addresses of code and of variables that are written once, valid in every thread.
unsafe impl Send for Native {}
unsafe impl Sync for Native {}

impl Native {
    pub(crate) const NONE: Native = Native {
        boxed: std::ptr::null_mut(),
        entry: std::ptr::null_mut(),
        on_values: false,
    };

    pub fn is_none(&self) -> bool {
        self.boxed.is_null() && self.entry.is_null()
    }

    /// spec 015 FR10: how the interpreter enters it, for the declaration of code `code`: through its boxed version, or
    /// through its own entry only when that returns an object and takes its arguments as they are passed
    /// ([`takes_as_passed`]). (A constant's is read by its type.) Any other function without a boxed version is run by its
    /// definition instead.
    pub(crate) fn entered(&self, code: &Code) -> Option<Entry> {
        let (addr, boxed) = match self.boxed.is_null() {
            false => (self.boxed, true),
            true => (self.entry, false),
        };
        let own = || code.params.is_empty() || !code.ret.is_scalar() && takes_as_passed(code);
        let can = boxed || own();
        (can && !addr.is_null()).then_some(Entry {
            addr,
            tells: false,
            boxed,
            just_in_time: false,
            on_values: self.on_values,
        })
    }
}

/// Whether the function's own entry takes its arguments as the interpreter passes them, and `lean_apply_<n>` to a closure
/// over it: an object for each parameter, and more than 16 as one array. Compiled code has no `void` parameters, so that
/// the arguments behind one would each be taken for the one before; the argument of a last one is one too many, which
/// does no harm. Of more than 16 parameters only a boxed version has the array ([`crate::jit::takes_as_passed`]).
fn takes_as_passed(code: &Code) -> bool {
    let has = code.params.iter().rposition(|p| !p.void);
    let has = has.map_or(0, |last| last + 1);
    code.params[..has]
        .iter()
        .all(|p| !p.ty.is_scalar() && !p.void)
        && crate::jit::takes_as_passed(&code.name, has, code.params.len())
}

/// Native code as the interpreter enters it: its address, and whether it is the boxed version's where the IR uses the
/// other one.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub addr: *mut c_void,
    /// [`JitCode::tells`](crate::code::JitCode::tells).
    pub tells: bool,
    pub boxed: bool,
    /// Whether slean compiled it just in time. Stock Lean interprets the function, and a closure over it runs what the
    /// interpreter would.
    pub just_in_time: bool,
    /// [`Native::on_values`].
    pub on_values: bool,
}

// SAFETY: as [`Native`]'s.
unsafe impl Send for Entry {}
unsafe impl Sync for Entry {}

/// spec 015 FR74: the address of `name` as the native code of a function of Lean's library: slean's own definition (or
/// the math library's), else null. A user's library may define the symbol too (a function
/// `@[export l_Std_Http_Status_reasonPhrase___boxed]`); stock Lean never calls that one, its own library, which has them
/// all, coming first.
fn of_library(name: &str) -> *mut c_void {
    let p = abi::lookup_native(name);
    let is_there =
        || abi::LIBM_NATIVES.contains(&name) || abi::in_executable(p as usize) || abi::is_own(p);
    match p.is_null() || is_there() {
        true => p,
        false => std::ptr::null_mut(),
    }
}

/// Where a C function is ([`c_function`]).
#[derive(Clone, Copy, Debug)]
pub enum At {
    /// An inline one of `lean.h`, for which slean's compiler has machine code.
    Inline(CFn),
    Here(*mut c_void),
}

/// The C function that a call of `d`, whose code's names are `names`', is, and where; `None` for what is no C function's
/// ([`Signature::c_function`]), and for one that this process has none of that name of.
pub fn c_function(d: &Signature, names: Option<Owner>) -> Option<(&str, At)> {
    let symbol = d.c_function()?;
    if let Some(f) = d.c_fn().filter(|f| ops::has_machine_code(*f)) {
        return Some((symbol, At::Inline(f)));
    }
    // (whatever else this process has of its name in C)
    if let Some((_, own)) = abi::by_its_own_name(symbol) {
        return Some((symbol, At::Here(own)));
    }
    let p = match names {
        Some(Owner::Library) => of_library(symbol),
        _ => abi::lookup_native(symbol),
    };
    // spec 002 FR36: a function of a package that this tool hides runs as its definition says, by whatever name it's called
    let p = match abi::is_a_tools(symbol) && abi::is_own(p) {
        true => crate::jit::plugin::definition(symbol).unwrap_or(0) as *mut c_void,
        false => p,
    };
    (!p.is_null()).then_some((symbol, At::Here(p)))
}

/// The native code of its own that the declaration of code `code` has in this process, as `env`, which gives it, says:
/// looked for once for each declaration, and kept with it. `caller` calls it, for the log of what has none.
///
/// A user's declaration has what its own module's object defines ([`Env::own_object`]), a function of Lean's library what
/// slean's own program does (FR74), under its symbols: its boxed version's, and its `@[export]` name or else its mangled
/// one. An extern without a wrapper whose C function is here has one compiled now ([`Env::extern_boxed`]): that code
/// calls the C function ([`c_function`]), so nothing asks this about the declaration again meanwhile, and nothing may.
pub fn of(env: &dyn Env, code: &Code, caller: Option<FnId>, via: &str) -> Native {
    if let Some(its) = code.native.get() {
        return *its;
    }
    // (before anybody waits for it: what this comes to can be a file that can't be read)
    let (mut found, missed) = look_for(env, code);
    *code.native.get_or_init(|| {
        if code.is_extern && found.entered(code).is_none() && env.stock_links(&code.name) {
            // (spec 015 FR2: Lean compiles nothing here)
            let wrapper =
                crate::abi::without_heartbeats(|| env.extern_boxed(code)).unwrap_or_default();
            found.boxed = wrapper as *mut c_void;
        }
        // spec 015 FR79: an extern is its C function only where stock Lean links that, and FR78, only that of this name
        found.on_values = code.on_values.is_some()
            && told_of(env, code, &code.name)
            && env.stock_links(&code.name);
        if found.entered(code).is_none() && crate::probe::enabled() {
            crate::probe::native_miss(
                &code.name,
                &missed,
                env.native_module(&code.name).as_ref(),
                caller.map(name_of),
                via,
            );
        }
        found
    })
}

/// Whether the interpreter runs the function of code `code` as slean's program has it: one of Lean's library, whose native code is the same for whoever asks, and whenever.
pub fn is_sleans(env: &dyn Env, code: &Code) -> bool {
    code.is_leans() && of(env, code, None, "interp").entered(code).is_some()
}

/// Whether running `d`, of code `code`, is an error: it is an extern, no C function's that is here, and has no wrapper.
pub fn runs_nothing(env: &dyn Env, d: &Signature, code: &Code) -> bool {
    let c = || c_function(d, code.names);
    d.ext().is_some() && c().is_none() && of(env, code, None, "jit").is_none()
}

/// Whether what the environment says of the name `f`, `code`'s or its unboxed version's, is about that
/// function ([`Env::gives`]).
pub(crate) fn told_of(env: &dyn Env, code: &Code, f: &Name) -> bool {
    !matches!(f.owner(), Some(Owner::Module(_)))
        && code.names.is_none_or(|owner| env.gives(owner, f))
}

/// The symbols by which the whole process is asked for `code`, its own and, when `boxed`, its boxed version's: a function
/// of Lean's library has the library's (spec 015 FR74), of no package.
pub(crate) fn names(env: &dyn Env, code: &Code, boxed: bool) -> (String, Option<String>) {
    if !code.is_leans() {
        return env.native_names(&code.name, boxed);
    }
    let prefix = slean_base::symbol::package_prefix(None);
    let stem = code.name.mangle(&prefix);
    let boxed = boxed.then(|| slean_base::symbol::boxed(&stem));
    (stem, boxed)
}

/// [`of`]'s search, and the symbol that it missed (spec 015 FR17), empty where nothing was looked for.
fn look_for(env: &dyn Env, code: &Code) -> (Native, String) {
    let told = told_of(env, code, &code.name);
    // spec 015 FR74: `g._boxed` of a library is in `g`'s module, whichever module has the boxed name here.
    let declared = match code.name.last_str() {
        Some("_boxed") if code.names.is_some() => code.name.prefix(),
        _ => code.name.clone(),
    };
    // spec 015 FR16: any declaration's native code is its module's, compiled with the module's initializer. (A
    // precompiled library's is what slean runs in place of its native code.)
    let may_have = || match told_of(env, code, &declared) {
        true => env.module_has_native_code(&declared),
        false => code.is_leans(),
    };
    // An extern's implementation may live anywhere. (Its wrapper has its name, spec 015 FR79: the one found is
    // `code`'s only where the name is.) spec 015 FR77: a module of a loaded library has native code or none of it has
    // any, its externs too.
    let owned = code.name.is_a_builds();
    let wrapped = code.is_extern && !owned && (told || code.is_leans());
    if !wrapped && !may_have() {
        return (Native::NONE, String::new());
    }
    let kind = Kind::of(code.params.len(), code.is_extern);
    // Of a declaration without a boxed version, a constant say, only its own symbol is looked up: one of that name is a
    // function that the program declares. (Nor is that lookup free, spec 015 FR34: for a symbol that no process defines,
    // the dynamic linker scans every object.)
    let (stem, boxed) = names(env, code, code.has_boxed);
    // `@[export]` affects only the unboxed symbol name.
    let exported = (told && declared == code.name)
        .then(|| env.export_name(&code.name))
        .flatten();
    let own = match code.is_leans() && !owned {
        true => None,
        false => env.own_object(&code.name, Some(code.world), kind),
    };
    let none = std::ptr::null_mut();
    let found = match &own {
        // Nothing else that this process has of those names. Anyone chooses the name a function is exported under. So
        // one of a loaded library is `code`'s by that name alone only where the library has its boxed version too, or
        // its definition is not here to run instead.
        Some(object) => {
            let symbol = |sym: &str| object.as_ref().map_or(none, |o| o.code(sym));
            let (stem, boxed) = env.native_names(&code.name, code.has_boxed);
            let boxed = boxed.as_deref().map_or(none, symbol);
            let is_program = || object.as_ref().is_some_and(|o| o.is_program());
            // (a constant's object is the one whose initializer computed it: spec 015 FR83)
            let its = kind != Kind::Function || !boxed.is_null() || is_program();
            let entry = match &exported {
                None => symbol(&stem),
                Some(name) if its => symbol(name),
                Some(_) => none,
            };
            Native {
                boxed,
                entry,
                ..Native::NONE
            }
        }
        // spec 015 FR74: slean's own code for a function of Lean's library.
        None => {
            // (a library in memory calls Lake's functions as Lean's own: spec 002 FR36)
            let is_a_tools = |sym: &str| {
                env.library() != 0 && abi::is_a_tools(sym) && !env.has_init_attr(&code.name)
            };
            let lookup = |sym: &str| match code.is_leans() {
                true if is_a_tools(sym) => none,
                true => of_library(sym),
                false => abi::lookup_declared(sym),
            };
            let boxed = boxed.as_deref().map_or(none, lookup);
            // spec 015 FR83: a constant's variable, which its module's initializer computed. (Of the library's scalar
            // ones, slean's program has those that an `[init]` sets.)
            let is_set = || {
                let is_scalar = code.ret.is_scalar();
                !is_scalar || code.is_leans() && env.has_init_attr(&code.name)
            };
            // (an extern's own symbol is its boxed version's: spec 015 FR34)
            let has_own = match kind.is_constant() {
                true => is_set(),
                false => !code.is_extern || boxed.is_null(),
            };
            let entry = match has_own {
                true => lookup(exported.as_deref().unwrap_or(&stem)),
                false => none,
            };
            Native {
                boxed,
                entry,
                ..Native::NONE
            }
        }
    };
    // An extern's own symbol is its boxed wrapper's, the one Lean compiles.
    let missed = match boxed {
        Some(boxed) if code.is_extern => boxed,
        _ => exported.unwrap_or(stem),
    };
    (found, missed)
}
