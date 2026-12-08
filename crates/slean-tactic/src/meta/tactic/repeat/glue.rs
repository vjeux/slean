//! Temporary FFI glue of the Repeat port (SAFETY.md tier 2, hand-written until IR's `import!` and
//! `export!` generate it): the calls into compiled generic code and the exported entry points.
//! The port itself (the parent module) is safe code.

use super::{Dicts, repeat_core_generic, repeat_generic, repeat1_generic};
use crate::generic::Monad;
use lean_obj::ffi::{from_raw, into_raw};
use lean_obj::{LString, Obj};
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::MessageData;
use slean_rt::lean::lean_object;

const MODULE: &str = "Lean.Meta.Tactic.Repeat";

unsafe extern "C" {
    fn l_Lean_MVarId_isAssigned___redArg(
        monad: *mut lean_object,
        mctx: *mut lean_object,
        g: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_observing_x3f___redArg(
        monad: *mut lean_object,
        backtrack: *mut lean_object,
        except: *mut lean_object,
        x: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_throwError___redArg(
        monad: *mut lean_object,
        error: *mut lean_object,
        msg: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_stringToMessageData(s: *mut lean_object) -> *mut lean_object;
}

/// `g.isAssigned : m Bool` (`Lean.MVarId.isAssigned`, generic over `[Monad m] [MonadMCtx m]`).
pub fn is_assigned(d: &Dicts, g: &MVarId) -> Obj {
    // SAFETY: the compiled function takes its three arguments owned and returns an owned `m Bool`.
    unsafe {
        from_raw(l_Lean_MVarId_isAssigned___redArg(
            into_raw(d.monad.0.clone()),
            into_raw(d.mctx.clone()),
            into_raw(g.clone()),
        ))
    }
}

/// `observing? x : m (Option α)` (`Lean.observing?`, with the monad's backtracking).
pub fn observing(d: &Dicts, x: Obj) -> Obj {
    // SAFETY: as above, four owned arguments, an owned result.
    unsafe {
        from_raw(l_Lean_observing_x3f___redArg(
            into_raw(d.monad.0.clone()),
            into_raw(d.backtrack.clone()),
            into_raw(d.except.clone()),
            into_raw(x),
        ))
    }
}

/// `throwError msg : m α` (`Lean.throwError`, generic over `[Monad m] [MonadError m]`).
pub fn throw_error(d: &Dicts, error: &Obj, msg: MessageData) -> Obj {
    // SAFETY: as above, three owned arguments, an owned result.
    unsafe {
        from_raw(l_Lean_throwError___redArg(
            into_raw(d.monad.0.clone()),
            into_raw(error.clone()),
            into_raw(msg),
        ))
    }
}

static NO_PROGRESS: lean_obj::LeanStatic<MessageData> = lean_obj::LeanStatic::new();
static NO_PROGRESS_ONCE: std::sync::Once = std::sync::Once::new();

/// Lean's closed term `m!"`repeat1'` made no progress"`. TODO(init hook, agreed with IR): built
/// by the module's `init` at initialization, as Lean builds its closed terms, instead of on first
/// use.
pub fn no_progress_message() -> MessageData {
    NO_PROGRESS_ONCE.call_once(|| {
        // SAFETY: `stringToMessageData` takes the string owned and returns an owned MessageData.
        let msg = unsafe {
            from_raw(l_Lean_stringToMessageData(into_raw(LString::new(
                "`repeat1'` made no progress",
            ))))
        };
        NO_PROGRESS.set(msg);
    });
    NO_PROGRESS.get().clone()
}

/// The dictionaries of an entry's arguments, owned.
///
/// # Safety
/// Each pointer is an owned reference to the dictionary of its class.
unsafe fn dicts(
    monad: *mut lean_object,
    except: *mut lean_object,
    backtrack: *mut lean_object,
    mctx: *mut lean_object,
) -> Dicts {
    // SAFETY: the caller's contract.
    unsafe {
        Dicts {
            monad: Monad(from_raw(monad)),
            except: from_raw(except),
            backtrack: from_raw(backtrack),
            mctx: from_raw(mctx),
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'Core._redArg",
fn l_Lean_Meta_repeat_x27Core___redArg(monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let d = dicts(monad, except, backtrack, mctx);
    into_raw(repeat_core_generic(d, from_raw(f), from_raw(goals), from_raw(max_iters)))
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'Core",
fn l_Lean_Meta_repeat_x27Core(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat_x27Core___redArg(monad, except, backtrack, mctx, f, goals, max_iters)
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'._redArg",
fn l_Lean_Meta_repeat_x27___redArg(monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let d = dicts(monad, except, backtrack, mctx);
    into_raw(repeat_generic(d, from_raw(f), from_raw(goals), from_raw(max_iters)))
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'",
fn l_Lean_Meta_repeat_x27(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat_x27___redArg(monad, except, backtrack, mctx, f, goals, max_iters)
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat1'._redArg",
fn l_Lean_Meta_repeat1_x27___redArg(monad: *mut lean_object, error: *mut lean_object,
    except: *mut lean_object, backtrack: *mut lean_object, mctx: *mut lean_object,
    f: *mut lean_object, goals: *mut lean_object, max_iters: *mut lean_object)
    -> *mut lean_object,
unchecked,
{
    let d = dicts(monad, except, backtrack, mctx);
    into_raw(repeat1_generic(d, from_raw(error), from_raw(f), from_raw(goals),
        from_raw(max_iters)))
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat1'",
fn l_Lean_Meta_repeat1_x27(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, error: *mut lean_object,
    except: *mut lean_object, backtrack: *mut lean_object, mctx: *mut lean_object,
    f: *mut lean_object, goals: *mut lean_object, max_iters: *mut lean_object)
    -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat1_x27___redArg(monad, error, except, backtrack, mctx, f, goals, max_iters)
});

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Repeat, meta_initialize_Lean_Meta_Tactic_Repeat,
        initialize_Lean_Meta_Tactic_Repeat;
    imports: [Lean_Meta_Basic: runtime_initialize_Lean_Meta_Basic, initialize_Lean_Meta_Basic,
        Init_Data_Nat_Internal_Linear: runtime_initialize_Init_Data_Nat_Internal_Linear,
        initialize_Init_Data_Nat_Internal_Linear,
        Init_Omega: runtime_initialize_Init_Omega, initialize_Init_Omega];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_repeat_x27Core as *const (),
        l_Lean_Meta_repeat_x27Core___redArg as *const (),
        l_Lean_Meta_repeat_x27 as *const (),
        l_Lean_Meta_repeat_x27___redArg as *const (),
        l_Lean_Meta_repeat1_x27 as *const (),
        l_Lean_Meta_repeat1_x27___redArg as *const (),
        initialize_Lean_Meta_Tactic_Repeat as *const (),
        runtime_initialize_Lean_Meta_Tactic_Repeat as *const (),
        meta_initialize_Lean_Meta_Tactic_Repeat as *const (),
    ]
}
