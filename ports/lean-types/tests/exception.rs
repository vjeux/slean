//! Tests of `Lean.Exception`'s catch predicates (spec 023 FR15): which exceptions Lean's
//! `Core.tryCatch` and `tryCatchRuntimeEx` catch.

use lean_obj::except::{LeanException, try_catch, try_catch_runtime};
use lean_obj::{LString, Lean, Obj, Value};
use lean_types::exception::ExceptionExt;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
// The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// `Lean.interruptExceptionId`, which Lean's initializer sets (not linked here): index 0, boxed.
#[unsafe(no_mangle)]
pub static l_Lean_interruptExceptionId: usize = 1;

/// A name with these string components (its cached hash is not computed: only its shape is read).
fn name(parts: &[&str]) -> Name {
    let mut n = Obj::boxed(0);
    for p in parts {
        n = Obj::new_ctor(1, [n, LString::new(p).into_obj()], 8).finish();
    }
    Lean::from_obj(n)
}

fn error(tag: &[&str]) -> Exception {
    let leaf: MessageData = Lean::from_obj(Obj::boxed(0));
    Exception::error(Syntax::missing(), MessageData::tagged(name(tag), leaf))
}

/// spec 023 FR15: the heartbeat and recursion-depth errors are runtime exceptions, also with
/// `throwNestedTacticEx`'s `nested` prefixes and under an originating-syntax wrapper.
#[test]
fn runtime_exceptions_are_recognized() {
    assert!(error(&["runtime", "maxHeartbeats"]).is_max_heartbeat());
    assert!(error(&["runtime", "maxRecDepth"]).is_max_rec_depth());
    assert!(error(&["nested", "nested", "runtime", "maxRecDepth"]).is_runtime());
    let wrapped = Exception::error(
        Syntax::missing(),
        MessageData::of_originating_syntax(
            Syntax::missing(),
            MessageData::tagged(
                name(&["runtime", "maxHeartbeats"]),
                Lean::from_obj(Obj::boxed(0)),
            ),
        ),
    );
    assert!(wrapped.is_runtime());
    assert!(!error(&["runtime", "other"]).is_runtime());
    assert!(!error(&["lean", "synthInstanceFailed"]).is_runtime());
    assert!(!error(&["runtime"]).is_runtime());
}

/// spec 023 FR15: `try_catch` lets runtime exceptions through, `try_catch_runtime` catches them.
#[test]
fn try_catch_lets_runtime_exceptions_through() {
    let mut m = ();
    let caught = try_catch(
        &mut m,
        |_| Err::<u32, _>(error(&["some", "error"])),
        |_, _| Ok(1),
    );
    assert_eq!(caught.ok(), Some(1)); // not a Lean exception
    let passed = try_catch(
        &mut m,
        |_| Err::<u32, _>(error(&["runtime", "maxHeartbeats"])),
        |_, _| Ok(1),
    );
    assert!(passed.as_ref().is_err_and(|e| e.is_runtime()));
    let caught = try_catch_runtime(
        &mut m,
        |_| Err::<u32, _>(error(&["runtime", "maxRecDepth"])),
        |_, _| Ok(2),
    );
    assert_eq!(caught.ok(), Some(2)); // not a Lean exception
}
