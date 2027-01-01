//! Port of Lean v4.36.0's `IO.FS.withIsolatedStreams` (`src/Init/System/IO.lean`, Copyright
//! Microsoft Corporation, Apache 2.0), with `IO.withStdin`/`withStdout`/`withStderr`, at any
//! monad handle: the one Rust implementation the ports call (`#eval`, Lake's `run_io`, a command, a
//! candidate of the language server's proof snapshots).

#![forbid(unsafe_code)]

use lean_obj::monad::{LeanRef, MonadHandle};
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::ByteArray;
use lean_types::externs::init::system::io::{set_stderr, set_stdin, set_stdout};
use lean_types::init::system::io::{Buffer, BufferApi as _};
use lean_types::lean::exception::Exception;

/// `x`, with stdin reading an empty buffer and stdout (and stderr when `isolate_stderr`) writing another, the streams
/// put back afterwards (`try … finally`); what `x` wrote, with its result.
fn run_isolated<T>(isolate_stderr: bool, x: impl FnOnce() -> T) -> (ByteArray, T) {
    // `{ : Stream.Buffer }`
    let buffer = || {
        let empty = slean_init::lean_globals::init::prelude::BYTE_ARRAY_EMPTY.get();
        let empty = Buffer::mk(empty.clone(), Nat::small(0));
        slean_init::system::init::system::io::mk_ref(empty.into_obj())
    };
    let stream = slean_init::system::init::system::io::of_buffer;
    let written = buffer();
    let stdin = set_stdin(stream(buffer()));
    let stdout = set_stdout(stream(written.clone()));
    let stderr = isolate_stderr.then(|| set_stderr(stream(written.clone())));
    let r = x();
    stderr.map(set_stderr);
    set_stdout(stdout);
    set_stdin(stdin);
    let written = LeanRef::<Buffer>::new(written).expect("an IO.Ref").get();
    (written.data().clone(), r)
}

/// `String.fromUTF8!` of what was written: a panic and `""` when it's no UTF-8.
fn text(written: ByteArray) -> LString {
    slean_init::core_data::init::data::string::basic::string_from_utf8_bang(written)
}

/// `IO.FS.withIsolatedStreams x isolateStderr` for a Rust computation `x` that can't fail: `(output, result)`.
pub fn isolated<T>(isolate_stderr: bool, x: impl FnOnce() -> T) -> (LString, T) {
    let (written, r) = run_isolated(isolate_stderr, x);
    (text(written), r)
}

/// `x`, which stock Lean doesn't run there: nobody hears what it writes, and it reads nothing. (An editor's or a REPL's
/// streams are its protocol's.)
pub(crate) fn unheard<T>(x: impl FnOnce() -> T) -> T {
    run_isolated(true, x).1
}

/// `IO.FS.withIsolatedStreams x isolateStderr` for a Rust computation `x` of the monad `m` is a handle of: `(output,
/// result)`, the output dropped with `x`'s exception.
pub fn with_isolated_streams_with<H, T>(
    m: &mut H,
    isolate_stderr: bool,
    x: impl FnOnce(&mut H) -> Result<T, Exception>,
) -> Result<(LString, T), Exception> {
    let (written, r) = run_isolated(isolate_stderr, || x(m));
    r.map(|r| (text(written), r))
}

/// `IO.FS.withIsolatedStreams act isolateStderr` for a monadic action `act` (a Lean closure
/// run on `m`): `(output, result)` as a Lean pair.
pub fn with_isolated_streams<H: MonadHandle>(
    m: &mut H,
    act: Obj,
    isolate_stderr: u8,
) -> Result<Obj, Exception> {
    let (out, r) = with_isolated_streams_with(m, isolate_stderr != 0, |m| {
        lean_obj::closure::Closure::from_obj(act)
            .into_call(m, vec![])
            .map_err(Exception::from_obj)
    })?;
    Ok(Obj::new_ctor(0, [out.into_obj(), r], 0).finish())
}
