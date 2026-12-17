//! Port of Lean v4.36.0's `IO.FS.withIsolatedStreams` (`src/Init/System/IO.lean`, Copyright
//! Microsoft Corporation, Apache 2.0), with `IO.withStdin`/`withStdout`/`withStderr`, at any
//! monad handle: the one Rust implementation the ports call (`#eval`, Lake's `run_io`).

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_obj::monad::MonadHandle;
use lean_types::lean::exception::Exception;

/// `IO.FS.withIsolatedStreams x isolateStderr` for a Rust computation `x`: `x` with stdin
/// reading an empty buffer and stdout (and stderr when `isolateStderr`) writing another, the
/// streams put back afterwards (`try … finally`); `(output, result)`, the output decoded as
/// UTF-8 (a `String.fromUTF8!` panic and `""` when invalid).
pub fn with_isolated_streams_with<H, T>(
    m: &mut H,
    isolate_stderr: bool,
    x: impl FnOnce(&mut H) -> Result<T, Exception>,
) -> Result<(LString, T), Exception> {
    use lean_obj::Value as _;
    // `{ : Stream.Buffer }`: `⟨ByteArray.empty, 0⟩`.
    let empty = || {
        lean_obj::Obj::new_ctor(
            0,
            [
                slean_init::lean_globals::init::prelude::BYTE_ARRAY_EMPTY
                    .get()
                    .clone()
                    .into_obj(),
                lean_obj::Nat::from_u64(0).into_obj(),
            ],
            0,
        )
        .finish()
    };
    let b_in =
        lean_types::externs::init::system::st::prim_mk_ref::<lean_obj::Obj, lean_obj::Obj>(empty());
    let b_out =
        lean_types::externs::init::system::st::prim_mk_ref::<lean_obj::Obj, lean_obj::Obj>(empty());
    let s_in = slean_init::system::init::system::io::of_buffer(b_in.into_obj());
    let s_out = slean_init::system::init::system::io::of_buffer(b_out.clone().into_obj());
    let prev_in = lean_types::externs::init::system::io::set_stdin(s_in);
    let prev_out = lean_types::externs::init::system::io::set_stdout(s_out.clone());
    let prev_err = isolate_stderr.then(|| lean_types::externs::init::system::io::set_stderr(s_out));
    let r = x(m);
    if let Some(p) = prev_err {
        lean_types::externs::init::system::io::set_stderr(p);
    }
    lean_types::externs::init::system::io::set_stdout(prev_out);
    lean_types::externs::init::system::io::set_stdin(prev_in);
    let r = r?;
    let buf = lean_types::externs::init::system::st::r_ref_get_(&b_out);
    let data = <lean_types::ByteArray as lean_obj::Value>::from_obj(
        buf.ctor().expect("a buffer").field(0).clone(),
    );
    let out = if slean_rt_std::string::validate_utf8_array(::lean_obj::retype_ref(&data)) {
        slean_rt_std::string::from_utf8_unchecked(::lean_obj::retype(data))
    } else {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Init.Data.String.Basic"),
            &LString::new("String.fromUTF8!"),
            lean_obj::Nat::from_u64(193),
            lean_obj::Nat::from_u64(46),
            &LString::new("invalid UTF-8 string"),
        );
        let inst = <lean_types::init::prelude::Inhabited<LString> as lean_obj::Value>::from_obj(
            LString::new("").into_obj(),
        );
        lean_types::externs::init::prelude::panic_core(&inst, msg)
    };
    Ok((out, r))
}

/// `IO.FS.withIsolatedStreams act isolateStderr` for a monadic action `act` (a Lean closure
/// run on `m`): `(output, result)` as a Lean pair.
pub fn with_isolated_streams<H: MonadHandle>(
    m: &mut H,
    act: lean_obj::Obj,
    isolate_stderr: u8,
) -> Result<lean_obj::Obj, Exception> {
    use lean_obj::Value as _;
    let (out, r) = with_isolated_streams_with(m, isolate_stderr != 0, |m| {
        lean_obj::closure::Closure::cast_ref(&act)
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })?;
    Ok(lean_obj::Obj::new_ctor(0, [out.into_obj(), r], 0).finish())
}
