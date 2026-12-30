//! A program that a test's child starts as a user's code does.

use slean_rt_core::frame::Owned;
use slean_rt_core::lean;

/// Starts `program` with `args` and the variables `env`, its standard streams as `streams` say (0 a pipe, 1 this process's, 2 `/dev/null`), by `IO.Process.spawn`: the `IO.Process.Child`, never freed.
pub fn spawn(program: &str, args: &[&str], env: &[(&str, &str)], streams: [u8; 3]) -> usize {
    let text = |s: &str| Owned::string(s.as_bytes());
    let args = args.iter().map(|a| text(a)).collect();
    let env = env.iter().map(|(name, value)| {
        let value = Owned::some(text(value));
        Owned::ctor(0, vec![text(name), value], &[])
    });
    let fields = vec![
        Owned::ctor(0, vec![], &streams),
        text(program),
        Owned::array(args),
        Owned::boxed(0),
        Owned::array(env.collect()),
    ];
    let args = Owned::ctor(0, fields, &[1, 0]).into_raw();
    // SAFETY: an owned `SpawnArgs`; the result holds the child, which gets a reference of its own.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_spawn(args);
        assert!(lean::lean_io_result_is_ok(r));
        let child = lean::lean_io_result_get_value(r);
        lean::lean_inc(child);
        lean::lean_dec(r);
        child as usize
    }
}
