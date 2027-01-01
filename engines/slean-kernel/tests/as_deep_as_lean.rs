//! spec 014 FR115: how deep the kernel goes with a check's stack, beside stock Lean's kernel with a thread's; and what is said where there's no more of it, or no more memory.
//!
//! `deep-recursions.ndjson.zst` is made of DeepRecursions.lean, beside it, which says how.

use slean_kernel::limits::{STACK_MARGIN, STACK_SIZE};
use std::path::Path;
use std::process::Command;

/// The theorem of the `i`-th row has the number `FIRST + i`, and no other line of the export has that.
const FIRST: usize = 7_654_300;

/// The one of `withoutAnEnd`.
#[cfg(target_os = "linux")]
const NO_END: &str = "18446744073709551616";

fn export() -> String {
    let z = include_bytes!("data/deep-recursions.ndjson.zst");
    let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
    String::from_utf8(text).expect("text")
}

/// The export with the number `n` where it has `of`.
fn with_number(text: &str, of: impl std::fmt::Display, n: &str) -> String {
    let at = format!("\"natVal\":\"{of}\"");
    assert_eq!(text.matches(&at).count(), 1, "{of}");
    text.replace(&at, &format!("\"natVal\":\"{n}\""))
}

/// Whether the theorem of the row `name` is found right by a check that has `stack` bytes for its recursion, or these are too few.
fn is_told(text: &str, name: &str, stack: usize) -> bool {
    let (text, name) = (text.to_string(), format!("DeepRecursions.rows.{name}"));
    let room = stack + STACK_MARGIN;
    let check = move || {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes()).expect("read the export");
        let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
        let buffers = slean_kernel::nbe::Buffers::new();
        let mut w =
            slean_kernel::nbe::Worker::<false>::with_loader(&ex.store, &env, buffers, &holding);
        w.set_stack_room(room);
        let name = slean_base::names::printed(&name).collect();
        let k = slean_kernel::find_decl(&ex.store, &ex.decls, &name).expect("its theorem");
        match w.check(&ex.decls, k) {
            Ok(()) => true,
            Err(e) => {
                assert_eq!(e.to_string(), "out of stack");
                false
            }
        }
    };
    let thread = slean_base::thread::Builder::new().stack_size(room + (4 << 20));
    let thread = thread.spawn(check).expect("a thread");
    thread.join().expect("no panic")
}

/// spec 014 FR115: what stock Lean's kernel gets to with the stack that a thread of Lean's has, this one gets to with the stack that a check has, whatever a recursion goes through. Each row
/// of DeepRecursions.lean, whose own run says for which number stock Lean's has too little of 2 MiB, is right for that number here, with as many times that as a check has more than a
/// thread of Lean's; and for four times the number there's too little of 1 MiB here, too, which is the least that a check has, whatever it's told (`set_stack_room`).
#[test]
#[cfg_attr(debug_assertions, ignore = "optimized code's: kernel-exports")]
fn a_check_goes_as_deep_as_leans() {
    /// What stock Lean's kernel has here, and a thread of Lean's (`LEAN_DEFAULT_THREAD_STACK_SIZE`).
    const HERE: usize = 2 << 20;
    const LEANS: usize = 1 << 30;
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/DeepRecursions.lean");
    let mut lean = Command::new(stock.join("bin/lean"));
    lean.arg(rows)
        .env("LEAN_STACK_SIZE_KB", (HERE >> 10).to_string());
    let out = lean.output().expect("run stock Lean");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{said}");
    let export = export();
    let (mut rows, mut less) = (0, Vec::new());
    for (i, row) in said.lines().enumerate() {
        let (name, n) = row.split_once(' ').expect("a row and its number");
        let text = with_number(&export, FIRST + i, n);
        if !is_told(&text, name, STACK_SIZE / LEANS * HERE) {
            less.push(row);
        }
        let n: u64 = n.parse().expect("a number");
        let deeper = with_number(&export, FIRST + i, &(4 * n).to_string());
        assert!(!is_told(&deeper, name, 1 << 20), "{row}: it takes no stack");
        rows += 1;
    }
    assert_eq!(rows, 17, "{said}");
    assert!(
        less.is_empty(),
        "less deep than stock Lean's kernel: {less:?}"
    );
}

/// `slean-kcheck` with these arguments, started by `sh` after `first`: its exit code, and what it said.
#[cfg(target_os = "linux")]
fn kcheck(first: &str, args: &[&str]) -> (Option<i32>, String) {
    let mut sh = Command::new("sh");
    sh.args(["-c", &format!("{first}; exec \"$0\" \"$@\"")])
        .arg(env!("CARGO_BIN_EXE_slean-kcheck"))
        .args(args);
    let out = sh.output().expect("run slean-kcheck");
    let said = [out.stdout, out.stderr].concat();
    let said = String::from_utf8_lossy(&said).into_owned();
    (out.status.code(), said)
}

/// spec 014 FR115: where the memory is over, or there's no such file or module, `slean-kcheck` has found out nothing, and its exit code doesn't say that something is wrong with a proof.
#[cfg(target_os = "linux")]
#[test]
fn what_is_not_found_out_is_no_verdict() {
    let dir = std::env::temp_dir().join(format!("slean-no-verdict-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    let path = dir.join("deep-recursions.ndjson");
    let text = export();
    let steps = |n: &str| std::fs::write(&path, with_number(&text, NO_END, n));
    let file = path.to_str().expect("a path of text");
    let check = || {
        let of = ["-j", "1", "--only", "DeepRecursions.withoutAnEnd"];
        kcheck("ulimit -d 200000", &[&[file], &of[..]].concat())
    };
    // (after 100 steps the list isn't empty, as the theorem says; 2^64 of them have no end)
    steps("100").expect("write the export");
    let (code, said) = check();
    assert!(said.starts_with("rejected: "), "{said}");
    assert_eq!(code, Some(1), "{said}");
    steps(NO_END).expect("write the export");
    let (code, said) = check();
    assert!(said.contains("INTERNAL PANIC: out of memory"), "{said}");
    assert_eq!(code, Some(2), "{said}");
    let nobodys = &format!("{file}.nobodys");
    for args in [
        &[&**nobodys][..],
        &["--olean", "--roots=Nobodys", "."],
        &["--olean", &format!("--pack={nobodys}")],
    ] {
        let (code, said) = kcheck(":", args);
        assert!(said.starts_with("declined: "), "{args:?}: {said}");
        assert_eq!(code, Some(2), "{args:?}: {said}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
