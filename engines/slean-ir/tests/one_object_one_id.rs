//! spec 003 FR28: what is kept of an object that was read from a file is that object's, however many files the process
//! opens and wherever Lean wants each of them to lie.

use slean_base::name;
use slean_ir::decode::{Decoder, View as _};
use slean_ir::fileenv::FileEnv;
use slean_ir::name::Name;
use slean_ir::packobj::{PackObj, PackSrc};
use slean_pack::format::Ref;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

/// The modules `files`, each its name and its text, compiled by stock Lean in this order, in a directory of their own.
fn compiled(dir: &str, files: &[(String, String)]) -> PathBuf {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-{dir}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (m, text) in files {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        let out = Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir)
            .output()
            .unwrap();
        assert!(out.status.success(), "{m}: {out:?}");
    }
    dir
}

/// The names of the functions of the one module of `pack`, as a body's decoder reads them.
fn functions(pack: &Arc<PackSrc>) -> Vec<String> {
    let part = pack.ir_part(0).expect("its code");
    let (tt, values) = pack.views().unwrap();
    let r = Ref::Value(part.entries);
    let entries = PackObj {
        src: pack,
        tt,
        values,
        r,
    };
    let mut names = Vec::new();
    for extension in entries.array().unwrap() {
        let mut dec = Decoder::new();
        let name = dec.name(extension.field(0).unwrap()).unwrap();
        if name == Name::from_dotted("Lean.IR.declMapExt") {
            for decl in extension.field(1).unwrap().array().unwrap() {
                names.push(dec.name(decl.field(0).unwrap()).unwrap().to_string());
            }
        }
    }
    names
}

/// The names of a pack are kept for all the declarations decoded from it. They were kept by an address made of the pack's
/// number and the name's row, which had 19 bits for the number: the 524,289th pack that a process opened had the names of
/// the first, so that a body read from it called another module's function. (One `lake build` of 1,600 modules and a
/// program over them opens more, on one thread.)
#[test]
fn a_pack_has_its_own_names_however_many_were_opened_before() {
    // (one more than stay open while nobody holds them, so that each is opened again)
    const PACKS: usize = 9;
    let own = |i: usize| format!("one{i}");
    let modules: Vec<(String, String)> = (0..PACKS)
        .map(|i| {
            let text = format!("@[noinline] def {} (n : Nat) : Nat := n + {i}\n", own(i));
            (format!("Shape{i}"), text)
        })
        .collect();
    let dir = compiled("one-shape", &modules);
    let packed = |(m, _): &(String, String)| {
        let img = slean_olean::Image::open_module(&dir.join(format!("{m}.olean"))).unwrap();
        let at = dir.join(format!("{m}.slean"));
        let pack =
            slean_pack::adapter::module_pack(&Name::from_dotted(m), &img, None, vec![]).unwrap();
        std::fs::write(&at, pack).unwrap();
        at
    };
    let packs: Vec<PathBuf> = modules.iter().map(packed).collect();
    let open = |at: &Path| PackSrc::open(at).unwrap();
    for (i, at) in packs.iter().enumerate() {
        assert!(functions(&open(at)).contains(&own(i)));
    }
    // (up to a number that gives each pack another one's old place)
    for k in 0..(1 << 19) - 5 {
        open(&packs[k % PACKS]);
    }
    for (i, at) in packs.iter().enumerate() {
        let names = functions(&open(at));
        assert!(names.contains(&own(i)), "{} has {names:?}", at.display());
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// A name's number can have any size. From 2^63 on it's an object of its own, and such a name went into a pack as any
/// other value: a function that has it, which only a metaprogram gives, was in the module and wasn't found.
#[test]
fn a_name_with_a_long_number_is_read_from_a_pack() {
    let text = "import Lean\nopen Lean Elab Command\n\
                elab \"four\" : command => do\n  for n in [2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1] do\n    \
                let f := mkIdent (.num `A.f n)\n    \
                elabCommand (← `(@[noinline] def $f (n : Nat) : Nat := n + 1))\nfour\n";
    let dir = compiled("long-number", &[("Long".into(), text.into())]);
    let img = slean_olean::Image::open_module(&dir.join("Long.olean")).unwrap();
    let pack = slean_pack::adapter::module_pack(&name!("Long").into(), &img, None, vec![]).unwrap();
    std::fs::write(dir.join("Long.slean"), pack).unwrap();
    std::fs::remove_file(dir.join("Long.olean")).unwrap();
    let names = [
        "A.f.9223372036854775807",
        "A.f.9223372036854775808",
        "A.f.18446744073709551616",
        "A.f.18446744073709551617",
    ];
    let pack = PackSrc::open(&dir.join("Long.slean")).unwrap();
    let read = functions(&pack);
    assert!(
        names.iter().all(|n| read.iter().any(|r| r == n)),
        "{read:?}"
    );
    let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
    let env = FileEnv::open_modules(&[Name::from_dotted("Long")], &[dir.clone(), lib]).unwrap();
    for n in names {
        let d = slean_ir::jit::JitEnv::body(&env, &Name::printed(n));
        assert_eq!(d.expect(n).name().to_string(), n);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// Lean takes the address that a module's file is to be mapped at from a hash of the module's name: `M40282` and `M47176`
/// have one. The files of a program's modules are read one after the other by one decoder, which kept a name by its
/// address: what the first file has there was read in the second, as the module's import, its functions and what
/// initializes them.
#[test]
fn two_files_that_want_one_address_have_their_own_names() {
    let text = |a: &str, import: &str| {
        format!(
            "import {import}\ninitialize {a}ref : IO.Ref Nat ← IO.mkRef 1\n\
             @[noinline] def {a}get (n : Nat) : Nat := n + 1\n"
        )
    };
    let modules = [
        (
            "Aaaa",
            "@[noinline] def aaaa (n : Nat) : Nat := n + 1\n".to_string(),
        ),
        (
            "Bbbb",
            "@[noinline] def bbbb (n : Nat) : Nat := n + 2\n".to_string(),
        ),
        ("M40282", text("aa", "Aaaa")),
        ("M47176", text("bb", "Bbbb")),
    ]
    .map(|(m, text)| (m.to_string(), text));
    let dir = compiled("one-address", &modules);
    let base = |m: &str| {
        let img = slean_olean::Image::open_module(&dir.join(format!("{m}.olean"))).unwrap();
        img.parts()[0].base()
    };
    assert_eq!(base("M40282"), base("M47176"));
    let lib = slean_test_env::stock_toolchain().unwrap().join("lib/lean");
    let search = [dir.clone(), lib];
    let read = |roots: &[Name]| -> Vec<String> {
        let env = FileEnv::open_modules(roots, &search).unwrap();
        let infos = env.module_infos().unwrap();
        let what = |m: &Name| {
            let (_, _, imports) = env.module_headers().find(|(name, ..)| *name == m).unwrap();
            let (_, inits) = env.module_order.iter().find(|(name, _)| name == m).unwrap();
            let decls = &infos.iter().find(|i| i.name == *m).unwrap().decls;
            format!("{m} imports {imports:?}, initializes {inits:?}, declares {decls:?}")
        };
        roots.iter().map(what).collect()
    };
    let roots = ["M40282", "M47176"].map(Name::from_dotted);
    let alone = roots.each_ref().map(|m| read(std::slice::from_ref(m)));
    assert_eq!(read(&roots), alone.concat());
    std::fs::remove_dir_all(dir).unwrap();
}
