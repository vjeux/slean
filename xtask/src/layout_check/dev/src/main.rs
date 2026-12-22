#![allow(dead_code)]
#[path = "/tmp/mv2/lay-4.34.1/xtask/src/mbe.rs"]
mod mbe;
mod layout_check {
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/ty.rs"]
    pub mod ty;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/facts.rs"]
    pub mod facts;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/scan.rs"]
    pub mod scan;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/unify.rs"]
    pub mod unify;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/infer.rs"]
    pub mod infer;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/walk.rs"]
    pub mod walk;
    #[path = "/tmp/mv2/lay-4.34.1/xtask/src/layout_check/expr.rs"]
    pub mod expr;
}
use layout_check::*;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    std::thread::Builder::new().stack_size(4 << 30).spawn(move || run(a)).unwrap().join().unwrap();
}
fn run(a: Vec<String>) {
    let t0 = std::time::Instant::now();
    let facts = facts::Facts::parse(&std::fs::read_to_string(&a[0]).unwrap()).unwrap();
    let root = std::path::PathBuf::from(&a[1]);
    let dirs: Vec<_> = a[2].split(',').map(|d| root.join(d)).collect();
    let src = scan::Sources::read(&root, &dirs).unwrap();
    eprintln!("read {} fns {:?}", src.fns.len(), t0.elapsed());
    let mut inf = infer::Infer::new(&src, &facts);
    inf.run();
    eprintln!("inferred {:?}", t0.elapsed());
    for (s, f) in inf.sites.iter().zip(&inf.found) {
        if s.what == "a panic message" { continue }
        let st = if !f.errors.is_empty() { "ERR" } else if !f.fields.is_empty() { "ok" } else if f.open { "OPEN" } else { "unreached" };
        println!("{st}\t{}:{}:{}\t{}\t{}\t{}\t{}", s.file, s.line, s.col + 1, s.func, s.what,
            f.fields.iter().map(|(a,b,c)| format!("{a}.{b}.{c}")).collect::<Vec<_>>().join(" ; "),
            f.errors.iter().cloned().collect::<Vec<_>>().join(" ;; "));
    }
    for c in &inf.conflicts { println!("CONFLICT\t{}:{}\t{}\t{}\t{}", c.file, c.line, c.func, c.a, c.b); }
    for (f, l, w) in &src.unread { println!("UNREAD\t{f}:{l}\t{w}"); }
}
