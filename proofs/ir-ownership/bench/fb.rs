//! fb RUNS DATA BUILD=DIR...: runs each program at Lean's benchmark size, the builds interleaved, first
//! build = reference; medians of wall time, user instructions, peak memory; outputs compared.
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};
use std::time::Instant;
const P: &[(&str, &str)] = &[
    ("binarytrees", "21"), ("binarytrees_st", "21"), ("const_fold", "23"), ("deriv", "10"),
    ("hashmap", "11 10000"), ("ilean_roundtrip", "200000"), ("io_compute", ""), ("iterators", ""),
    ("liasolver", "liasolver.leq"), ("nat_repr", "15000"), ("parser", "Prelude.lean 50"),
    ("phashmap", "11 10000"), ("qsort", "400"), ("rbmap", "2000000"), ("rbmap_checkpoint", "2000000 1"),
    ("rbmap_checkpoint2", "2000000 10"), ("rbmap_fbip", "2000000"), ("rbmap_library", "2000000"),
    ("select", "400000"), ("sigmaIterator", "30000000"), ("treemap", "11 10000"), ("unionfind", "3000000"),
];
fn load() -> String { std::fs::read_to_string("/proc/loadavg").unwrap().split(' ').next().unwrap().to_string() }
// `measurement: NAME N s`, a program's own timing: the name stays, the number goes
fn answer(b: &[u8]) -> String {
    String::from_utf8_lossy(b).lines().map(|l| match l.strip_prefix("measurement: ") {
        Some(m) => format!("measurement: {}", m.split(' ').next().unwrap_or("")),
        None => l.to_string(),
    }).collect::<Vec<_>>().join("\n")
}
fn med(v: &[f64]) -> f64 { let mut v = v.to_vec(); v.sort_by(|a, b| a.total_cmp(b)); v[v.len() / 2] }
/// Runs `c` to its end: its output, exit code, seconds and peak memory (KiB).
fn run(mut c: Command) -> (Vec<u8>, i32, f64, i64) {
    let limit = libc_stack();
    unsafe { c.pre_exec(move || { limit(); Ok(()) }); }
    let t = Instant::now();
    let mut ch = c.stdin(Stdio::null()).stderr(Stdio::null()).stdout(Stdio::piped()).spawn().unwrap();
    let mut out = vec![];
    std::io::Read::read_to_end(ch.stdout.as_mut().unwrap(), &mut out).unwrap();
    let (mut st, mut ru) = (0i32, [0i64; 18]);
    unsafe { wait4(ch.id() as i32, &mut st, 0, &mut ru) };
    let e = t.elapsed().as_secs_f64();
    (out, if st & 0x7f == 0 { (st >> 8) & 0xff } else { 128 + (st & 0x7f) }, e, ru[4])
}
fn main() {
    // fb RUNS DATA NAME=DIR:LIBS...
    let a: Vec<String> = std::env::args().skip(1).collect();
    let runs: usize = a[0].parse().unwrap();
    std::env::set_current_dir(&a[1]).unwrap();
    let builds: Vec<(String, String, String)> = a[2..].iter().map(|s| {
        let (n, r) = s.split_once('=').unwrap(); let (d, l) = r.split_once(':').unwrap(); (n.into(), d.into(), l.into())
    }).collect();
    println!("program\tbuild\twall_s\twall_min\twall_max\tinstr\trss_mb\texit\tsame_output\tload_before\tload_after");
    for (p, args) in P {
        if std::env::var("FB_ONLY").is_ok_and(|o| !o.split(' ').any(|x| x == *p)) { continue; }
        let k = builds.len();
        let (mut w, mut ins, mut rss) = (vec![vec![]; k], vec![f64::NAN; k], vec![0i64; k]);
        let (mut out, mut code) = (vec![String::new(); k], vec![0; k]);
        let before = load();
        for r in 0..runs + 1 {
            for j in 0..k {
                let i = (j + r) % k;
                let exe = format!("{}/{p}", builds[i].1);
                let st = format!("/tmp/fb-{}.stat", std::process::id());
                // the first round, not timed, counts instructions; the others run the program alone
                let mut c = if r == 0 {
                    let mut c = Command::new("perf");
                    c.args(["stat", "-x,", "-e", "instructions:u", "-o", &st, "--"]).arg(&exe); c
                } else { Command::new(&exe) };
                c.args(args.split_whitespace()).env("LD_LIBRARY_PATH", &builds[i].2);
                let (o, x, e, m) = run(c);
                if x != 0 { code[i] = x; }
                if r == 0 {
                    out[i] = answer(&o);
                    let s = std::fs::read_to_string(&st).unwrap_or_default();
                    ins[i] = s.lines().find(|l| l.contains("instructions")).and_then(|l| l.split(',').next()).and_then(|v| v.parse().ok()).unwrap_or(f64::NAN);
                    continue;
                }
                if answer(&o) != out[i] { out[i].push_str("\n(varies)"); }
                w[i].push(e); rss[i] = rss[i].max(m);
            }
        }
        let after = load();
        for i in 0..k {
            let lo = w[i].iter().cloned().fold(f64::MAX, f64::min); let hi = w[i].iter().cloned().fold(0.0, f64::max);
            println!("{p}\t{}\t{:.4}\t{lo:.4}\t{hi:.4}\t{:.0}\t{:.1}\t{}\t{}\t{before}\t{after}", builds[i].0, med(&w[i]), ins[i], rss[i] as f64 / 1024.0, code[i], out[i] == out[0]);
        }
    }
}
unsafe extern "C" { fn getrlimit(r: i32, l: *mut [u64; 2]) -> i32; fn setrlimit(r: i32, l: *const [u64; 2]) -> i32; fn wait4(p: i32, s: *mut i32, o: i32, r: *mut [i64; 18]) -> i32; }
fn libc_stack() -> fn() { || unsafe { let mut l = [0u64; 2]; getrlimit(3, &mut l); l[0] = l[1]; setrlimit(3, &l); } }
