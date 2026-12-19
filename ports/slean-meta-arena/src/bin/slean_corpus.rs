//! `slean-corpus`: replays a Step 3 call corpus through the reducer `Checker` (spec 027 FR24,
//! [`slean_meta_arena::corpus`]).

#![forbid(unsafe_code)]

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(slean_meta_arena::corpus::main(&args));
}
