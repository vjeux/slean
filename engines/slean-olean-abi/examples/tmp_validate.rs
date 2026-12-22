fn main() {
    let p = std::env::args().nth(1).unwrap();
    let b = std::fs::read(&p).unwrap();
    let base = u64::from_le_bytes(b[80..88].try_into().unwrap());
    let t = std::time::Instant::now();
    let r = slean_olean_abi::validate::validate(
        &b[88..],
        base + 88,
        &[],
        slean_olean_abi::validate::Policy::DATA,
    );
    println!(
        "{} bytes at {base:#x}: {:?} in {:?}",
        b.len(),
        r.map(|s| s.heap_bytes()),
        t.elapsed()
    );
}
