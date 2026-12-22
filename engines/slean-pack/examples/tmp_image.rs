use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pack = slean_pack::adapter::open_mapped(std::path::Path::new(&a[1])).unwrap();
    let t = Instant::now();
    let image = slean_pack::core_image::CoreImage::of(&pack).unwrap();
    println!("laid out in {:?}: {} bytes", t.elapsed(), image.len());
    let t = Instant::now();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(&a[2])
        .unwrap();
    slean_olean::archive::set_len_reserved(&file, image.len()).unwrap();
    println!("file in {:?}", t.elapsed());
    let t = Instant::now();
    image
        .write(|at, b| slean_olean::archive::file_write_all_at(&file, b, at))
        .unwrap();
    println!("written in {:?}", t.elapsed());
    let t = Instant::now();
    let map = slean_olean::archive::map_readonly(std::path::Path::new(&a[2])).unwrap();
    let d = slean_pack::core_image::digest(map.as_ref());
    println!(
        "digest in {:?}: {}",
        t.elapsed(),
        d.iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
    let t = Instant::now();
    file.sync_all().unwrap();
    println!("synced in {:?}", t.elapsed());
}
