use slean_olean::image::{Image, Part, Ptr};
use slean_olean::writer::{Child, Compactor, ImageGraph};
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pack = slean_pack::adapter::open_mapped(std::path::Path::new(&a[1])).unwrap();
    let t = Instant::now();
    let part = Part::from_vec("image".into(), std::fs::read(&a[2]).unwrap()).unwrap();
    let img = Image::from_parts(vec![part]).unwrap();
    let infos = slean_pack::adapter::part_infos(&pack).unwrap();
    let parts: Vec<Ptr> = img.array(img.root()).unwrap().collect();
    assert_eq!(parts.len(), infos.len());
    println!("read in {:?}: {} parts", t.elapsed(), parts.len());
    // chains as files_of has them
    let mut chains: Vec<Vec<usize>> = Vec::new();
    for (i, p) in infos.iter().enumerate() {
        if chains.is_empty() || p.level == 0 || p.level == 3 {
            chains.push(Vec::new());
        }
        chains.last_mut().unwrap().push(i);
    }
    let t = Instant::now();
    let digests: Vec<Vec<([u8; 32], usize)>> =
        slean_base::concurrency::par_map(chains.len(), |c| {
            let chain = &chains[c];
            let mut comp = Compactor::new(infos[chain[0]].base_addr);
            comp.share_mpz = true;
            let g = ImageGraph { img: &img };
            chain
                .iter()
                .map(|&i| {
                    let p = &infos[i];
                    let b = comp
                        .write_part(
                            &g,
                            Child::Obj(parts[i]),
                            &p.lean_version,
                            &p.githash,
                            p.flags,
                            p.version,
                        )
                        .unwrap();
                    (*blake3::hash(&b).as_bytes(), b.len())
                })
                .collect()
        });
    let digests: Vec<_> = digests.into_iter().flatten().collect();
    println!(
        "image's files in {:?}: {} bytes",
        t.elapsed(),
        digests.iter().map(|d| d.1).sum::<usize>()
    );
    let t = Instant::now();
    let (mut i, mut bad) = (0, 0);
    slean_pack::adapter::for_each_module_file(&pack, |p, b| {
        if digests[i] != (*blake3::hash(&b).as_bytes(), b.len()) {
            bad += 1;
            if bad < 10 {
                println!(
                    "part {i} level {} of module {} differs: {} against {} bytes",
                    p.level,
                    p.module,
                    digests[i].1,
                    b.len()
                );
            }
        }
        i += 1;
        Ok(())
    })
    .unwrap();
    println!(
        "pack's files in {:?}: {i} compared, {bad} differ",
        t.elapsed()
    );
}
