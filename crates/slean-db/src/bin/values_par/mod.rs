//! Experiment: `slean-db values-par`, the walk of `values` in three phases so that hashing and
//! emitting run on every core, with the same first-occurrence ids and the same columns.
//!
//! - A, per module in parallel: each object's structural key, a 128-bit hash of its bytes
//!   without pointers and its children's keys (scalars as they are; a bignum's address too, so
//!   bignums stay unshared). Two objects get one key when `values` gives them one id.
//! - B, in closure order: the first occurrence of each key takes the next id.
//! - C, per module in parallel: the objects a module introduces are encoded into its own
//!   column buffers, which are then concatenated in module order.

use super::put_var;
use slean_olean::Ptr;
use slean_olean::closure::{mod_name, open_closure};
use slean_olean::image::{TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_STRING};
use std::path::PathBuf;
use std::time::Instant;

#[inline(always)]
fn mix(h: u64, v: u64) -> u64 {
    let m = (h ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    m ^ (m >> 29) ^ v.rotate_left(17)
}

#[derive(Clone, Copy, Default)]
struct Key(u64, u64);

impl Key {
    #[inline(always)]
    fn add(&mut self, v: u64) {
        self.0 = mix(self.0, v);
        self.1 = mix(self.1.rotate_left(31) ^ 0x5851_f42d_4c95_7f2d, v);
    }
    fn get(self) -> u128 {
        u128::from(self.0) << 64 | u128::from(self.1)
    }
}

/// A child of an object: a scalar, or an object of the same module by its index.
#[derive(Clone, Copy)]
enum Kid {
    Scalar(u64),
    Obj(u32),
}

struct ModA {
    /// Per object, in address order: its address, key and children (a range of `kids`).
    addrs: Vec<u64>,
    keys: Vec<u128>,
    kid_start: Vec<u32>,
    kids: Vec<Kid>,
}

fn slots_of(o: &slean_olean::image::Obj<'_>) -> slean_db::Result<(usize, usize, bool)> {
    // (first pointer slot, slot count, MPZ digits pointer)
    Ok(match o.tag() {
        0..=TAG_MAX_CTOR => (8, o.num_objs(), false),
        TAG_ARRAY => (24, o.array_len()?, false),
        TAG_MPZ => (16, 1, true),
        _ => (0, 0, false),
    })
}

fn phase_a(img: &slean_olean::Image) -> slean_db::Result<ModA> {
    let mut m = ModA {
        addrs: Vec::new(),
        keys: Vec::new(),
        kid_start: Vec::new(),
        kids: Vec::new(),
    };
    let mut index: rustc_hash::FxHashMap<u64, u32> = Default::default();
    for part in img.parts() {
        let range = part.object_range();
        let mut addr = range.start;
        while addr < range.end {
            let o = img.obj(Ptr(addr))?;
            let size = o.aligned_size();
            let b = o.bytes();
            let (first, n, _) = slots_of(&o)?;
            let mut k = Key(0x243f_6a88_85a3_08d3, 0x1319_8a2e_0370_7344);
            // The bytes without the pointer slots, eight at a time (the tail padded).
            let word = |k: &mut Key, s: &[u8]| {
                let mut c = s.chunks_exact(8);
                for w in &mut c {
                    k.add(u64::from_le_bytes(w.try_into().unwrap()));
                }
                let r = c.remainder();
                if !r.is_empty() {
                    let mut t = [0u8; 8];
                    t[..r.len()].copy_from_slice(r);
                    k.add(u64::from_le_bytes(t) ^ (r.len() as u64) << 56);
                }
            };
            let end_slots = first + 8 * n;
            if n > 0 && end_slots <= b.len() {
                word(&mut k, &b[..first]);
                word(&mut k, &b[end_slots..]);
            } else {
                word(&mut k, b);
            }
            k.add(b.len() as u64);
            m.kid_start.push(m.kids.len() as u32);
            for c in o.children() {
                if c.is_scalar() {
                    k.add(1);
                    k.add(c.0);
                    m.kids.push(Kid::Scalar(c.0));
                } else {
                    let i = *index.get(&c.0).ok_or_else(|| {
                        slean_db::Error::Corrupt(format!("{c:?}: not an earlier object"))
                    })?;
                    let kk = m.keys[i as usize];
                    k.add(2);
                    k.add(kk as u64);
                    k.add((kk >> 64) as u64);
                    m.kids.push(Kid::Obj(i));
                }
            }
            if o.tag() == TAG_MPZ {
                k.add(addr);
            }
            index.insert(addr, m.addrs.len() as u32);
            m.addrs.push(addr);
            m.keys.push(k.get());
            addr += size as u64;
        }
    }
    m.kid_start.push(m.kids.len() as u32);
    Ok(m)
}

/// A module's share of the columns.
#[derive(Default)]
struct ModC {
    stream: Vec<u8>,
    cols: [Vec<u8>; 3],
    derived: usize,
}

pub(crate) fn cmd_values_par(args: &[String]) -> slean_db::Result<()> {
    use rayon::prelude::*;
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = slean_db::native::search_path(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect(),
    );
    let t0 = Instant::now();
    let closure = open_closure(&search, &roots)?;
    let t_open = t0.elapsed();
    // A.
    let t = Instant::now();
    let mods: Vec<ModA> = closure
        .par_iter()
        .map(|m| phase_a(&m.image))
        .collect::<slean_db::Result<_>>()?;
    let t_a = t.elapsed();
    // B.
    let t = Instant::now();
    let total: usize = mods.iter().map(|m| m.keys.len()).sum();
    let mut table: rustc_hash::FxHashMap<u128, u32> = Default::default();
    table.reserve(total);
    let mut next: u32 = 0;
    // Per module: each object's id, and the first id the module introduced.
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(mods.len());
    let mut firsts: Vec<u32> = Vec::with_capacity(mods.len());
    for m in &mods {
        firsts.push(next);
        let v: Vec<u32> = m
            .keys
            .iter()
            .map(|&k| {
                *table.entry(k).or_insert_with(|| {
                    next += 1;
                    next - 1
                })
            })
            .collect();
        ids.push(v);
    }
    drop(table);
    let t_b = t.elapsed();
    // C.
    let t = Instant::now();
    let outs: Vec<ModC> = (0..mods.len())
        .into_par_iter()
        .map(|mi| -> slean_db::Result<ModC> {
            let (m, img, mids) = (&mods[mi], &closure[mi].image, &ids[mi]);
            let mut out = ModC::default();
            // The ids this module introduces, in order: an object is new when its id is the
            // next one not yet emitted.
            let mut want = firsts[mi];
            let end = firsts.get(mi + 1).copied().unwrap_or(next);
            for (i, &id) in mids.iter().enumerate() {
                if id != want || want >= end {
                    continue;
                }
                want += 1;
                let o = img.obj(Ptr(m.addrs[i]))?;
                let mut code = 0u8;
                let mut enc: Vec<u8> = vec![o.tag()];
                match o.tag() {
                    0..=TAG_MAX_CTOR => {
                        enc.push(o.other());
                        let s = o.scalars();
                        let mut from = 0;
                        if s.len() >= 8 {
                            let w = u64::from_le_bytes(s[..8].try_into().unwrap());
                            if let Some(&(c, _)) =
                                super::derivable(img, &o).iter().find(|(_, v)| *v == w)
                            {
                                code = c;
                                from = 8;
                                out.derived += 1;
                            }
                        }
                        enc.extend_from_slice(&s[from..]);
                    }
                    TAG_ARRAY => put_var(&mut enc, o.array_len()? as u64),
                    TAG_STRING => enc.extend_from_slice(o.str()?.as_bytes()),
                    _ => {
                        // As `values`: the bytes after the header, pointers removed.
                        let b = o.bytes();
                        let (first, n, _) = slots_of(&o)?;
                        let mut body: Vec<u8> = b.to_vec();
                        if n > 0 && first + 8 * n <= body.len() {
                            body.drain(first..first + 8 * n);
                        }
                        enc.extend_from_slice(&body[8.min(body.len())..]);
                    }
                }
                put_var(&mut out.stream, (enc.len() as u64) << 5 | u64::from(code));
                out.stream.extend_from_slice(&enc);
                put_var(&mut out.cols[0], (enc.len() as u64) << 5 | u64::from(code));
                out.cols[1].extend_from_slice(&enc);
                let ks = &m.kids[m.kid_start[i] as usize..m.kid_start[i + 1] as usize];
                for k in ks {
                    match *k {
                        Kid::Scalar(v) => {
                            put_var(&mut out.stream, v << 1 | 1);
                            put_var(&mut out.cols[2], v << 1 | 1);
                        }
                        Kid::Obj(j) => {
                            let v = u64::from(mids[j as usize]);
                            put_var(&mut out.stream, (u64::from(id) - v) << 1);
                            put_var(&mut out.cols[2], (u64::from(id) - v) << 1);
                        }
                    }
                }
            }
            Ok(out)
        })
        .collect::<slean_db::Result<_>>()?;
    let t_c = t.elapsed();
    let t = Instant::now();
    let mut stream = Vec::new();
    let mut cols: [Vec<u8>; 3] = Default::default();
    let mut derived = 0;
    for o in &outs {
        stream.extend_from_slice(&o.stream);
        for (c, oc) in cols.iter_mut().zip(&o.cols) {
            c.extend_from_slice(oc);
        }
        derived += o.derived;
    }
    let bufs: Vec<&[u8]> = vec![&stream, &cols[0], &cols[1], &cols[2]];
    let z: Vec<usize> = bufs
        .par_iter()
        .map(|b| {
            zstd::bulk::compress(*b, 1)
                .expect("zstd compresses a buffer")
                .len()
        })
        .collect();
    let t_z = t.elapsed();
    let objects: usize = mods.iter().map(|m| m.keys.len()).sum();
    println!(
        "{} modules: {objects} objects, {next} distinct ({:.1}%), {derived} with a derived field",
        closure.len(),
        100.0 * f64::from(next) / objects as f64
    );
    println!(
        "in columns (lengths, bodies, references): {} + {} + {} = {} bytes zstd",
        z[1],
        z[2],
        z[3],
        z[1] + z[2] + z[3]
    );
    println!(
        "pointer-free encoding: {} bytes raw, {} bytes zstd; stream fxhash {:016x}",
        stream.len(),
        z[0],
        {
            use std::hash::Hasher;
            let mut h = rustc_hash::FxHasher::default();
            h.write(&stream);
            h.finish()
        }
    );
    println!(
        "phases: open {:.2} s, A (keys, parallel) {:.2} s, B (ids) {:.2} s, C (emit, parallel) {:.2} s, zstd (parallel) {:.2} s",
        t_open.as_secs_f64(),
        t_a.as_secs_f64(),
        t_b.as_secs_f64(),
        t_c.as_secs_f64(),
        t_z.as_secs_f64()
    );
    Ok(())
}
