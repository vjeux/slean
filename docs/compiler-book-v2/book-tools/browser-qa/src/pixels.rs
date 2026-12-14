//! Decode Chrome's actual non-interlaced 8-bit RGB(A) PNGs. Hashing compressed bytes
//! alone does not tell us whether the viewport is blank or the two themes differ.
use super::*;
use std::io::Read;
pub struct Pixels {
    pub w: usize,
    pub h: usize,
    pub rgb: Vec<[u8; 3]>,
}
fn u32be(b: &[u8]) -> usize {
    u32::from_be_bytes(b[..4].try_into().unwrap()) as usize
}
fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let (a, b, c) = (a as i32, b as i32, c as i32);
    let p = a + b - c;
    let (x, y, z) = ((p - a).abs(), (p - b).abs(), (p - c).abs());
    if x <= y && x <= z {
        a as u8
    } else if y <= z {
        b as u8
    } else {
        c as u8
    }
}
impl Pixels {
    pub fn load(bytes: &[u8]) -> R<Self> {
        if !bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
            return Err("not PNG".into());
        }
        let (mut w, mut h, mut bpp) = (0, 0, 0);
        let mut stream = Vec::new();
        let mut chunks = &bytes[8..];
        while chunks.len() >= 12 {
            let n = u32be(chunks);
            if n > chunks.len() - 12 {
                return Err("truncated PNG chunk".into());
            }
            let data = &chunks[8..8 + n];
            match &chunks[4..8] {
                b"IHDR" => {
                    if n != 13 || data[8] != 8 || data[10..13] != [0; 3] {
                        return Err("unsupported PNG header".into());
                    }
                    w = u32be(data);
                    h = u32be(&data[4..]);
                    bpp = match data[9] {
                        2 => 3,
                        6 => 4,
                        _ => return Err("not RGB(A)".into()),
                    }
                }
                b"IDAT" => stream.extend_from_slice(data),
                b"IEND" => break,
                _ => (),
            }
            chunks = &chunks[12 + n..];
        }
        if w == 0 || h == 0 || w > 4096 || h > 8192 || bpp == 0 {
            return Err("bad geometry".into());
        }
        let stride = w * bpp;
        let n = (stride + 1) * h;
        let mut buf = Vec::new();
        flate2::read::ZlibDecoder::new(&stream[..])
            .take((n + 1) as u64)
            .read_to_end(&mut buf)?;
        if buf.len() != n {
            return Err("bad decompressed length".into());
        }
        let mut prev = vec![0u8; stride];
        let mut rgb = Vec::with_capacity(w * h);
        for row in buf.chunks_exact_mut(stride + 1) {
            let k = row[0];
            let row = &mut row[1..];
            for i in 0..stride {
                let a = if i >= bpp { row[i - bpp] } else { 0 };
                let b = prev[i];
                let c = if i >= bpp { prev[i - bpp] } else { 0 };
                row[i] = row[i].wrapping_add(match k {
                    0 => 0,
                    1 => a,
                    2 => b,
                    3 => ((a as u16 + b as u16) / 2) as u8,
                    4 => paeth(a, b, c),
                    _ => return Err("unknown PNG filter".into()),
                });
            }
            rgb.extend(row.chunks_exact(bpp).map(|px| [px[0], px[1], px[2]]));
            prev.copy_from_slice(row);
        }
        Ok(Self { w, h, rgb })
    }
    pub fn stats(&self) -> Value {
        let mut bins = [0usize; 256];
        let mut edge = 0;
        for (i, &[r, g, b]) in self.rgb.iter().enumerate() {
            let y = (54 * r as usize + 183 * g as usize + 19 * b as usize) >> 8;
            bins[y] += 1;
            if i % self.w != 0 && diff(self.rgb[i - 1], [r, g, b]) > 32 {
                edge += 1
            }
        }
        let mut s = 0;
        let median = bins
            .iter()
            .position(|&n| {
                s += n;
                s > self.rgb.len() / 2
            })
            .unwrap();
        json!({"medianLuma":median,"lumaLevels":bins.iter().filter(|x|**x>0).count(),"highContrastHorizontalEdges":edge,"w":self.w,"h":self.h})
    }
    pub fn changed(&self, other: &Self) -> R<f64> {
        if (self.w, self.h) != (other.w, other.h) {
            return Err("theme image dimensions differ".into());
        }
        Ok(self
            .rgb
            .iter()
            .zip(&other.rgb)
            .filter(|(a, b)| diff(**a, **b) > 40)
            .count() as f64
            / self.rgb.len() as f64)
    }
}
fn diff(a: [u8; 3], b: [u8; 3]) -> u8 {
    (0..3).map(|i| a[i].abs_diff(b[i])).max().unwrap()
}
