//! Content hashes for cache keys and structural term hashes (XXH3, 128 bits).
//!
//! Nothing here is adversarial: the hashes key caches of results that the oracle computed
//! itself, so a fast non-cryptographic hash is enough.

use std::fs::File;
use std::io::Read;
use std::path::Path;
use xxhash_rust::xxh3::{Xxh3, xxh3_128};

/// A 128-bit hash.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct H(pub u128);

impl H {
    pub fn hex(self) -> String {
        format!("{:032x}", self.0)
    }
}

/// Hash of a byte string.
pub fn bytes(b: &[u8]) -> H {
    H(xxh3_128(b))
}

/// Hash of a file's contents.
pub fn file(path: &Path) -> Result<H, String> {
    let mut f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Xxh3::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(H(h.digest128()))
}

/// Builds a key from typed parts. Every part is length-prefixed, so different sequences of
/// parts never produce the same byte stream.
#[derive(Default)]
pub struct KeyBuilder {
    buf: Vec<u8>,
}

impl KeyBuilder {
    pub fn new(namespace: &str) -> Self {
        let mut k = KeyBuilder::default();
        k.str(namespace);
        k
    }

    pub fn str(&mut self, s: &str) -> &mut Self {
        self.raw(s.as_bytes())
    }

    pub fn raw(&mut self, b: &[u8]) -> &mut Self {
        self.buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
        self.buf.extend_from_slice(b);
        self
    }

    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.raw(&v.to_le_bytes())
    }

    pub fn hash(&mut self, h: H) -> &mut Self {
        self.raw(&h.0.to_le_bytes())
    }

    /// The contents of a file, or a marker for a missing file (a missing optional input,
    /// such as an absent `.out.expected`, is part of the key too).
    pub fn file(&mut self, path: &Path) -> Result<&mut Self, String> {
        if path.exists() {
            let h = file(path)?;
            self.str("file");
            Ok(self.hash(h))
        } else {
            Ok(self.str("missing"))
        }
    }

    pub fn finish(&self) -> H {
        bytes(&self.buf)
    }
}

/// A small buffer hashed into one `H`, for structural hashes of term nodes.
#[derive(Default)]
pub struct NodeHasher {
    buf: Vec<u8>,
}

impl NodeHasher {
    pub fn start(&mut self, tag: u8) -> &mut Self {
        self.buf.clear();
        self.buf.push(tag);
        self
    }

    pub fn u8(&mut self, v: u8) -> &mut Self {
        self.buf.push(v);
        self
    }

    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.buf.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub fn h(&mut self, h: H) -> &mut Self {
        self.buf.extend_from_slice(&h.0.to_le_bytes());
        self
    }

    pub fn str(&mut self, s: &str) -> &mut Self {
        self.u64(s.len() as u64);
        self.buf.extend_from_slice(s.as_bytes());
        self
    }

    pub fn finish(&self) -> H {
        bytes(&self.buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_parts_are_length_prefixed() {
        let a = KeyBuilder::new("t").str("ab").str("c").finish();
        let b = KeyBuilder::new("t").str("a").str("bc").finish();
        assert_ne!(a, b);
        let c = KeyBuilder::new("t").str("ab").str("c").finish();
        assert_eq!(a, c);
    }
}
