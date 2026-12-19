//! The part of the `byteorder` crate leangz uses: little-endian integers read from a reader,
//! written to a writer, and written into a buffer.

use std::io::{self, Read, Write};

/// Little endian, the only order leangz uses.
pub enum LE {}

pub trait ByteOrder {
    fn write_u64(buf: &mut [u8], n: u64);
}

impl ByteOrder for LE {
    fn write_u64(buf: &mut [u8], n: u64) {
        buf[..8].copy_from_slice(&n.to_le_bytes())
    }
}

macro_rules! reads {
  ($($name:ident: $t:ty;)*) => {
    $(
      fn $name<B: ByteOrderLE>(&mut self) -> io::Result<$t> {
        let mut b = [0; size_of::<$t>()];
        self.read_exact(&mut b)?;
        Ok(<$t>::from_le_bytes(b))
      }
    )*
  };
}

macro_rules! writes {
  ($($name:ident: $t:ty;)*) => {
    $(
      fn $name<B: ByteOrderLE>(&mut self, n: $t) -> io::Result<()> { self.write_all(&n.to_le_bytes()) }
    )*
  };
}

/// The orders the readers and writers accept: little endian.
pub trait ByteOrderLE {}
impl ByteOrderLE for LE {}

pub trait ReadBytesExt: Read {
    fn read_u8(&mut self) -> io::Result<u8> {
        let mut b = [0; 1];
        self.read_exact(&mut b)?;
        Ok(b[0])
    }
    fn read_i8(&mut self) -> io::Result<i8> {
        Ok(self.read_u8()? as i8)
    }
    reads! {
      read_u16: u16;
      read_u32: u32;
      read_u64: u64;
      read_i16: i16;
      read_i32: i32;
      read_i64: i64;
    }
}
impl<R: Read + ?Sized> ReadBytesExt for R {}

pub trait WriteBytesExt: Write {
    fn write_u8(&mut self, n: u8) -> io::Result<()> {
        self.write_all(&[n])
    }
    writes! {
      write_u16: u16;
      write_u32: u32;
      write_u64: u64;
    }
}
impl<W: Write + ?Sized> WriteBytesExt for W {}
