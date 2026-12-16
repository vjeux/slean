//! `Init.Prelude`, `Init.Core`, `Init.Meta.*`, Init's containers, strings and formatting
//! (`Init.Data.{Array,List,String,Char,Option,Format,Repr,Hashable,ByteArray,Random,...}`) and
//! `Std.Data.*` (frontend lane; spec 002 FR29). One file per Lean module at its lean-calls path
//! (`init/prelude.rs`, `init/meta/defs.rs`, `lean_std/data/hash_map/basic.rs`), its declarations in
//! `ports.txt`'s `core_data` section.

pub mod init;
pub mod lean_std;
