//! Client of slean's proof-state snapshot RPC (spec 032): an LSP connection to `lean --server`
//! ([`lsp`]), a session with one open document and the snapshot methods ([`session`]), holes
//! and splicing ([`holes`]), and the `slean snapshot` command ([`cli`]). `cargo xtask snapshot`
//! (benchmarks and end-to-end tests) builds on it. [`batch`] holds `slean verify-batch`'s
//! input handling (spec 033).

#![forbid(unsafe_code)]

pub mod batch;
pub mod cli;
pub mod holes;
pub mod lsp;
pub mod session;
