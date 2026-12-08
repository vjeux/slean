//! Interned names, universe levels and expressions.
//!
//! Every name, level and expression is identified by a 32-bit id and stored once
//! (hash-consing), with cached metadata (hash, loose bound variable range, flags).
//! Shared by the kernel, the olean reader, the knowledge database and the frontend.
