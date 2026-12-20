//! spec 031 FR106: slean-lake's own reads of the world, which it makes natively rather than
//! through Lean's IO primitives (module headers, traces, hashes, the manifest), reported to the
//! plan's recorder as the primitives report theirs: slean-base's observed versions of std's
//! functions of the same names.

pub use slean_base::observe::{
    canonicalize, create_dir_all, deadline, exists, is_dir, is_file, metadata, mutate, open, read,
    read_dir_names, read_to_string, spawn, symlink_metadata, var_os,
};
