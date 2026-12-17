//! Lean module `Lean.Shell`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Shell.0.Lean.ShellComponent")]
pub enum ShellComponent {
    Frontend,
    Watchdog,
    Worker,
}

#[lean_obj::lean_struct("_private.Lean.Shell.0.Lean.ShellOptions")]
pub struct ShellOptions {
    lean_opts: crate::lean::data::options::Options,
    forwarded_args: lean_obj::LArray<lean_obj::LString>,
    #[lean(scalar = u8)]
    component: ShellComponent,
    print_prefix: bool,
    print_lib_dir: bool,
    use_stdin: bool,
    only_deps: bool,
    only_src_deps: bool,
    deps_json: bool,
    opts: crate::lean::data::options::Options,
    trust_level: u32,
    num_threads: u32,
    #[lean("rootDir?")]
    root_dir_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("setupFileName?")]
    setup_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("oleanFileName?")]
    olean_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("ileanFileName?")]
    ilean_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("cFileName?")]
    c_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("bcFileName?")]
    bc_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    json_output: bool,
    error_on_kinds: lean_obj::LArray<crate::init::prelude::Name>,
    print_stats: bool,
    run: bool,
    #[lean("incrSaveFileName?")]
    incr_save_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("incrLoadFileName?")]
    incr_load_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("incrHeaderSaveFileName?")]
    incr_header_save_file_name_q: crate::Option<crate::init::system::file_path::FilePath>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ShellOptions;
}
