//! Lean module `Init.System.IO`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("IO.FS.DirEntry")]
#[derive(LeanRepr)]
pub struct DirEntry {
    root: crate::init::system::file_path::FilePath,
    file_name: lean_obj::LString,
}

#[lean_obj::lean_enum("IO.FS.FileType")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(Elim))]
pub enum FileType {
    Dir,
    File,
    Symlink,
    Other,
}

#[lean_obj::lean_struct("IO.FS.Metadata")]
#[derive(LeanRepr)]
#[lean(borrowed(Repr))]
pub struct Metadata {
    accessed: SystemTime,
    modified: SystemTime,
    byte_size: u64,
    #[lean(scalar = u8)]
    r#type: FileType,
    num_links: u64,
}

#[lean_obj::lean_struct("IO.FS.Stream")]
pub struct Stream {
    flush: lean_obj::Obj,
    read: lean_obj::Obj,
    write: lean_obj::Obj,
    get_line: lean_obj::Obj,
    put_str: lean_obj::Obj,
    is_tty: lean_obj::Obj,
}

#[lean_obj::lean_struct("IO.FS.Stream.Buffer")]
pub struct Buffer {
    data: crate::ByteArray,
    pos: lean_obj::Nat,
}

#[lean_obj::lean_struct("IO.FS.SystemTime")]
#[derive(LeanBEq, LeanRepr, LeanInhabited, LeanOrd)]
#[lean(borrowed(Repr))]
#[lean(default = <SystemTime as SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32))]
pub struct SystemTime {
    sec: lean_obj::Int,
    nsec: u32,
}

#[lean_obj::lean_struct(
    "IO.Process.Child",
    ctor = "_private.Init.System.IO.0.IO.Process.Child.mk"
)]
pub struct Child {
    stdin: lean_obj::Obj,
    stdout: lean_obj::Obj,
    stderr: lean_obj::Obj,
}

#[lean_obj::lean_struct("IO.Process.Output")]
pub struct Output {
    exit_code: u32,
    stdout: lean_obj::LString,
    stderr: lean_obj::LString,
}

#[lean_obj::lean_struct("IO.Process.BinOutput")]
pub struct BinOutput {
    exit_code: u32,
    stdout: crate::ByteArray,
    stderr: crate::ByteArray,
}

#[lean_obj::lean_struct("IO.Process.SpawnArgs")]
pub struct SpawnArgs {
    to_stdio_config: StdioConfig,
    cmd: lean_obj::LString,
    args: lean_obj::LArray<lean_obj::LString>,
    cwd: crate::Option<crate::init::system::file_path::FilePath>,
    env: lean_obj::LArray<crate::Prod<lean_obj::LString, crate::Option<lean_obj::LString>>>,
    inherit_env: bool,
    setsid: bool,
}

#[lean_obj::lean_enum("IO.Process.Stdio")]
#[lean(skip(Elim))]
pub enum Stdio {
    Piped,
    Inherit,
    Null,
}

#[lean_obj::lean_struct("IO.Process.StdioConfig")]
pub struct StdioConfig {
    #[lean(scalar = u8)]
    stdin: Stdio,
    #[lean(scalar = u8)]
    stdout: Stdio,
    #[lean(scalar = u8)]
    stderr: Stdio,
}

#[lean_obj::lean_enum("IO.TaskState")]
#[derive(LeanRepr, LeanInhabited, LeanOrd)]
#[lean(skip(Elim))]
#[lean(default = crate::init::system::io::TaskState::Waiting)]
pub enum TaskState {
    Waiting,
    Running,
    Finished,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DirEntry;
    pub struct Metadata;
    pub struct Stream;
    pub struct Buffer;
    pub struct SystemTime;
    pub struct Child;
    pub struct Output;
    pub struct BinOutput;
    pub struct SpawnArgs;
    pub struct StdioConfig;
}
