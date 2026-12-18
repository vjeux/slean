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

/// The fields of [`Child`] (`IO.Process.Child`), borrowed.
pub struct ChildView<'a> {
    /// `stdin`
    pub stdin: &'a lean_obj::Obj,
    /// `stdout`
    pub stdout: &'a lean_obj::Obj,
    /// `stderr`
    pub stderr: &'a lean_obj::Obj,
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a ()>,
}

impl lean_obj::Kind for kinds::Child {
    type View<'a> = ChildView<'a>;
    fn view(o: &lean_obj::Obj) -> ChildView<'_> {
        let c = o
            .ctor()
            .filter(|c| c.tag() == 0 && c.num_objs() >= 3)
            .unwrap_or_else(|| panic!("Child: not a Child: {o:?}"));
        ChildView {
            stdin: <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(0)),
            stdout: <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(1)),
            stderr: <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(2)),
            _p: core::marker::PhantomData,
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.ctor().is_some_and(|c| c.tag() == 0 && c.num_objs() >= 3)
    }
}

/// `IO.Process.Child`
pub type Child = lean_obj::Lean<kinds::Child>;

/// Constructor, fields and updates of [`Child`].
pub trait ChildApi: Sized {
    /// `_private.Init.System.IO.0.IO.Process.Child.mk`
    fn mk(stdin: lean_obj::Obj, stdout: lean_obj::Obj, stderr: lean_obj::Obj) -> Self;
    /// `stdin`
    fn stdin(&self) -> &lean_obj::Obj;
    /// `stdout`
    fn stdout(&self) -> &lean_obj::Obj;
    /// `stderr`
    fn stderr(&self) -> &lean_obj::Obj;
}

impl ChildApi for Child {
    fn mk(stdin: lean_obj::Obj, stdout: lean_obj::Obj, stderr: lean_obj::Obj) -> Self {
        lean_obj::Lean::from_obj(
            lean_obj::Obj::new_ctor(
                0,
                [
                    lean_obj::Value::into_obj(stdin),
                    lean_obj::Value::into_obj(stdout),
                    lean_obj::Value::into_obj(stderr),
                ],
                0,
            )
            .finish(),
        )
    }
    fn stdin(&self) -> &lean_obj::Obj {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.num_objs() >= 3)
            .unwrap_or_else(|| panic!("Child: not a Child: {:?}", self.obj()));
        <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(0))
    }
    fn stdout(&self) -> &lean_obj::Obj {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.num_objs() >= 3)
            .unwrap_or_else(|| panic!("Child: not a Child: {:?}", self.obj()));
        <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(1))
    }
    fn stderr(&self) -> &lean_obj::Obj {
        let c = self
            .obj()
            .ctor()
            .filter(|c| c.tag() == 0 && c.num_objs() >= 3)
            .unwrap_or_else(|| panic!("Child: not a Child: {:?}", self.obj()));
        <lean_obj::Obj as lean_obj::Value>::cast_ref(c.field(2))
    }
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
