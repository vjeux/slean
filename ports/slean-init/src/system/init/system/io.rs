//! `Init.System.IO` (src/Init/System/IO.lean): the `IO` functions written in Lean over the
//! runtime's primitives (`@[extern]`, slean-rt's), which stay where they are.

use lean_obj::closure::{Closure, decode_est_out, est_out};
use lean_obj::ffi::{FromBoxed as _, IntoBoxed as _};
use lean_obj::{LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::init::data::to_string::basic::{ToString, ToStringApi as _};
use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io::{
    BinOutput, BinOutputApi as _, Buffer, BufferApi as _, Child, ChildApi as _, DirEntryApi as _,
    FileType, MetadataApi as _, Output, OutputApi as _, SpawnArgs, SpawnArgsApi as _, Stdio,
    StdioConfig, StdioConfigApi as _, Stream, StreamApi as _,
};
use lean_types::init::system::io_error::{Error, ErrorView};
use lean_types::init::system::st::Ref;
use lean_types::{ByteArray, List, ListApi as _, Option, OptionApi as _, Prod, ProdApi as _, Task};

type IoResult<T> = Result<T, Error>;

/// The closure of field `i` of a stream (`flush`, `read`, `write`, `getLine`, `putStr`, `isTty`).
fn field(s: &Stream, i: usize) -> &Closure {
    Closure::cast_ref(
        s.as_obj()
            .ctor()
            .expect("IO.FS.Stream: a structure")
            .field(i),
    )
}

/// An `IO` action's `EST.Out`, decoded.
fn io(r: Obj) -> IoResult<Obj> {
    decode_est_out(r).map_err(Error::from_obj)
}

/// `strm.putStr s`.
fn stream_put_str(strm: &Stream, s: LString) -> IoResult<()> {
    io(field(strm, 4).apply2(s.into_obj(), Obj::boxed(0))).map(drop)
}

/// `toString s` through a `ToString` instance.
fn to_string(inst: &ToString<Obj>, s: Obj) -> LString {
    LString::from_obj(Closure::cast_ref(inst.to_string()).apply1(s))
}

/// `s.push '\n'`.
fn with_newline(s: LString) -> LString {
    s.push('\n')
}

/// `IO.print s`: `toString s` on the current standard output.
#[lean_obj::lean_export("IO.print", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn print(inst: ToString<Obj>, s: Obj) -> IoResult<()> {
    let out = lean_types::externs::init::system::io::get_stdout();
    stream_put_str(&out, to_string(&inst, s))
}

/// `IO.println s`: `toString s` and a newline on the current standard output.
#[lean_obj::lean_export("IO.println", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn println(inst: ToString<Obj>, s: Obj) -> IoResult<()> {
    let out = lean_types::externs::init::system::io::get_stdout();
    stream_put_str(&out, with_newline(to_string(&inst, s)))
}

/// `IO.eprint s`: `toString s` on the current standard error.
#[lean_obj::lean_export("IO.eprint", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn eprint(inst: ToString<Obj>, s: Obj) -> IoResult<()> {
    let err = lean_types::externs::init::system::io::get_stderr();
    stream_put_str(&err, to_string(&inst, s))
}

/// `IO.eprintln s`: `toString s` and a newline on the current standard error.
#[lean_obj::lean_export("IO.eprintln", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn eprintln(inst: ToString<Obj>, s: Obj) -> IoResult<()> {
    let err = lean_types::externs::init::system::io::get_stderr();
    stream_put_str(&err, with_newline(to_string(&inst, s)))
}

/// `IO.FS.Stream.putStrLn strm s`: `s` and a newline.
#[lean_obj::lean_export("IO.FS.Stream.putStrLn", io, boxed)]
pub fn stream_put_str_ln(strm: Stream, s: LString) -> IoResult<()> {
    stream_put_str(&strm, with_newline(s))
}

/// `IO.FS.Handle.putStrLn h s`: `s` and a newline, in UTF-8.
#[lean_obj::lean_export("IO.FS.Handle.putStrLn", io, boxed)]
pub fn handle_put_str_ln(h: &Obj, s: LString) -> IoResult<()> {
    lean_types::externs::init::system::io::put_str(h, &with_newline(s)).map(drop)
}

/// `IO.hasFinished task` (BaseIO): whether the task's state is `finished`.
#[lean_obj::lean_export("IO.hasFinished", erased = [0], world, boxed, reads = threads, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn has_finished(task: &Task<Obj>) -> bool {
    lean_types::externs::init::system::io::get_task_state(task) == 2
}

/// `IO.mkRef a` (BaseIO): a fresh reference holding `a`.
#[lean_obj::lean_export("IO.mkRef", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn mk_ref(a: Obj) -> Obj {
    lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(a).into_obj()
}

/// `IO.sleep ms` (BaseIO): `dbgSleep ms`, the thread paused for `ms` milliseconds.
#[lean_obj::lean_export("IO.sleep", world, boxed)]
pub fn sleep(ms: u32) {
    slean_rt_core::task::sleep(ms);
}

/// `IO.addHeartbeats count` (BaseIO): the thread's heartbeat counter moved by `count`.
#[lean_obj::lean_export("IO.addHeartbeats", world, boxed)]
pub fn add_heartbeats(count: &Nat) {
    let n = lean_types::externs::init::system::io::get_num_heartbeats();
    drop(lean_types::externs::init::system::io::set_num_heartbeats(
        n.add(count),
    ));
}

/// `IO.FS.Stream.ofHandle h` (`@[export lean_stream_of_handle]`): a stream whose operations are
/// the handle's.
#[lean_obj::lean_export("IO.FS.Stream.ofHandle", symbol = "lean_stream_of_handle")]
pub fn of_handle(h: Obj) -> Stream {
    let unit = |r: IoResult<Obj>| est_out(r.map_err(Value::into_obj));
    let flush = Closure::from_fn_with(vec![h.clone()], 1, move |caps, _| {
        unit(lean_types::externs::init::system::io::flush(&caps[0]))
    });
    let read = Closure::from_fn_with(vec![h.clone()], 2, move |caps, mut args| {
        // a `USize` arrives boxed in a closure application (`lean_box_usize`)
        let n = usize::from_boxed(args[0].take());
        est_out(
            lean_types::externs::init::system::io::handle_read(&caps[0], n)
                .map(Value::into_obj)
                .map_err(Value::into_obj),
        )
    });
    let write = Closure::from_fn_with(vec![h.clone()], 2, move |caps, args| {
        unit(lean_types::externs::init::system::io::write(
            &caps[0],
            ByteArray::cast_ref(&args[0]),
        ))
    });
    let get_line = Closure::from_fn_with(vec![h.clone()], 1, move |caps, _| {
        est_out(
            lean_types::externs::init::system::io::get_line(&caps[0])
                .map(Value::into_obj)
                .map_err(Value::into_obj),
        )
    });
    let put_str = Closure::from_fn_with(vec![h.clone()], 2, move |caps, args| {
        unit(lean_types::externs::init::system::io::put_str(
            &caps[0],
            LString::cast_ref(&args[0]),
        ))
    });
    // `BaseIO Bool`: the value itself, no `EST.Out`
    let is_tty = Closure::from_fn_with(vec![h], 1, |caps, _| {
        Obj::boxed(lean_types::externs::init::system::io::is_tty(&caps[0]) as usize)
    });
    Stream::mk(
        flush.into_obj(),
        read.into_obj(),
        write.into_obj(),
        get_line.into_obj(),
        put_str.into_obj(),
        is_tty.into_obj(),
    )
}

/// `IO.userError msg`.
fn user_error(msg: &str) -> Error {
    super::io_error::user_error(LString::new(msg))
}

/// `String.fromUTF8? data`: Lean's own validation (`ByteArray.validateUTF8`).
fn from_utf8(data: ByteArray) -> std::option::Option<LString> {
    if lean_types::externs::init::data::string::basic::validate_utf8(&data) {
        Some(lean_types::externs::init::prelude::of_byte_array(data))
    } else {
        None
    }
}

/// `IO.FS.Mode.read` and `IO.FS.Mode.write`.
const MODE_READ: u8 = 0;
const MODE_WRITE: u8 = 1;

/// `IO.FS.Handle.readBinToEndInto h buf`: `buf` followed by the handle's bytes read 1024 at a time
/// until a read returns none.
#[lean_obj::lean_export("IO.FS.Handle.readBinToEndInto", io, boxed)]
pub fn read_bin_to_end_into(h: &Obj, buf: ByteArray) -> IoResult<ByteArray> {
    let mut acc: std::option::Option<Vec<u8>> = None;
    loop {
        let b = lean_types::externs::init::system::io::handle_read(h, 1024)?;
        let bytes = LByteArray::cast_ref(b.as_obj()).as_slice();
        if bytes.is_empty() {
            return Ok(match acc {
                None => buf,
                Some(v) => ByteArray::from_obj(LByteArray::from_slice(&v).into_obj()),
            });
        }
        acc.get_or_insert_with(|| LByteArray::cast_ref(buf.as_obj()).as_slice().to_vec())
            .extend_from_slice(bytes);
    }
}

/// `IO.FS.Handle.readBinToEnd h`: the handle's remaining bytes.
#[lean_obj::lean_export("IO.FS.Handle.readBinToEnd", io, boxed)]
pub fn read_bin_to_end(h: &Obj) -> IoResult<ByteArray> {
    read_bin_to_end_into(h, ByteArray::from_obj(LByteArray::new().into_obj()))
}

/// `IO.FS.Handle.readToEnd h`: the handle's remaining bytes as a UTF-8 string.
#[lean_obj::lean_export("IO.FS.Handle.readToEnd", io, boxed)]
pub fn handle_read_to_end(h: &Obj) -> IoResult<LString> {
    from_utf8(read_bin_to_end(h)?)
        .ok_or_else(|| user_error("Tried to read from handle containing non UTF-8 data."))
}

/// `IO.FS.readBinFile fname`: the file's bytes, read in one piece of its size when it has one,
/// then to its end.
#[lean_obj::lean_export("IO.FS.readBinFile", io, boxed)]
pub fn read_bin_file(fname: &FilePath) -> IoResult<ByteArray> {
    use slean_rt_core::observe::{Told, for_lean};
    let md = for_lean(Told::KindOrWhy, || {
        lean_types::externs::init::system::io::metadata(fname)
    });
    let size = md?.byte_size() as usize;
    let h = lean_types::externs::init::system::io::mk(fname, MODE_READ)?;
    let buf = if size > 0 {
        lean_types::externs::init::system::io::handle_read(&h, size)?
    } else {
        ByteArray::from_obj(LByteArray::new().into_obj())
    };
    read_bin_to_end_into(&h, buf)
}

/// `IO.FS.readFile fname`: the file's contents, which must be UTF-8.
#[lean_obj::lean_export("IO.FS.readFile", io, boxed)]
pub fn read_file(fname: &FilePath) -> IoResult<LString> {
    from_utf8(read_bin_file(fname)?).ok_or_else(|| {
        let text = LString::new("Tried to read file '").append_string(fname.to_string());
        super::io_error::user_error(text.append("' containing non UTF-8 data."))
    })
}

/// `IO.FS.writeFile fname content`: the file truncated and `content` written in UTF-8.
#[lean_obj::lean_export("IO.FS.writeFile", io, boxed)]
pub fn write_file(fname: &FilePath, content: &LString) -> IoResult<()> {
    let h = lean_types::externs::init::system::io::mk(fname, MODE_WRITE)?;
    lean_types::externs::init::system::io::put_str(&h, content).map(drop)
}

/// `IO.FS.writeBinFile fname content`: the file truncated and `content` written.
#[lean_obj::lean_export("IO.FS.writeBinFile", io, boxed)]
pub fn write_bin_file(fname: &FilePath, content: &ByteArray) -> IoResult<()> {
    let h = lean_types::externs::init::system::io::mk(fname, MODE_WRITE)?;
    lean_types::externs::init::system::io::write(&h, content).map(drop)
}

/// `System.FilePath.isDir p` (BaseIO): whether the path's metadata (through symlinks) says
/// directory.
#[lean_obj::lean_export("System.FilePath.isDir", world, boxed)]
pub fn is_dir(p: &FilePath) -> bool {
    slean_rt_core::observe::for_lean(slean_rt_core::observe::Told::Kind, || {
        lean_types::externs::init::system::io::metadata(p)
            .is_ok_and(|m| m.r#type() == FileType::Dir)
    })
}

/// `System.FilePath.pathExists p` (BaseIO): whether the path's metadata (through symlinks) can be
/// read, asked without its size (slean-rt's `path_exists`: a module part slean serves from a
/// `.slean`, spec 017 FR45, is not decoded for it; `path_exists_on_disk` serves none).
#[lean_obj::lean_export("System.FilePath.pathExists", world, boxed)]
pub fn path_exists(p: &FilePath) -> bool {
    slean_rt_core::io::path_exists(p.to_string().as_bytes())
}

/// `IO.appDir`: the real path of the directory of the running executable.
#[lean_obj::lean_export("IO.appDir", io, boxed)]
pub fn app_dir() -> IoResult<FilePath> {
    let p = lean_types::externs::init::system::io::app_path()?;
    let shown = p.to_string().clone();
    match super::file_path::parent(p).get().cloned() {
        Some(d) => lean_types::externs::init::system::io::real_path(d),
        None => {
            let text = LString::new("IO.appDir: unexpected filename '").append_string(&shown);
            Err(super::io_error::user_error(text.append("'")))
        }
    }
}

/// `EIO.toBaseIO` of an action's `EST.Out`: `Except.ok` of its value or `Except.error` of its
/// exception.
fn to_except(r: Obj) -> Obj {
    match decode_est_out(r) {
        Ok(v) => Except::<Obj, Obj>::ok(v).into_obj(),
        Err(e) => Except::<Obj, Obj>::error(e).into_obj(),
    }
}

/// `fun w => act.toBaseIO w`: `act` run, its result as an `Except` (a `BaseIO` closure).
fn to_base_io_closure(act: Obj) -> Closure {
    Closure::from_fn_with(vec![act], 1, |caps, _| {
        to_except(Closure::from_obj(caps[0].take()).into_apply1(Obj::boxed(0)))
    })
}

/// `fun a w => (f a).toBaseIO w` (a `BaseIO` closure).
fn map_to_base_io_closure(f: Obj) -> Closure {
    Closure::from_fn_with(vec![f], 2, |caps, mut args| {
        let a = args.remove(0);
        to_except(Closure::from_obj(caps[0].take()).into_apply2(a, Obj::boxed(0)))
    })
}

/// `EIO.asTask act prio` (BaseIO): `act.toBaseIO.asTask prio`, a task of its `Except`.
#[lean_obj::lean_export("EIO.asTask", erased = [0, 1], world, boxed, reads = threads, red_arg(x2, x3, void), red_arg_boxed)]
pub fn eio_as_task(act: Obj, prio: Nat) -> Task<Except<Obj, Obj>> {
    lean_types::externs::init::system::io::base_io_as_task(to_base_io_closure(act).into_obj(), prio)
}

/// `EIO.mapTask f t prio sync` (BaseIO): `BaseIO.mapTask (fun a => f a |>.toBaseIO) t prio sync`.
#[lean_obj::lean_export("EIO.mapTask", erased = [0, 1, 2], world, boxed, reads = threads, red_arg(x3, x4, x5, x6, void), red_arg_boxed)]
pub fn eio_map_task(f: Obj, t: Task<Obj>, prio: Nat, sync: bool) -> Task<Except<Obj, Obj>> {
    lean_types::externs::init::system::io::base_io_map_task(
        map_to_base_io_closure(f).into_obj(),
        t,
        prio,
        sync,
    )
}

/// `EIO.bindTask t f prio sync` (BaseIO): `BaseIO.bindTask t (fun a => f a |>.catchExceptions fun
/// e => return Task.pure (.error e)) prio sync`.
#[lean_obj::lean_export("EIO.bindTask", erased = [0, 1, 2], world, boxed, reads = threads, red_arg(x3, x4, x5, x6, void), red_arg_boxed)]
pub fn eio_bind_task(t: Task<Obj>, f: Obj, prio: Nat, sync: bool) -> Task<Except<Obj, Obj>> {
    let k = Closure::from_fn_with(vec![f], 2, |caps, mut args| {
        let f = Closure::from_obj(caps[0].take());
        match decode_est_out(f.into_apply2(args.remove(0), Obj::boxed(0))) {
            Ok(task) => task,
            Err(e) => Task::pure(Except::<Obj, Obj>::error(e).into_obj()).into_obj(),
        }
    });
    lean_types::externs::init::system::io::base_io_bind_task(t, k.into_obj(), prio, sync)
}

/// `EIO.chainTask t f prio sync`: `discard <| EIO.mapTask f t prio sync`.
#[lean_obj::lean_export("EIO.chainTask", erased = [0, 1], io, boxed, reads = threads, red_arg(x2, x3, x4, x5, void), red_arg_boxed)]
pub fn eio_chain_task(t: Task<Obj>, f: Obj, prio: Nat, sync: bool) -> Result<(), Obj> {
    drop(eio_map_task(f, t, prio, sync));
    Ok(())
}

/// `IO.asTask act prio` (BaseIO): `EIO.asTask act prio`.
#[lean_obj::lean_export("IO.asTask", erased = [0], world, boxed, reads = threads, red_arg(x1, x2, void), red_arg_boxed)]
pub fn io_as_task(act: Obj, prio: Nat) -> Task<Except<Error, Obj>> {
    Task::from_obj(eio_as_task(act, prio).into_obj())
}

/// `IO.mapTask f t prio sync` (BaseIO): `EIO.mapTask f t prio sync`.
#[lean_obj::lean_export("IO.mapTask", erased = [0, 1], world, boxed, reads = threads, red_arg(x2, x3, x4, x5, void), red_arg_boxed)]
pub fn io_map_task(f: Obj, t: Task<Obj>, prio: Nat, sync: bool) -> Task<Except<Error, Obj>> {
    Task::from_obj(eio_map_task(f, t, prio, sync).into_obj())
}

/// `IO.bindTask t f prio sync` (BaseIO): `EIO.bindTask t f prio sync`.
#[lean_obj::lean_export("IO.bindTask", erased = [0, 1], world, boxed, reads = threads, red_arg(x2, x3, x4, x5, void), red_arg_boxed)]
pub fn io_bind_task(t: Task<Obj>, f: Obj, prio: Nat, sync: bool) -> Task<Except<Error, Obj>> {
    Task::from_obj(eio_bind_task(t, f, prio, sync).into_obj())
}

/// `IO.chainTask t f prio sync`: `EIO.chainTask t f prio sync`.
#[lean_obj::lean_export("IO.chainTask", erased = [0], io, boxed, reads = threads, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn io_chain_task(t: Task<Obj>, f: Obj, prio: Nat, sync: bool) -> IoResult<()> {
    drop(eio_map_task(f, t, prio, sync));
    Ok(())
}

/// `BaseIO.chainTask t f prio sync` (BaseIO): `discard <| BaseIO.mapTask f t prio sync`.
#[lean_obj::lean_export("BaseIO.chainTask", erased = [0], world, boxed, reads = threads, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn base_io_chain_task(t: Task<Obj>, f: Obj, prio: Nat, sync: bool) {
    drop(lean_types::externs::init::system::io::base_io_map_task::<
        Obj,
        Obj,
    >(f, t, prio, sync));
}

/// `IO.waitAny' tasks` (BaseIO): the value of the first task to finish, with the other tasks.
#[lean_obj::lean_export("IO.waitAny'", erased = [0, 2], world, boxed, reads = threads, red_arg(x1, void), red_arg_boxed)]
pub fn wait_any_prime(tasks: List<Task<Obj>>) -> Prod<Obj, List<Task<Obj>>> {
    // `tasks.mapIdx fun i t => t.map (sync := true) fun a => (i, a)`
    let indexed: Vec<Task<Obj>> = tasks
        .iter()
        .enumerate()
        .map(|(i, t)| {
            let k = Closure::from_fn_with(
                vec![Nat::from_u64(i as u64).into_obj()],
                2,
                |caps, mut args| Prod::<Obj, Obj>::new(caps[0].take(), args[0].take()).into_obj(),
            );
            lean_types::externs::init::system::io::base_io_map_task(
                k.into_obj(),
                t.clone(),
                Nat::small(0),
                true,
            )
        })
        .collect();
    let first = lean_types::externs::init::system::io::wait_any(&List::from_vec(indexed));
    let p = Prod::<Nat, Obj>::cast_ref(&first);
    let i = p.fst().cut();
    let rest: Vec<Task<Obj>> = tasks
        .iter()
        .enumerate()
        .filter(|&(j, _)| i != j)
        .map(|(_, t)| t.clone())
        .collect();
    Prod::new(p.snd().clone(), List::from_vec(rest))
}

/// `IO.FS.Stream.readBinToEndInto s buf`: `buf` followed by the stream's bytes read 1024 at a time
/// until a read returns none.
#[lean_obj::lean_export("IO.FS.Stream.readBinToEndInto", io, boxed)]
pub fn stream_read_bin_to_end_into(s: Stream, buf: ByteArray) -> IoResult<ByteArray> {
    let mut acc: std::option::Option<Vec<u8>> = None;
    loop {
        let b = io(field(&s, 1).apply2(1024usize.into_boxed(), Obj::boxed(0)))?;
        let bytes = LByteArray::cast_ref(&b).as_slice();
        if bytes.is_empty() {
            return Ok(match acc {
                None => buf,
                Some(v) => ByteArray::from_obj(LByteArray::from_slice(&v).into_obj()),
            });
        }
        acc.get_or_insert_with(|| LByteArray::cast_ref(buf.as_obj()).as_slice().to_vec())
            .extend_from_slice(bytes);
    }
}

/// `IO.FS.Stream.readBinToEnd s`: the stream's remaining bytes.
#[lean_obj::lean_export("IO.FS.Stream.readBinToEnd", io, boxed)]
pub fn stream_read_bin_to_end(s: Stream) -> IoResult<ByteArray> {
    stream_read_bin_to_end_into(s, ByteArray::from_obj(LByteArray::new().into_obj()))
}

/// `IO.FS.Stream.lines s`: the stream's remaining lines, without their `\n` (or `\r\n`); a last
/// line without one is kept.
#[lean_obj::lean_export("IO.FS.Stream.lines", io, boxed)]
pub fn stream_lines(s: Stream) -> IoResult<LArray<LString>> {
    let mut lines: Vec<LString> = Vec::new();
    loop {
        let line = LString::from_obj(io(field(&s, 3).apply1(Obj::boxed(0)))?);
        let text = line.as_bytes();
        if text.is_empty() {
            break;
        }
        match text.strip_suffix(b"\n") {
            Some(l) => lines.push(line.part(0, l.strip_suffix(b"\r").unwrap_or(l).len())),
            None => {
                lines.push(line);
                break;
            }
        }
    }
    Ok(LArray::from_vec(lines))
}

/// `IO.FS.createDirAll p`: the directory and its missing parents created; a directory that
/// appears meanwhile (made by someone else) is no error. One that slean serves (spec 017 FR45) is missing.
#[lean_obj::lean_export("IO.FS.createDirAll", io, boxed)]
pub fn create_dir_all(p: FilePath) -> IoResult<()> {
    slean_rt_core::io::on_disk(|| make_all(p))
}

fn make_all(p: FilePath) -> IoResult<()> {
    if is_dir(&p) {
        return Ok(());
    }
    if let Some(parent) = super::file_path::parent(p.clone()).get().cloned() {
        make_all(parent)?;
    }
    match lean_types::externs::init::system::io::create_dir(&p) {
        Ok(_) => Ok(()),
        Err(_) if is_dir(&p) => Ok(()),
        Err(e) => Err(e),
    }
}

/// spec 010 FR94: the link that `p` is itself, if it's one, wherever that leads. (To the system a path with a separator
/// at its end is what the link leads to.)
pub fn link_itself(p: &FilePath) -> std::option::Option<FilePath> {
    let link = super::file_path::without_end_separators(p);
    let is = lean_types::externs::init::system::io::symlink_metadata(&link);
    is.is_ok_and(|m| m.r#type() == FileType::Symlink)
        .then_some(link)
}

/// `IO.FS.removeDirAll p`: the directory's entries removed (directories recursively), then the
/// directory. No link is followed, `p` itself neither (spec 010 FR94). What slean serves there (spec 017 FR45) goes with the
/// file that holds it.
#[lean_obj::lean_export("IO.FS.removeDirAll", io, boxed)]
pub fn remove_dir_all(p: &FilePath) -> IoResult<()> {
    slean_rt_core::io::on_disk(|| remove_all(p))
}

fn remove_all(p: &FilePath) -> IoResult<()> {
    if let Some(link) = link_itself(p) {
        return lean_types::externs::init::system::io::remove_file(&link).map(drop);
    }
    for ent in lean_types::externs::init::system::io::read_dir(p)?.iter() {
        // `DirEntry.path`: `root / fileName`
        let path =
            super::file_path::join(ent.root().clone(), FilePath::mk(ent.file_name().clone()));
        if lean_types::externs::init::system::io::symlink_metadata(&path)?.r#type() == FileType::Dir
        {
            remove_all(&path)?;
        } else {
            lean_types::externs::init::system::io::remove_file(&path)?;
        }
    }
    lean_types::externs::init::system::io::remove_dir(p).map(drop)
}

/// `Task.Priority.dedicated`.
const PRIORITY_DEDICATED: u64 = 9;

/// The value of a task of `IO.asTask`: its result, or its error rethrown.
fn task_result(t: &Task<Except<Error, Obj>>) -> IoResult<Obj> {
    match t.get().view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
    }
}

/// `IO.asTask (prio := .dedicated) act` over a Rust action.
fn dedicated_task(
    caps: Vec<Obj>,
    act: impl Fn(&[Obj]) -> IoResult<Obj> + Send + Sync + 'static,
) -> Task<Except<Error, Obj>> {
    let f = Closure::from_fn_with(caps, 1, move |caps, _| {
        est_out(act(caps).map_err(Value::into_obj))
    });
    io_as_task(f.into_obj(), Nat::from_u64(PRIORITY_DEDICATED))
}

/// A process of [`bin_output`]'s, started.
pub struct Started {
    /// The process, its standard input taken.
    child: Child,
    /// The task that writes its standard input.
    written: std::option::Option<Task<Except<Error, Obj>>>,
}

impl Started {
    /// The process's streams, its standard input taken (or null).
    fn stdio() -> StdioConfig {
        StdioConfig::mk(Stdio::Null, Stdio::Piped, Stdio::Piped)
    }

    /// `IO.Process.Child.pid`.
    pub fn pid(&self) -> u32 {
        lean_types::externs::init::system::io::child_pid(&Started::stdio(), &self.child)
    }
}

/// `IO.Process.binOutput args input?`: the process run to completion with its exit code and its
/// standard output and error as bytes, its standard input `input?` (or null). The input is
/// written on a task of its own while the output is read, so the child need not read all of it
/// (a write that finds the pipe closed, `resourceVanished` or Windows' `invalidArgument`, is no
/// error); write and read errors are thrown once the child has exited, in that order.
#[lean_obj::lean_export("IO.Process.binOutput", io, boxed)]
pub fn bin_output(args: SpawnArgs, input: Option<ByteArray>) -> IoResult<BinOutput> {
    bin_output_of(spawn_for_bin_output(args, input)?)
}

/// [`bin_output`]'s process, started.
fn spawn_for_bin_output(args: SpawnArgs, input: Option<ByteArray>) -> IoResult<Started> {
    let piped = |stdin| StdioConfig::mk(stdin, Stdio::Piped, Stdio::Piped);
    let (child, written) = match input.get() {
        Some(input) => {
            let args = args.with_to_stdio_config(piped(Stdio::Piped));
            let spawned = lean_types::externs::init::system::io::spawn(args)?;
            let p =
                lean_types::externs::init::system::io::take_stdin(&piped(Stdio::Piped), spawned)?;
            let (stdin, child) = (p.fst().clone(), p.snd().clone());
            // The task holds the only reference to `stdin`, so the child sees the end of its
            // input when the task finishes.
            let written = dedicated_task(vec![stdin, input.clone().into_obj()], |caps| {
                let input = ByteArray::cast_ref(&caps[1]);
                let r = lean_types::externs::init::system::io::write(&caps[0], input)
                    .and_then(|_| lean_types::externs::init::system::io::flush(&caps[0]));
                match r {
                    Ok(_) => Ok(Obj::boxed(0)),
                    Err(e) => match e.view() {
                        ErrorView::ResourceVanished { .. } | ErrorView::InvalidArgument { .. } => {
                            Ok(Obj::boxed(0))
                        }
                        _ => Err(e),
                    },
                }
            });
            (child, Some(written))
        }
        None => (
            lean_types::externs::init::system::io::spawn(
                args.with_to_stdio_config(piped(Stdio::Null)),
            )?,
            None,
        ),
    };
    Ok(Started { child, written })
}

/// What [`bin_output`]'s process wrote, once it ended.
fn bin_output_of(started: Started) -> IoResult<BinOutput> {
    let Started { child, written } = started;
    let stdout = dedicated_task(vec![child.stdout().clone()], |caps| {
        read_bin_to_end(&caps[0]).map(Value::into_obj)
    });
    // `child.stderr.readBinToEnd.toBaseIO`: its error is thrown after the others.
    let stderr = read_bin_to_end(child.stderr());
    let exit_code = lean_types::externs::init::system::io::child_wait(&Started::stdio(), &child)?;
    if let Some(written) = &written {
        task_result(written)?;
    }
    let stdout = ByteArray::from_obj(task_result(&stdout)?);
    Ok(BinOutput::mk(exit_code, stdout, stderr?))
}

/// `decodeOutput cmd stream bytes` (private): the bytes as UTF-8, else an error naming the
/// command and the stream.
#[lean_obj::lean_export("_private.Init.System.IO.0.IO.Process.decodeOutput", io, boxed)]
pub fn decode_output(cmd: &LString, stream: &LString, bytes: ByteArray) -> IoResult<LString> {
    from_utf8(bytes).ok_or_else(|| {
        let text = LString::new("process '").append_string(cmd);
        super::io_error::user_error(
            text.append("' wrote non-UTF-8 data to its ")
                .append_string(stream),
        )
    })
}

/// `IO.Process.output args input?`: `binOutput` with the input as UTF-8, its standard output and
/// error decoded (an error if either is not UTF-8).
#[lean_obj::lean_export("IO.Process.output", io, boxed)]
pub fn output(args: SpawnArgs, input: Option<LString>) -> IoResult<Output> {
    let cmd = args.cmd().clone();
    output_of(&cmd, spawn_for_output(args, input)?)
}

/// [`output`]'s process, started.
pub fn spawn_for_output(args: SpawnArgs, input: Option<LString>) -> IoResult<Started> {
    spawn_for_bin_output(args, utf8_input(input))
}

/// What [`output`]'s process ([`spawn_for_output`] of the command `cmd`) wrote, once it ended.
pub fn output_of(cmd: &LString, started: Started) -> IoResult<Output> {
    let out = bin_output_of(started)?;
    let stdout = decode_output(cmd, &LString::new("standard output"), out.stdout().clone())?;
    let stderr = decode_output(cmd, &LString::new("standard error"), out.stderr().clone())?;
    Ok(Output::mk(out.exit_code(), stdout, stderr))
}

/// `input?.map (·.toUTF8)`.
fn utf8_input(input: Option<LString>) -> Option<ByteArray> {
    match input.get() {
        Some(s) => Option::some(lean_types::externs::init::prelude::string_to_byte_array(
            s.clone(),
        )),
        None => Option::none(),
    }
}

/// `IO.Process.run args input?`: the process's standard output, decoded, when it exits with code
/// 0; otherwise an error with its standard error (invalid UTF-8 replaced by `U+FFFD`).
#[lean_obj::lean_export("IO.Process.run", io, boxed)]
pub fn run(args: SpawnArgs, input: Option<LString>) -> IoResult<LString> {
    let cmd = args.cmd().clone();
    let out = bin_output(args, utf8_input(input))?;
    if out.exit_code() != 0 {
        let stderr = crate::core_data::init::data::string::lossy::from_utf8_lossy(
            LByteArray::cast_ref(out.stderr().as_obj()).as_slice(),
        );
        let why = format!("' exited with code {}\nstderr:\n", out.exit_code());
        let text = LString::new("process '").append_string(&cmd);
        return Err(super::io_error::user_error(
            text.append(&why).append_string(&stderr),
        ));
    }
    decode_output(&cmd, &LString::new("standard output"), out.stdout().clone())
}

/// A closure of `IO.FS.Stream.ofBuffer`'s over the buffer's reference: one Lean object, since
/// `f` is a function item (`Closure::from_fn_with` boxes nothing for a closure without data) and
/// the capture an array, as every `withIsolatedStreams` makes six of them (each Lake job step's
/// `withLoggedIO` one stream: spec 031 FR85 step 2.3).
fn buffer_closure(
    r: &Obj,
    arity: usize,
    f: impl Fn(&[Obj], &[Obj]) -> Obj + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn_with([r.clone()], arity, move |caps, args| f(caps, &args)).into_obj()
}

/// The buffer's reference, a buffer closure's capture.
fn buffer_ref(caps: &[Obj]) -> &Ref<Obj, Buffer> {
    Ref::<Obj, Buffer>::cast_ref(&caps[0])
}

/// `r.modifyGet f` on a buffer's reference: the buffer taken out, `f` applied, the new buffer put
/// back and the value returned.
fn modify_get_buffer(r: &Ref<Obj, Buffer>, f: impl FnOnce(Buffer) -> (Obj, Buffer)) -> Obj {
    let b = lean_types::externs::init::system::st::r_ref_take(r);
    let (v, b) = f(b);
    drop(lean_types::externs::init::system::st::r_ref_put_(r, b));
    v
}

/// `{ b with data := data.copySlice 0 b.data b.pos data.size false, pos := b.pos + data.size }`:
/// `data` written at the buffer's position (the capacity doubling as it grows).
fn write_buffer(b: Buffer, data: &ByteArray) -> Buffer {
    let n = Nat::from_u64(LByteArray::cast_ref(data.as_obj()).len() as u64);
    let pos = b.pos().clone();
    let old = b.data().clone();
    drop(b);
    let new = lean_types::externs::init::data::byte_array::basic::copy_slice(
        data,
        Nat::small(0),
        old,
        pos.clone(),
        n.clone(),
        false,
    );
    Buffer::mk(new, pos.add(&n))
}

/// `IO.FS.Stream.ofBuffer r`: a stream that reads and writes the buffer in `r` at its position.
#[lean_obj::lean_export("IO.FS.Stream.ofBuffer")]
pub fn of_buffer(r: Obj) -> Stream {
    fn flush(_: &[Obj], _: &[Obj]) -> Obj {
        est_out(Ok(Obj::boxed(0)))
    }
    fn read(caps: &[Obj], args: &[Obj]) -> Obj {
        let n = Nat::from_u64(usize::from_boxed(args[0].clone()) as u64);
        let v = modify_get_buffer(buffer_ref(caps), |b| {
            // `b.data.extract b.pos (b.pos + n)`: `b.data.copySlice b.pos empty 0 n`
            let data = lean_types::externs::init::data::byte_array::basic::copy_slice(
                b.data(),
                b.pos().clone(),
                ByteArray::from_obj(LByteArray::new().into_obj()),
                Nat::small(0),
                n.clone(),
                true,
            );
            let size = Nat::from_u64(LByteArray::cast_ref(data.as_obj()).len() as u64);
            let pos = b.pos().add(&size);
            (data.into_obj(), b.with_pos(pos))
        });
        est_out(Ok(v))
    }
    fn write(caps: &[Obj], args: &[Obj]) -> Obj {
        let data = ByteArray::cast_ref(&args[0]).clone();
        modify_get_buffer(buffer_ref(caps), |b| {
            (Obj::boxed(0), write_buffer(b, &data))
        });
        est_out(Ok(Obj::boxed(0)))
    }
    fn get_line(caps: &[Obj], _: &[Obj]) -> Obj {
        let line = modify_get_buffer(buffer_ref(caps), |b| {
            let bytes = LByteArray::cast_ref(b.data().as_obj()).as_slice();
            let start = b.pos().cut().min(bytes.len());
            // the line ends after its `\n`, or before a `\0`
            let end = match bytes[start..].iter().position(|&u| u == 0 || u == b'\n') {
                Some(i) if bytes[start + i] == 0 => start + i,
                Some(i) => start + i + 1,
                None => bytes.len(),
            };
            let line = ByteArray::from_obj(LByteArray::from_slice(&bytes[start..end]).into_obj());
            (line.into_obj(), b.with_pos(Nat::from_u64(end as u64)))
        });
        match from_utf8(ByteArray::from_obj(line)) {
            Some(s) => est_out(Ok(s.into_obj())),
            None => est_out(Err(user_error("invalid UTF-8").into_obj())),
        }
    }
    fn put_str(caps: &[Obj], args: &[Obj]) -> Obj {
        let data = lean_types::externs::init::prelude::string_to_byte_array(
            LString::cast_ref(&args[0]).clone(),
        );
        modify_get_buffer(buffer_ref(caps), |b| {
            (Obj::boxed(0), write_buffer(b, &data))
        });
        est_out(Ok(Obj::boxed(0)))
    }
    // `BaseIO Bool`: the value itself, no `EST.Out`
    fn is_tty(_: &[Obj], _: &[Obj]) -> Obj {
        Obj::boxed(0)
    }
    Stream::mk(
        buffer_closure(&r, 1, flush),
        buffer_closure(&r, 2, read),
        buffer_closure(&r, 2, write),
        buffer_closure(&r, 1, get_line),
        buffer_closure(&r, 2, put_str),
        buffer_closure(&r, 1, is_tty),
    )
}

/// `walkDir.go p` (private): `p`'s entries pushed onto `acc` when `enter p` holds, each
/// directory's own entries after it (a symlink to a directory followed, when `enter p` holds again
/// for the parent `p`, as Lean writes it); an entry that vanished is skipped. What slean serves in `p` and the disk
/// lacks (Lean's own library, spec 017 FR45) is told by the names there: `metadata` has a file's size, too, for which
/// some would have to be made.
fn walk_dir_go(p: FilePath, enter: &Closure, acc: &mut Vec<FilePath>) -> IoResult<()> {
    let call_enter = |q: &FilePath| -> IoResult<bool> {
        io(enter.apply2(q.clone().into_obj(), Obj::boxed(0))).map(|b| b.unbox() == Some(1))
    };
    if !call_enter(&p)? {
        return Ok(());
    }
    use slean_rt_core::io::{path_exists_on_disk, served_in};
    let served: std::collections::HashMap<String, bool> = served_in(p.to_string().as_bytes())
        .unwrap_or_default()
        .into_iter()
        .collect();
    for d in lean_types::externs::init::system::io::read_dir(&p)?.iter() {
        let path = super::file_path::join(d.root().clone(), FilePath::mk(d.file_name().clone()));
        acc.push(path.clone());
        if let Some(is_directory) = served.get(d.file_name().as_str())
            && !path_exists_on_disk(path.to_string().as_bytes())
        {
            if *is_directory {
                walk_dir_go(path, enter, acc)?;
            }
            continue;
        }
        // (of which the walk tells nobody more than its kind)
        let is = slean_rt_core::observe::for_lean(slean_rt_core::observe::Told::KindOrWhy, || {
            lean_types::externs::init::system::io::metadata(&path)
        });
        match is {
            Ok(m) if m.r#type() == FileType::Symlink => {
                let target = lean_types::externs::init::system::io::real_path(path)?;
                if is_dir(&target) && call_enter(&p)? {
                    walk_dir_go(target, enter, acc)?;
                }
            }
            Ok(m) if m.r#type() == FileType::Dir => walk_dir_go(path, enter, acc)?,
            Ok(_) => {}
            Err(e) if matches!(e.view(), ErrorView::NoFileOrDirectory { .. }) => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// `System.FilePath.walkDir p enter`: the paths a preorder traversal from `p` visits, entering
/// the directories `enter` accepts (symlinks followed).
#[lean_obj::lean_export("System.FilePath.walkDir", io, boxed)]
pub fn walk_dir(p: FilePath, enter: Obj) -> IoResult<LArray<FilePath>> {
    let mut acc = Vec::new();
    walk_dir_go(p, Closure::cast_ref(&enter), &mut acc)?;
    Ok(LArray::from_vec(acc))
}

/// `unsafeIO fn` (`unsafeEIO fn`): the action run now, its result as an `Except`.
#[lean_obj::lean_export("unsafeIO", erased = [0], red_arg(x1))]
pub fn unsafe_io(f: Obj) -> Except<Error, Obj> {
    match decode_est_out(Closure::from_obj(f).into_apply1(Obj::boxed(0))) {
        Ok(a) => Except::ok(a),
        Err(e) => Except::error(Error::from_obj(e)),
    }
}

lean_obj::import! {
    /// `instMonadEIO`'s methods' boxed entries (the ports below), as closures.
    pap fn eio_map_pap() -> Closure = "l_instMonadEIO___aux__1___boxed" / 6;
    pap fn eio_map_const_pap() -> Closure = "l_instMonadEIO___aux__3___boxed" / 6;
    pap fn eio_pure_pap() -> Closure = "l_instMonadEIO___aux__5___boxed" / 4;
    pap fn eio_seq_pap() -> Closure = "l_instMonadEIO___aux__7___boxed" / 6;
    pap fn eio_seq_left_pap() -> Closure = "l_instMonadEIO___aux__9___boxed" / 6;
    pap fn eio_seq_right_pap() -> Closure = "l_instMonadEIO___aux__11___boxed" / 6;
    pap fn eio_bind_pap() -> Closure = "l_instMonadEIO___aux__13___boxed" / 6;
}

/// The dictionary `instMonadEIO` returns, built once as compiled code builds its closed term:
/// closures over its methods' entries, each given its erased first argument (no Rust closures:
/// an import image may hold the dictionary).
static INST_MONAD_EIO: lean_obj::LeanLazy<lean_types::init::prelude::Monad<Obj>> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{
            Applicative, ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, Monad,
            MonadApi as _, Pure, PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _,
            SeqRight, SeqRightApi as _,
        };
        let m = |c: Closure| c.apply1(Obj::boxed(0));
        Monad::mk(
            Applicative::mk(
                Functor::mk(m(eio_map_pap()), m(eio_map_const_pap())),
                Pure::mk(m(eio_pure_pap())),
                Seq::mk(m(eio_seq_pap())),
                SeqLeft::mk(m(eio_seq_left_pap())),
                SeqRight::mk(m(eio_seq_right_pap())),
            ),
            Bind::mk(m(eio_bind_pap())),
        )
    });

/// `instMonadEIO` (`Monad (EIO ε)`).
#[lean_obj::lean_export("instMonadEIO", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_eio() -> lean_types::init::prelude::Monad<Obj> {
    INST_MONAD_EIO.get().clone()
}

/// Runs an EIO action, which is given up, as compiled code gives it up: what it alone holds is its own
/// to update in place (spec 002 FR34).
fn run_eio(x: Obj) -> Result<Obj, Obj> {
    decode_est_out(Closure::from_obj(x).into_apply1(Obj::boxed(0)))
}

/// Runs an EIO action of the unit argument (`Seq`'s second argument), as [`run_eio`].
fn run_eio_thunk(x: Obj) -> Result<Obj, Obj> {
    decode_est_out(Closure::from_obj(x).into_apply2(Obj::boxed(0), Obj::boxed(0)))
}

/// `instMonadEIO`'s `map` (`instMonadEIO._aux_1`).
#[lean_obj::lean_export("instMonadEIO._aux_1", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_map(f: Obj, x: Obj) -> Result<Obj, Obj> {
    let a = run_eio(x)?;
    Ok(Closure::from_obj(f).into_apply1(a))
}

/// `instMonadEIO`'s `mapConst` (`instMonadEIO._aux_3`).
#[lean_obj::lean_export("instMonadEIO._aux_3", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_map_const(b: Obj, x: Obj) -> Result<Obj, Obj> {
    run_eio(x)?;
    Ok(b)
}

/// `instMonadEIO`'s `seq` (`instMonadEIO._aux_7`).
#[lean_obj::lean_export("instMonadEIO._aux_7", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_seq(mf: Obj, mx: Obj) -> Result<Obj, Obj> {
    let f = run_eio(mf)?;
    let a = run_eio_thunk(mx)?;
    Ok(Closure::from_obj(f).into_apply1(a))
}

/// `instMonadEIO`'s `seqLeft` (`instMonadEIO._aux_9`).
#[lean_obj::lean_export("instMonadEIO._aux_9", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_seq_left(ma: Obj, mb: Obj) -> Result<Obj, Obj> {
    let a = run_eio(ma)?;
    run_eio_thunk(mb)?;
    Ok(a)
}

/// `instMonadEIO`'s `seqRight` (`instMonadEIO._aux_11`).
#[lean_obj::lean_export("instMonadEIO._aux_11", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_seq_right(ma: Obj, mb: Obj) -> Result<Obj, Obj> {
    run_eio(ma)?;
    run_eio_thunk(mb)
}

/// `instMonadEIO`'s `pure` (`instMonadEIO._aux_5`): `fun a => EStateM.pure a`.
#[lean_obj::lean_export("instMonadEIO._aux_5", erased = [0, 1], io, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn inst_monad_eio_pure(a: Obj) -> Result<Obj, Obj> {
    Ok(a)
}

/// `instMonadEIO`'s `bind` (`instMonadEIO._aux_13`): runs `x`, then `f` on its value; an error
/// stops there.
#[lean_obj::lean_export("instMonadEIO._aux_13", erased = [0, 1, 2], io, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn inst_monad_eio_bind(x: Obj, f: Obj) -> Result<Obj, Obj> {
    let a = run_eio(x)?;
    decode_est_out(Closure::from_obj(f).into_apply2(a, Obj::boxed(0)))
}

/// Runs a BaseIO action, which is given up ([`run_eio`]): its value comes back as it is (`BaseIO` has
/// no error to carry).
fn run_base_io(x: Obj) -> Obj {
    Closure::from_obj(x).into_apply1(Obj::boxed(0))
}

/// Runs a BaseIO action of the unit argument (`Seq`'s second argument, `fun _ => mx`).
fn run_base_io_thunk(x: Obj) -> Obj {
    Closure::from_obj(x).into_apply2(Obj::boxed(0), Obj::boxed(0))
}

/// `instMonadBaseIO`'s `map` (`instMonadBaseIO._aux_1`): `f` on `x`'s value.
#[lean_obj::lean_export("instMonadBaseIO._aux_1", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_map(f: Obj, x: Obj) -> Obj {
    let a = run_base_io(x);
    Closure::from_obj(f).into_apply1(a)
}

/// `instMonadBaseIO`'s `mapConst` (`instMonadBaseIO._aux_3`): runs `x`, then `b`.
#[lean_obj::lean_export("instMonadBaseIO._aux_3", erased = [0, 1], world, boxed, red_arg(x2 borrowed, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_map_const(b: &Obj, x: Obj) -> Obj {
    drop(run_base_io(x));
    b.clone()
}

/// `instMonadBaseIO`'s `seq` (`instMonadBaseIO._aux_7`): `mf`'s function on `mx ()`'s value.
#[lean_obj::lean_export("instMonadBaseIO._aux_7", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_seq(mf: Obj, mx: Obj) -> Obj {
    let f = run_base_io(mf);
    let a = run_base_io_thunk(mx);
    Closure::from_obj(f).into_apply1(a)
}

/// `instMonadBaseIO`'s `seqLeft` (`instMonadBaseIO._aux_9`): `ma`'s value, after `mb ()`.
#[lean_obj::lean_export("instMonadBaseIO._aux_9", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_seq_left(ma: Obj, mb: Obj) -> Obj {
    let a = run_base_io(ma);
    drop(run_base_io_thunk(mb));
    a
}

/// `instMonadBaseIO`'s `seqRight` (`instMonadBaseIO._aux_11`): `mb ()`'s value, after `ma`.
#[lean_obj::lean_export("instMonadBaseIO._aux_11", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_seq_right(ma: Obj, mb: Obj) -> Obj {
    drop(run_base_io(ma));
    run_base_io_thunk(mb)
}

/// `instMonadBaseIO`'s `bind` (`instMonadBaseIO._aux_13`): runs `x`, then `f` on its value.
#[lean_obj::lean_export("instMonadBaseIO._aux_13", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_base_io_bind(x: Obj, f: Obj) -> Obj {
    let a = run_base_io(x);
    Closure::from_obj(f).into_apply2(a, Obj::boxed(0))
}

/// `instMonadAttachBaseIO`'s `attach` (`instMonadAttachBaseIO._aux_3`): `x`'s value (its proof
/// erased).
#[lean_obj::lean_export("instMonadAttachBaseIO._aux_3", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn inst_monad_attach_base_io_attach(x: Obj) -> lean_types::init::prelude::Subtype<Obj, Obj> {
    Value::from_obj(run_base_io(x))
}

/// `instMonadFinallyBaseIO`'s `tryFinally'` (`instMonadFinallyBaseIO._aux_1`): `x`'s value `a`,
/// then `f (some a)`'s, as the pair `(a, b)` (`BaseIO` cannot fail, so `f` always sees `some`).
#[lean_obj::lean_export("instMonadFinallyBaseIO._aux_1", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_finally_base_io_try_finally(x: Obj, f: Obj) -> Prod<Obj, Obj> {
    let a = run_base_io(x);
    let b =
        Closure::from_obj(f).into_apply2(Option::<Obj>::some(a.clone()).into_obj(), Obj::boxed(0));
    Prod::new(a, b)
}

/// `IO.eprintAux s` (private, `@[export lean_io_eprint]`): `IO.eprint s`.
#[lean_obj::lean_export(
    "_private.Init.System.IO.0.IO.eprintAux",
    symbol = "lean_io_eprint",
    io,
    boxed
)]
pub fn eprint_aux(s: LString) -> IoResult<()> {
    let err = lean_types::externs::init::system::io::get_stderr();
    stream_put_str(&err, s)
}

/// `IO.eprintlnAux s` (private, `@[export lean_io_eprintln]`): `IO.eprintln s`.
#[lean_obj::lean_export(
    "_private.Init.System.IO.0.IO.eprintlnAux",
    symbol = "lean_io_eprintln",
    io,
    boxed
)]
pub fn eprintln_aux(s: LString) -> IoResult<()> {
    let err = lean_types::externs::init::system::io::get_stderr();
    stream_put_str(&err, with_newline(s))
}

// ----- `BaseIO.toIO`, `EIO.toBaseIO`, `instMonadBaseIO`, `instInhabitedEIO`,
// `instMonadExceptOfEIO`, `IO.TaskState.toString`, `IO.FS.DirEntry.path` (Init/System/IO.lean).

/// `BaseIO.toIO act`: `act`, run as an `IO` action (a `BaseIO` action returns its value as it is:
/// it has no error to carry).
#[lean_obj::lean_export("BaseIO.toIO", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn base_io_to_io(act: Obj) -> IoResult<Obj> {
    Ok(run_base_io(act))
}

/// `EIO.toBaseIO act`: `act` run, its result or error as an `Except`.
#[lean_obj::lean_export("EIO.toBaseIO", erased = [0, 1], world, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn eio_to_base_io(act: Obj) -> Except<Obj, Obj> {
    match run_eio(act) {
        Ok(a) => Except::ok(a),
        Err(e) => Except::error(e),
    }
}

/// `instMonadBaseIO`'s `pure` (`instMonadBaseIO._aux_5`).
#[lean_obj::lean_export("instMonadBaseIO._aux_5", erased = [0], world, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn inst_monad_base_io_pure(a: &Obj) -> Obj {
    a.clone()
}

/// `instInhabitedEIO`'s `default` (`instInhabitedEIO._aux_1`): an action throwing `ε`'s default
/// (`EStateM`'s `Inhabited`, `fun s => .error default s`).
#[lean_obj::lean_export("instInhabitedEIO._aux_1", erased = [0, 1], io, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn inst_inhabited_eio_default(
    inst: lean_types::init::prelude::Inhabited<Obj>,
) -> Result<Obj, Obj> {
    // `Inhabited ε` is a structure of one field: its default
    Err(inst.into_obj())
}

/// `instMonadExceptOfEIO`'s `throw` (`instMonadExceptOfEIO._aux_1`).
#[lean_obj::lean_export("instMonadExceptOfEIO._aux_1", erased = [0, 1], io, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn inst_monad_except_of_eio_throw(e: Obj) -> Result<Obj, Obj> {
    Err(e)
}

/// `instMonadExceptOfEIO`'s `tryCatch` (`instMonadExceptOfEIO._aux_3`): `body` run, and on an
/// error `handler` run on it.
#[lean_obj::lean_export("instMonadExceptOfEIO._aux_3", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_except_of_eio_try_catch(body: Obj, handler: Obj) -> Result<Obj, Obj> {
    match run_eio(body) {
        Ok(a) => Ok(a),
        Err(e) => decode_est_out(Closure::from_obj(handler).into_apply2(e, Obj::boxed(0))),
    }
}

lean_obj::import! {
    /// `instMonadExceptOfEIO`'s methods' boxed entries (the ports above), as closures.
    pap fn eio_throw_pap() -> Closure = "l_instMonadExceptOfEIO___aux__1___boxed" / 4;
    pap fn eio_try_catch_pap() -> Closure = "l_instMonadExceptOfEIO___aux__3___boxed" / 5;
}

/// The dictionary `instMonadExceptOfEIO` returns, built once as compiled code builds its closed
/// term: closures over its methods' entries, each given its erased type arguments (no Rust
/// closures: an import image may hold the dictionary).
static INST_MONAD_EXCEPT_OF_EIO: lean_obj::LeanLazy<lean_types::init::prelude::MonadExceptOf<Obj>> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{MonadExceptOf, MonadExceptOfApi as _};
        let erased = |c: Closure| c.apply1(Obj::boxed(0));
        MonadExceptOf::mk(erased(eio_throw_pap()), erased(eio_try_catch_pap()))
    });

/// `instMonadExceptOfEIO` (`MonadExceptOf ε (EIO ε)`).
#[lean_obj::lean_export("instMonadExceptOfEIO", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_except_of_eio() -> lean_types::init::prelude::MonadExceptOf<Obj> {
    INST_MONAD_EXCEPT_OF_EIO.get().clone()
}

/// `IO.TaskState.toString`.
#[lean_obj::lean_export("IO.TaskState.toString", boxed, repr(x0 = u8))]
pub fn task_state_to_string(s: lean_types::init::system::io::TaskState) -> LString {
    use lean_types::init::system::io::TaskState;
    LString::new(match s {
        TaskState::Waiting => "waiting",
        TaskState::Running => "running",
        TaskState::Finished => "finished",
    })
}

/// `IO.FS.DirEntry.path entry`: `entry.root / entry.fileName`.
#[lean_obj::lean_export("IO.FS.DirEntry.path")]
pub fn dir_entry_path(entry: lean_types::init::system::io::DirEntry) -> FilePath {
    use lean_types::init::system::io::DirEntryApi as _;
    super::file_path::join(
        entry.root().clone(),
        FilePath::mk(entry.file_name().clone()),
    )
}

// ---- Instance lambdas (Init/System/IO.lean), ported for a pure-Rust link (spec 002 FR28;
// frontend, at the coordinator's request). ----

/// `IO.instMaxTaskState`'s `max` (`_lam_0`): the later state (`waiting < running < finished`).
#[lean_obj::lean_export("IO.instMaxTaskState._lam_0", boxed)]
pub fn inst_max_task_state_lam(x: u8, y: u8) -> u8 {
    if x > y { x } else { y }
}

/// `IO.instMinTaskState`'s `min` (`_lam_0`): the earlier state.
#[lean_obj::lean_export("IO.instMinTaskState._lam_0", boxed)]
pub fn inst_min_task_state_lam(x: u8, y: u8) -> u8 {
    if x > y { y } else { x }
}

/// `IO.instMonadLiftSTRealWorldBaseIO`'s `monadLift mx` (`_lam_0`): `mx` run on the world.
#[lean_obj::lean_export("IO.instMonadLiftSTRealWorldBaseIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_st_real_world_base_io_lam(mx: Obj) -> Obj {
    Closure::from_obj(mx).into_apply1(Obj::boxed(0))
}

/// `instance : MonadLift BaseIO (EIO ε) := ⟨BaseIO.toEIO⟩` (`_redArg._lam_0`): the action's value,
/// as a successful result.
#[lean_obj::lean_export("instMonadLiftBaseIOEIO._redArg._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_base_io_eio_lam(x: Obj) -> Obj {
    Obj::new_ctor(0, [Closure::from_obj(x).into_apply1(Obj::boxed(0))], 0).finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The stream's field `i` (`flush`, `read`, `write`, `getLine`, `putStr`, `isTty`).
    fn field(s: &Stream, i: usize) -> Closure {
        Closure::cast_ref(s.as_obj().ctor().expect("a Stream").field(i)).clone()
    }

    /// The buffer in `r`: its bytes and its position.
    fn buffer(r: &Ref<Obj, Buffer>) -> (Vec<u8>, u64) {
        let b = lean_types::externs::init::system::st::r_ref_get_(r);
        let data = LByteArray::cast_ref(b.data().as_obj()).as_slice().to_vec();
        (data, b.pos().to_u64().expect("a small position"))
    }

    /// spec 031 FR85 step 2.3: `IO.FS.Stream.ofBuffer`'s closures, plain functions over the
    /// buffer's reference, read and write the buffer as Lean's: `getLine` through its `\n` or up
    /// to a `\0`, `read` from the position, `putStr` and `write` at it, `flush` nothing and
    /// `isTty` false.
    #[test]
    fn buffer_streams_read_and_write_as_leans() {
        let data = ByteArray::from_obj(LByteArray::from_slice(b"ab\ncd\0e").into_obj());
        let r: Ref<Obj, Buffer> =
            lean_types::externs::init::system::st::prim_mk_ref(Buffer::mk(data, Nat::small(0)));
        let s = of_buffer(r.as_obj().clone());
        let w = Obj::boxed(0);
        let line = decode_est_out(field(&s, 3).apply1(w.clone())).expect("a line");
        assert_eq!(LString::cast_ref(&line).as_str(), "ab\n");
        let line = decode_est_out(field(&s, 3).apply1(w.clone())).expect("a line");
        assert_eq!(LString::cast_ref(&line).as_str(), "cd");
        let read = field(&s, 1).apply2(2usize.into_boxed(), w.clone());
        let read = decode_est_out(read).expect("bytes");
        assert_eq!(LByteArray::cast_ref(&read).as_slice(), b"\0e");
        let put = field(&s, 4).apply2(LString::new("xy").into_obj(), w.clone());
        assert!(decode_est_out(put).is_ok());
        let written = field(&s, 2).apply2(LByteArray::from_slice(b"z").into_obj(), w.clone());
        assert!(decode_est_out(written).is_ok());
        assert_eq!(buffer(&r), (b"ab\ncd\0exyz".to_vec(), 10));
        assert!(decode_est_out(field(&s, 0).apply1(w.clone())).is_ok());
        assert_eq!(field(&s, 5).apply1(w).unbox(), Some(0));
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_instmonadattachbaseio_aux_3_boxed_0() -> lean_obj::closure::Closure = "l_instMonadAttachBaseIO___aux__3___boxed" / 3;
        pap fn p_l_instmonadbaseio_aux_11_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__11___boxed" / 5;
        pap fn p_l_instmonadbaseio_aux_13_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__13___boxed" / 5;
        pap fn p_l_instmonadbaseio_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__1___boxed" / 5;
        pap fn p_l_instmonadbaseio_aux_3_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__3___boxed" / 5;
        pap fn p_l_instmonadbaseio_aux_5_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__5___boxed" / 3;
        pap fn p_l_instmonadbaseio_aux_7_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__7___boxed" / 5;
        pap fn p_l_instmonadbaseio_aux_9_boxed_0() -> lean_obj::closure::Closure = "l_instMonadBaseIO___aux__9___boxed" / 5;
        pap fn p_l_instmonadfinallybaseio_aux_1_boxed_0() -> lean_obj::closure::Closure = "l_instMonadFinallyBaseIO___aux__1___boxed" / 5;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__0___boxed" / 1;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__1___boxed" / 1;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__2___boxed" / 2;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__3___boxed" / 2;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__4___boxed" / 2;
        pap fn p_l_io_fs_instinhabitedstream_default_lam_5_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_IO_FS_instInhabitedStream_default___lam__5___boxed" / 2;
        pap fn p_l_io_instmaxtaskstate_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_IO_instMaxTaskState___lam__0___boxed" / 2;
        pap fn p_l_io_instmintaskstate_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_IO_instMinTaskState___lam__0___boxed" / 2;
        pap fn p_l_io_instmonadliftstrealworldbaseio_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed" / 3;
        pap fn p_l_io_taskstate_tostring_boxed_0() -> lean_obj::closure::Closure = "l_IO_TaskState_toString___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMonadAttachBaseIO", module = "Init.System.IO")] pub c_l_instmonadattachbaseio "instMonadAttachBaseIO" = { obj(p_l_instmonadattachbaseio_aux_3_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMonadBaseIO", module = "Init.System.IO")] pub c_l_instmonadbaseio "instMonadBaseIO" = {
        let v447_x_1 = obj(p_l_instmonadbaseio_aux_13_boxed_0());
        let v445_x_1 = obj(p_l_instmonadbaseio_aux_11_boxed_0());
        let v445_x_2 = obj(p_l_instmonadbaseio_aux_9_boxed_0());
        let v445_x_3 = obj(p_l_instmonadbaseio_aux_7_boxed_0());
        let v445_x_4 = obj(p_l_instmonadbaseio_aux_5_boxed_0());
        let v440_x_1 = obj(p_l_instmonadbaseio_aux_3_boxed_0());
        let v440_x_2 = obj(p_l_instmonadbaseio_aux_1_boxed_0());
        let v445_x_5 = ctor(0, [v440_x_2.clone(), v440_x_1.clone()], 0).finish();
        let v447_x_2 = ctor(0, [v445_x_5.clone(), v445_x_4.clone(), v445_x_3.clone(), v445_x_2.clone(), v445_x_1.clone()], 0).finish();
        ctor(0, [v447_x_2.clone(), v447_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instMonadFinallyBaseIO", module = "Init.System.IO")] pub c_l_instmonadfinallybaseio "instMonadFinallyBaseIO" = { obj(p_l_instmonadfinallybaseio_aux_1_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.FS.instInhabitedStream", module = "Init.System.IO")] pub c_l_io_fs_instinhabitedstream "IO.FS.instInhabitedStream" = { c_l_io_fs_instinhabitedstream_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.FS.instInhabitedStream.default", module = "Init.System.IO")] pub c_l_io_fs_instinhabitedstream_default "IO.FS.instInhabitedStream.default" = {
        let v644_x_1 = 0u8;
        let v644_x_2 = boxed(v644_x_1 as usize);
        let v645_x_1 = obj(p_l_io_fs_instinhabitedstream_default_lam_5_boxed_1(v644_x_2.clone()));
        let v645_x_2 = obj(p_l_io_fs_instinhabitedstream_default_lam_2_boxed_0());
        let v645_x_3 = obj(p_l_io_fs_instinhabitedstream_default_lam_0_boxed_0());
        let v645_x_4 = obj(p_l_io_fs_instinhabitedstream_default_lam_3_boxed_0());
        let v645_x_5 = obj(p_l_io_fs_instinhabitedstream_default_lam_4_boxed_0());
        let v645_x_6 = obj(p_l_io_fs_instinhabitedstream_default_lam_1_boxed_0());
        ctor(0, [v645_x_6.clone(), v645_x_5.clone(), v645_x_4.clone(), v645_x_3.clone(), v645_x_2.clone(), v645_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.FS.instLESystemTime", module = "Init.System.IO")] pub c_l_io_fs_instlesystemtime "IO.FS.instLESystemTime" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.FS.instLTSystemTime", module = "Init.System.IO")] pub c_l_io_fs_instltsystemtime "IO.FS.instLTSystemTime" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instLETaskState", module = "Init.System.IO")] pub c_l_io_instletaskstate "IO.instLETaskState" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instLTTaskState", module = "Init.System.IO")] pub c_l_io_instlttaskstate "IO.instLTTaskState" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instMaxTaskState", module = "Init.System.IO")] pub c_l_io_instmaxtaskstate "IO.instMaxTaskState" = { obj(p_l_io_instmaxtaskstate_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instMinTaskState", module = "Init.System.IO")] pub c_l_io_instmintaskstate "IO.instMinTaskState" = { obj(p_l_io_instmintaskstate_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instMonadLiftSTRealWorldBaseIO", module = "Init.System.IO")] pub c_l_io_instmonadliftstrealworldbaseio "IO.instMonadLiftSTRealWorldBaseIO" = { obj(p_l_io_instmonadliftstrealworldbaseio_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.instToStringTaskState", module = "Init.System.IO")] pub c_l_io_insttostringtaskstate "IO.instToStringTaskState" = { obj(p_l_io_taskstate_tostring_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.RealWorld.nonemptyType", module = "Init.System.IO")] pub c_l_io_realworld_nonemptytype "IO.RealWorld.nonemptyType" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.waitAny._auto_1", module = "Init.System.IO")] pub c_l_io_waitany_auto_1 "IO.waitAny._auto_1" = { c_l_io_waitany_auto_1_closed_41() } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_0 "IO.waitAny._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_1 "IO.waitAny._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_10 "IO.waitAny._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_14 "IO.waitAny._auto_1._closed_14" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_2 "IO.waitAny._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_41 "IO.waitAny._auto_1._closed_41" = {
        let v665_x_1 = s("_");
        let v666_x_1 = f_l_lean_mkatom(v665_x_1.clone());
        let v666_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v667_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v666_x_2.clone()).push(v666_x_1.clone()));
        let v663_x_1 = s("hole");
        let v663_x_2 = c_l_io_waitany_auto_1_closed_14();
        let v663_x_3 = c_l_io_waitany_auto_1_closed_1();
        let v663_x_4 = c_l_io_waitany_auto_1_closed_0();
        let v667_x_2 = f_l_lean_name_mkstr4(v663_x_4.clone(), v663_x_3.clone(), v663_x_2.clone(), v663_x_1.clone());
        let v667_x_3 = boxed(2);
        let v669_x_1 = ctor(1, [v667_x_3.clone(), v667_x_2.clone(), v667_x_1.clone()], 0).finish();
        let v669_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v670_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v669_x_2.clone()).push(v669_x_1.clone()));
        let v670_x_2 = c_l_io_waitany_auto_1_closed_9();
        let v670_x_3 = boxed(2);
        let v671_x_1 = ctor(1, [v670_x_3.clone(), v670_x_2.clone(), v670_x_1.clone()], 0).finish();
        let v660_x_1 = boxed(0);
        let v659_x_1 = s("zero_lt_succ");
        let v659_x_2 = s("Nat");
        let v660_x_2 = f_l_lean_name_mkstr2(v659_x_2.clone(), v659_x_1.clone());
        let v656_x_1 = nat(16);
        let v656_x_2 = nat(0);
        let v656_x_3 = s("Nat.zero_lt_succ");
        let v660_x_3 = ctor(0, [v656_x_3.clone(), v656_x_2.clone(), v656_x_1.clone()], 0).finish();
        let v660_x_4 = boxed(2);
        let v661_x_1 = ctor(3, [v660_x_4.clone(), v660_x_3.clone(), v660_x_2.clone(), v660_x_1.clone()], 0).finish();
        let v661_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v671_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v661_x_2.clone()).push(v661_x_1.clone()));
        let v672_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v671_x_2.clone()).push(v671_x_1.clone()));
        let v654_x_1 = s("app");
        let v654_x_2 = c_l_io_waitany_auto_1_closed_14();
        let v654_x_3 = c_l_io_waitany_auto_1_closed_1();
        let v654_x_4 = c_l_io_waitany_auto_1_closed_0();
        let v672_x_2 = f_l_lean_name_mkstr4(v654_x_4.clone(), v654_x_3.clone(), v654_x_2.clone(), v654_x_1.clone());
        let v672_x_3 = boxed(2);
        let v673_x_1 = ctor(1, [v672_x_3.clone(), v672_x_2.clone(), v672_x_1.clone()], 0).finish();
        let v651_x_1 = c_l_io_waitany_auto_1_closed_10();
        let v652_x_1 = f_l_lean_mkatom(v651_x_1.clone());
        let v652_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v673_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v652_x_2.clone()).push(v652_x_1.clone()));
        let v674_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v673_x_2.clone()).push(v673_x_1.clone()));
        let v650_x_1 = c_l_io_waitany_auto_1_closed_10();
        let v650_x_2 = c_l_io_waitany_auto_1_closed_2();
        let v650_x_3 = c_l_io_waitany_auto_1_closed_1();
        let v650_x_4 = c_l_io_waitany_auto_1_closed_0();
        let v674_x_2 = f_l_lean_name_mkstr4(v650_x_4.clone(), v650_x_3.clone(), v650_x_2.clone(), v650_x_1.clone());
        let v674_x_3 = boxed(2);
        let v675_x_1 = ctor(1, [v674_x_3.clone(), v674_x_2.clone(), v674_x_1.clone()], 0).finish();
        let v675_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v676_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v675_x_2.clone()).push(v675_x_1.clone()));
        let v676_x_2 = c_l_io_waitany_auto_1_closed_9();
        let v676_x_3 = boxed(2);
        let v677_x_1 = ctor(1, [v676_x_3.clone(), v676_x_2.clone(), v676_x_1.clone()], 0).finish();
        let v677_x_2 = c_l_io_waitany_auto_1_closed_5();
        let v678_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v677_x_2.clone()).push(v677_x_1.clone()));
        let v682_x_1 = s("tacticSeq1Indented");
        let v682_x_2 = c_l_io_waitany_auto_1_closed_2();
        let v682_x_3 = c_l_io_waitany_auto_1_closed_1();
        let v682_x_4 = c_l_io_waitany_auto_1_closed_0();
        let v678_x_2 = f_l_lean_name_mkstr4(v682_x_4.clone(), v682_x_3.clone(), v682_x_2.clone(), v682_x_1.clone());
        let v678_x_3 = boxed(2);
        let v680_x_1 = ctor(1, [v678_x_3.clone(), v678_x_2.clone(), v678_x_1.clone()], 0).finish();
        let v680_x_2 = c_l_io_waitany_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v680_x_2.clone()).push(v680_x_1.clone()));
        let v679_x_1 = s("tacticSeq");
        let v679_x_2 = c_l_io_waitany_auto_1_closed_2();
        let v679_x_3 = c_l_io_waitany_auto_1_closed_1();
        let v679_x_4 = c_l_io_waitany_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v679_x_4.clone(), v679_x_3.clone(), v679_x_2.clone(), v679_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_5 "IO.waitAny._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_io_waitany_auto_1_closed_9 "IO.waitAny._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.waitAny'._auto_1", module = "Init.System.IO")] pub c_l_io_waitany_x27_auto_1 "IO.waitAny'._auto_1" = { c_l_io_waitany_auto_1_closed_41() } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "io/derived.rs"]
pub mod derived;
