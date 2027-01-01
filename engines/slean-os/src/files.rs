//! A lock on a file that keeps nobody from the file itself, and a name for a file in the place of another that nobody may write to.

use std::fs::File;
use std::io::{Error, Result};
use std::path::Path;

/// The null device's name.
pub const NULL: &str = if cfg!(windows) { "NUL" } else { "/dev/null" };

/// That somebody is in a directory, as a process is in the one that it makes its own: until this is dropped Windows lets nobody remove that one or give it another name.
#[derive(Debug)]
pub struct Entered {
    #[cfg(windows)]
    _open: File,
}

/// Goes into the directory at `path`, where the system would let this process make it its own.
pub fn enter(path: &Path) -> Result<Entered> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt as _;
        let path = std::ffi::CString::new(path.as_os_str().as_bytes())?;
        // SAFETY: a path with its NUL, which is only read.
        match unsafe { libc::access(path.as_ptr(), libc::X_OK) } {
            0 => Ok(Entered {}),
            _ => Err(Error::last_os_error()),
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        use windows_sys::Win32::Storage::FileSystem as fs;
        let mut how = File::options();
        // (as `SetCurrentDirectoryW` opens it)
        let how = how.access_mode(fs::FILE_TRAVERSE);
        let how = how.share_mode(fs::FILE_SHARE_READ | fs::FILE_SHARE_WRITE);
        let _open = how
            .custom_flags(fs::FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)?;
        Ok(Entered { _open })
    }
}

/// The file at `path` open for what it is alone, which every user may ask of it, and of a directory too: the one that a link there leads to, if it's to be followed (`follow`).
#[cfg(windows)]
pub fn open_to_ask(path: &Path, follow: bool) -> Result<File> {
    use std::os::windows::fs::OpenOptionsExt as _;
    use windows_sys::Win32::Storage::FileSystem as fs;
    let link = match follow {
        true => 0,
        false => fs::FILE_FLAG_OPEN_REPARSE_POINT,
    };
    let mut how = File::options();
    let how = how.access_mode(0);
    how.custom_flags(fs::FILE_FLAG_BACKUP_SEMANTICS | link)
        .open(path)
}

/// `path` as libuv reads it where it looks what's there (`fs__stat_prepare_path`): on Windows a file may have a slash behind its name.
pub fn as_libuv_reads(path: &Path) -> std::borrow::Cow<'_, Path> {
    #[cfg(windows)]
    {
        use std::os::windows::ffi::{OsStrExt as _, OsStringExt as _};
        let mut name: Vec<u16> = path.as_os_str().encode_wide().collect();
        let [slash, backslash, colon] = [b'/', b'\\', b':'].map(u16::from);
        if let [.., before, last] = name[..]
            && [slash, backslash].contains(&last)
            && before != colon
        {
            name.pop();
            return std::path::PathBuf::from(std::ffi::OsString::from_wide(&name)).into();
        }
    }
    path.into()
}

/// What Windows says of an open file alone, and Unix of any with all else that it says of it: when it was last changed in whatever way, in 100 ns since 1601 (0 on a disk that doesn't keep it); its disk,
/// and its number there. `None` where it doesn't say it.
#[cfg(windows)]
pub fn changed_and_numbers(file: &File) -> Option<(i64, u64, u64)> {
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Win32::Storage::FileSystem as fs;
    let mut times = fs::FILE_BASIC_INFO::default();
    let mut numbers = fs::BY_HANDLE_FILE_INFORMATION::default();
    // SAFETY: the file is open while this borrows it, and each call writes the structure that it's given, of the size that it's told.
    let said = unsafe {
        let (file, to) = (file.as_raw_handle(), (&raw mut times).cast());
        let size = size_of_val(&times) as u32;
        fs::GetFileInformationByHandleEx(file, fs::FileBasicInfo, to, size) != 0
            && fs::GetFileInformationByHandle(file, &mut numbers) != 0
    };
    let two = |high, low| u64::from(high) << 32 | u64::from(low);
    let number = two(numbers.nFileIndexHigh, numbers.nFileIndexLow);
    let disk = numbers.dwVolumeSerialNumber.into();
    said.then_some((times.ChangeTime, disk, number))
}

/// Whether the file system `path` lies on keeps its files' times: one known to. The kernel makes up the
/// files of others as they are read (`/proc`, `/sys`), regular files whose times say nothing of it.
#[cfg(unix)]
pub fn keeps_times(path: &Path) -> bool {
    use std::os::unix::ffi::OsStrExt as _;
    let Ok(path) = std::ffi::CString::new(path.as_os_str().as_bytes()) else {
        return false;
    };
    // SAFETY: a plain structure, which `statfs` fills before it returns 0, and a name with a zero at its end.
    unsafe {
        let mut fs: libc::statfs = std::mem::zeroed();
        libc::statfs(path.as_ptr(), &mut fs) == 0 && known(&fs)
    }
}

#[cfg(windows)]
pub fn keeps_times(_: &Path) -> bool {
    true
}

/// By the numbers of `linux/magic.h`, and of the file systems that define their own.
#[cfg(target_os = "linux")]
fn known(fs: &libc::statfs) -> bool {
    const KEEP_TIMES: &[u32] = &[
        0xEF53,      // ext2, ext3, ext4
        0x5846_5342, // XFS
        0x9123_683E, // Btrfs
        0x0102_1994, // tmpfs
        0x794C_7630, // overlayfs
        0x2FC1_2FC1, // ZFS
        0xF2F5_2010, // F2FS
        0xCA45_1A4E, // bcachefs
        0x3153_464A, // JFS
        0x5265_4973, // ReiserFS
        0x2405_1905, // UBIFS
        0x4D44,      // FAT
        0x2011_BAB0, // exFAT
        0x7366_746E, // NTFS
        0x7371_7368, // SquashFS
        0xE0F5_E1E2, // EROFS
        0x9660,      // ISO 9660
        // Those whose files another machine, or a program, serves.
        0x6969,      // NFS
        0xFF53_4D42, // CIFS
        0xFE53_4D42, // SMB 2 and 3
        0x6573_5546, // FUSE, virtiofs
        0x0102_1997, // 9P (Windows' drives under WSL)
        0x00C3_6400, // Ceph
        0x0BD0_0BD0, // Lustre
        0x4750_4653, // GPFS
        0x1983_0326, // BeeGFS
        0x0116_1970, // GFS2
        0x7461_636F, // OCFS2
        0x5346_414F, // AFS
        0x786F_4256, // VirtualBox's shared folders
        0xBACB_ACBC, // VMware's
    ];
    // truncates: a number of 32 bits, which the field has with its sign on one kind of processor, and without on another
    KEEP_TIMES.contains(&(fs.f_type as u32))
}

#[cfg(all(unix, not(target_os = "linux")))]
fn known(fs: &libc::statfs) -> bool {
    const KEEP_TIMES: &[&str] = &[
        "apfs", "hfs", "msdos", "exfat", "ntfs", "cd9660", "udf", "nfs", "smbfs", "macfuse",
        "osxfuse",
    ];
    // (a name with a zero at its end)
    let name = fs.f_fstypename.map(|c| c as u8);
    let name = name.split(|c| *c == 0).next().unwrap_or_default();
    KEEP_TIMES.iter().any(|known| known.as_bytes() == name)
}

/// `file` locked against everybody who asks for its lock by this, or by std's `File::lock`: against all of them, or `shared`, with those that share it. Whether it was got:
/// with `waits` it always is. It's let go once the file is closed, by whichever way.
///
/// Whoever doesn't ask for it reads and writes the file as ever, this process by another opening of the file, too.
pub fn lock(file: &File, shared: bool, waits: bool) -> Result<bool> {
    #[cfg(unix)]
    {
        let how = if shared { libc::LOCK_SH } else { libc::LOCK_EX };
        let how = if waits { how } else { how | libc::LOCK_NB };
        // SAFETY: a request to the system about a file that's open while this borrows it.
        let done = unsafe { libc::flock(std::os::fd::AsRawFd::as_raw_fd(file), how) } == 0;
        got(done, libc::EWOULDBLOCK, waits)
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::ERROR_LOCK_VIOLATION;
        use windows_sys::Win32::Storage::FileSystem as fs;
        let how = if shared {
            0
        } else {
            fs::LOCKFILE_EXCLUSIVE_LOCK
        };
        let how = if waits {
            how
        } else {
            how | fs::LOCKFILE_FAIL_IMMEDIATELY
        };
        // Windows locks bytes, and keeps every other opening of the file from them. So it's one that no file has, which std's lock on all of a file has among its own.
        let mut at = windows_sys::Win32::System::IO::OVERLAPPED::default();
        at.Anonymous.Anonymous.OffsetHigh = 1 << 30;
        // SAFETY: a request to the system about a file that's open while this borrows it, and that isn't open for calls that end later: the place is read during the call alone.
        let done = unsafe {
            let file = std::os::windows::io::AsRawHandle::as_raw_handle(file);
            fs::LockFileEx(file, how, 0, 1, 0, &mut at) != 0
        };
        got(done, ERROR_LOCK_VIOLATION as i32, waits)
    }
}

/// A new empty file, open to read and write, that no path names and that goes once nobody has it open any more: in memory on Linux, so that neither a full disk nor a directory for temporary files that
/// can't be written is in the way. On the other two it's in that directory, `among` or the process's: macOS takes its name away at once, and Windows as the file is closed. No program inherits it.
pub fn unnamed(among: Option<&Path>) -> Result<File> {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::FromRawFd as _;
        let _ = among;
        match crate::older_c::memfd_create(c"slean", libc::MFD_CLOEXEC) {
            -1 => Err(Error::last_os_error()),
            // SAFETY: a new descriptor, which nobody else owns.
            file => Ok(unsafe { File::from_raw_fd(file) }),
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        use std::hash::BuildHasher as _;
        let dir = among.map_or_else(std::env::temp_dir, Path::to_path_buf);
        // (keys that the system draws)
        let drawn = std::hash::RandomState::new();
        let mut how = File::options();
        how.read(true).write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut how, 0o600);
        #[cfg(windows)]
        {
            use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_DELETE_ON_CLOSE;
            std::os::windows::fs::OpenOptionsExt::custom_flags(&mut how, FILE_FLAG_DELETE_ON_CLOSE);
        }
        let mut n = 0;
        loop {
            let path = dir.join(format!(
                "slean-{:016x}",
                drawn.hash_one((std::process::id(), n))
            ));
            match how.open(&path) {
                Ok(file) => {
                    #[cfg(unix)]
                    std::fs::remove_file(&path)?;
                    return Ok(file);
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && n < 16 => n += 1,
                Err(e) => return Err(e),
            }
        }
    }
}

/// A file's path as the system's calls want it: for a file that's written or read by a thread that may take no lock and no memory.
#[cfg(unix)]
pub struct Prepared(std::ffi::CString);
/// As on the other systems.
#[cfg(windows)]
pub struct Prepared(Vec<u16>);

impl Prepared {
    /// `None` for a path that no file can have.
    pub fn new(path: &Path) -> Option<Prepared> {
        #[cfg(unix)]
        let path = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).ok();
        #[cfg(windows)]
        let path = {
            use std::os::windows::ffi::OsStrExt as _;
            let its: Vec<u16> = path.as_os_str().encode_wide().collect();
            (!its.contains(&0)).then(|| [its, vec![0]].concat())
        };
        path.map(Prepared)
    }

    /// The file has `bytes` from now on, and no others; it's made if it isn't there. Only calls of the system's. Whether they did it.
    pub fn has(&self, bytes: &[u8]) -> bool {
        // SAFETY: a name that ends with a 0, the bytes of a slice, and an open file of this function's own.
        #[cfg(unix)]
        unsafe {
            let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_CLOEXEC;
            let file = libc::open(self.0.as_ptr(), flags, 0o666);
            if file < 0 {
                return false;
            }
            let wrote = libc::write(file, bytes.as_ptr().cast(), bytes.len());
            libc::close(file);
            wrote == bytes.len() as isize
        }
        // SAFETY: as above.
        #[cfg(windows)]
        unsafe {
            use core::ptr::{null, null_mut};
            use windows_sys::Win32::Foundation::{CloseHandle, INVALID_HANDLE_VALUE};
            use windows_sys::Win32::Storage::FileSystem as fs;
            let all = fs::FILE_SHARE_READ | fs::FILE_SHARE_WRITE | fs::FILE_SHARE_DELETE;
            let (how, kind) = (fs::FILE_GENERIC_WRITE, fs::FILE_ATTRIBUTE_NORMAL);
            let new = fs::CREATE_ALWAYS;
            let file = fs::CreateFileW(self.0.as_ptr(), how, all, null(), new, kind, null_mut());
            if file == INVALID_HANDLE_VALUE {
                return false;
            }
            let mut wrote = 0;
            // (fits: a few lines)
            let len = bytes.len() as u32;
            let done = fs::WriteFile(file, bytes.as_ptr(), len, &mut wrote, null_mut());
            CloseHandle(file);
            done != 0 && wrote == len
        }
    }
}

impl Prepared {
    /// The file that has the path now, open to be read. Only a call of the system's, so that a signal's handler may ask, too.
    pub fn open(&self) -> Result<File> {
        #[cfg(unix)]
        loop {
            // SAFETY: a name that ends with a 0, and a new descriptor, whose only owner this is.
            unsafe {
                let file = libc::open(self.0.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC);
                if file >= 0 {
                    return Ok(std::os::fd::FromRawFd::from_raw_fd(file));
                }
            }
            let why = Error::last_os_error();
            if why.kind() != std::io::ErrorKind::Interrupted {
                return Err(why);
            }
        }
        // SAFETY: as above.
        #[cfg(windows)]
        unsafe {
            use core::ptr::{null, null_mut};
            use windows_sys::Win32::Foundation::INVALID_HANDLE_VALUE;
            use windows_sys::Win32::Storage::FileSystem as fs;
            let all = fs::FILE_SHARE_READ | fs::FILE_SHARE_WRITE | fs::FILE_SHARE_DELETE;
            let (how, kind) = (fs::FILE_GENERIC_READ, fs::FILE_ATTRIBUTE_NORMAL);
            let old = fs::OPEN_EXISTING;
            let file = fs::CreateFileW(self.0.as_ptr(), how, all, null(), old, kind, null_mut());
            match file == INVALID_HANDLE_VALUE {
                true => Err(Error::last_os_error()),
                false => Ok(std::os::windows::io::FromRawHandle::from_raw_handle(file)),
            }
        }
    }
}

/// What the system's answer means: `taken` is what it says where somebody else has the lock.
fn got(done: bool, taken: i32, waits: bool) -> Result<bool> {
    match done {
        true => Ok(true),
        false => match Error::last_os_error() {
            why if !waits && why.raw_os_error() == Some(taken) => Ok(false),
            why => Err(why),
        },
    }
}

/// Whether the file has another name, too: one in a copy of its directory, say, that somebody has made of links.
pub fn has_other_names(file: &File) -> Result<bool> {
    #[cfg(unix)]
    let names = std::os::unix::fs::MetadataExt::nlink(&file.metadata()?);
    #[cfg(windows)]
    let names = {
        use windows_sys::Win32::Storage::FileSystem as fs;
        let mut its = fs::BY_HANDLE_FILE_INFORMATION::default();
        let file = std::os::windows::io::AsRawHandle::as_raw_handle(file);
        // SAFETY: a request to the system about a file that's open while this borrows it, which writes into the numbers that it's given.
        if unsafe { fs::GetFileInformationByHandle(file, &mut its) } == 0 {
            return Err(Error::last_os_error());
        }
        its.nNumberOfLinks
    };
    Ok(names > 1)
}

/// `from` gets the name `to`, as by std's `rename`: a file or a link in the place of the one that has it, or a directory where there's none, or an empty one. That's one step: whoever looks
/// finds the one or the other, whole.
///
/// So it is where nobody may write to the file that goes, too. Unix doesn't ask for that, and Windows only as long as it isn't told otherwise, which std doesn't do.
pub fn rename(from: &Path, to: &Path) -> Result<()> {
    let renamed = std::fs::rename(from, to);
    #[cfg(windows)]
    {
        let is_denied = |e: &Error| e.kind() == std::io::ErrorKind::PermissionDenied;
        let is_read_only = |md: std::fs::Metadata| md.is_file() && md.permissions().readonly();
        if renamed.as_ref().is_err_and(is_denied)
            && std::fs::symlink_metadata(to).is_ok_and(is_read_only)
        {
            let in_one_step = read_only::replace(from, to);
            return in_one_step
                .or_else(|_| read_only::replace_in_two(from, to))
                .or(renamed);
        }
    }
    renamed
}

/// How a file takes the place of a read-only one on Windows. The file that goes stays what it is by its other names.
#[cfg(windows)]
mod read_only {
    use super::*;
    use std::os::windows::ffi::OsStrExt as _;
    use std::os::windows::fs::OpenOptionsExt as _;
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Wdk::Storage::FileSystem as wdk;
    use windows_sys::Win32::Storage::FileSystem as fs;

    /// In one step, also while somebody has it open: what std's `rename` asks Windows for, and that the file may be a read-only one (Windows 10 1809 and later, on its own disks).
    pub(super) fn replace(from: &Path, to: &Path) -> Result<()> {
        // (whole, as Windows takes one of any length)
        let to = std::path::absolute(to)?;
        let (Some(dir), Some(name)) = (to.parent(), to.file_name()) else {
            return Err(std::io::ErrorKind::InvalidInput.into());
        };
        let to = std::fs::canonicalize(dir)?.join(name);
        let from = File::options()
            .access_mode(fs::DELETE)
            .custom_flags(fs::FILE_FLAG_OPEN_REPARSE_POINT)
            .open(from)?;
        let to: Vec<u16> = to.as_os_str().encode_wide().collect();
        let size = std::mem::offset_of!(fs::FILE_RENAME_INFO, FileName) + 2 * (to.len() + 1);
        let (Ok(length), Ok(all)) = (u32::try_from(2 * to.len()), u32::try_from(size)) else {
            return Err(std::io::ErrorKind::InvalidInput.into());
        };
        // (in words, for that's how it has to lie; and with the 0 behind the name)
        let mut info = vec![0u64; size.div_ceil(8)];
        let info = info.as_mut_ptr().cast::<fs::FILE_RENAME_INFO>();
        // SAFETY: `info` has `size` bytes, as much as the head and the name need; the call reads them, and `from` is open meanwhile.
        let done = unsafe {
            (*info).Anonymous.Flags = wdk::FILE_RENAME_REPLACE_IF_EXISTS
                | wdk::FILE_RENAME_POSIX_SEMANTICS
                | wdk::FILE_RENAME_IGNORE_READONLY_ATTRIBUTE;
            (*info).FileNameLength = length;
            let name = (&raw mut (*info).FileName).cast::<u16>();
            name.copy_from_nonoverlapping(to.as_ptr(), to.len());
            let how = fs::FileRenameInfoEx;
            fs::SetFileInformationByHandle(from.as_raw_handle(), how, info.cast(), all) != 0
        };
        done.then_some(()).ok_or_else(Error::last_os_error)
    }

    /// On a disk that can't do that, FAT's or another machine's: the file gets out of the way first, and goes once the new one is there. So for a moment there's none.
    pub(super) fn replace_in_two(from: &Path, to: &Path) -> Result<()> {
        let mut before = to.as_os_str().to_owned();
        before.push(format!(".{}.before", std::process::id()));
        std::fs::rename(to, &before)?;
        let renamed = std::fs::rename(from, to);
        if renamed.is_err() {
            std::fs::rename(&before, to)?;
        } else if std::fs::remove_file(&before).is_err() {
            // (nor can that disk remove a read-only file as it is)
            let mut may = std::fs::metadata(&before)?.permissions();
            may.set_readonly(false);
            std::fs::set_permissions(&before, may)?;
            std::fs::remove_file(&before)?;
        }
        renamed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR7: a file without a name is this process's alone, reads back what was written, also by another opening of it, and leaves nothing behind.
    #[test]
    fn a_file_without_a_name_leaves_nothing_behind() {
        use std::io::{Read as _, Seek as _, Write as _};
        let dir = std::env::temp_dir().join(format!("slean-os-unnamed-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut two = [unnamed(Some(&dir)).unwrap(), unnamed(Some(&dir)).unwrap()];
        for (n, file) in two.iter_mut().enumerate() {
            file.try_clone().unwrap().write_all(&[n as u8; 3]).unwrap();
        }
        for (n, mut file) in two.into_iter().enumerate() {
            let mut all = Vec::new();
            file.rewind().unwrap();
            file.read_to_end(&mut all).unwrap();
            assert_eq!(all, [n as u8; 3]);
        }
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);
        std::fs::remove_dir(&dir).unwrap();
        assert!(cfg!(target_os = "linux") || unnamed(Some(&dir)).is_err());
    }
    use std::io::Write as _;

    /// spec 044 FR51: a file that was prepared has what it's told to have, whether it was there or not; one in no directory has nothing.
    #[test]
    fn a_prepared_file_has_what_it_is_told() {
        let dir = std::env::temp_dir().join(format!("slean-os-prepared-é-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (its, none) = (dir.join("a"), dir.join("none/a"));
        let prepared = Prepared::new(&its).unwrap();
        for text in ["a longer text", "short"] {
            assert!(prepared.has(text.as_bytes()));
            assert_eq!(std::fs::read_to_string(&its).unwrap(), text);
        }
        assert!(
            !Prepared::new(&none).unwrap().has(b"a") && Prepared::new(Path::new("a\0")).is_none()
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 035 FR24: a file that nobody may write to is replaced as any other, in one step, and by its other name it stays what it was, and read-only. What can't be put there leaves it.
    #[test]
    fn a_read_only_file_is_replaced_by_one_of_its_names() {
        let dir = std::env::temp_dir().join(format!("slean-os-over-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str| dir.join(name);
        let holds = |name: &str| std::fs::read_to_string(at(name)).unwrap();
        let is_read_only = |name: &str| {
            std::fs::metadata(at(name))
                .unwrap()
                .permissions()
                .readonly()
        };
        let ways: &[fn(&Path, &Path) -> Result<()>] = &[
            rename,
            #[cfg(windows)]
            read_only::replace,
            #[cfg(windows)]
            read_only::replace_in_two,
        ];
        for (n, way) in ways.iter().enumerate() {
            std::fs::write(at("kept"), "one").unwrap();
            let mut may = std::fs::metadata(at("kept")).unwrap().permissions();
            may.set_readonly(true);
            std::fs::set_permissions(at("kept"), may).unwrap();
            std::fs::hard_link(at("kept"), at("name")).unwrap();
            assert!(way(&at("missing"), &at("name")).is_err());
            assert_eq!(
                (holds("name"), is_read_only("name")),
                ("one".into(), true),
                "{n}"
            );
            std::fs::write(at("new"), "two").unwrap();
            way(&at("new"), &at("name")).unwrap();
            assert_eq!(
                (holds("name"), is_read_only("name")),
                ("two".into(), false),
                "{n}"
            );
            assert_eq!(
                (holds("kept"), is_read_only("kept")),
                ("one".into(), true),
                "{n}"
            );
            assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 2, "{n}");
            ["kept", "name"]
                .iter()
                .for_each(|name| std::fs::remove_file(at(name)).unwrap());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR77: a file says whether somebody else has it by another name.
    #[test]
    fn a_file_says_whether_it_has_another_name() {
        let path = std::env::temp_dir().join(format!("slean-os-names-{}", std::process::id()));
        let other = path.with_extension("other");
        let _ = std::fs::remove_file(&other);
        std::fs::write(&path, "one").unwrap();
        // (opened anew each time: a disk may keep an open file's name after it was removed)
        let is = |name: &Path| has_other_names(&File::open(name).unwrap()).unwrap();
        assert!(!is(&path));
        std::fs::hard_link(&path, &other).unwrap();
        assert!(is(&path) && is(&other));
        std::fs::remove_file(&path).unwrap();
        assert!(!is(&other));
        std::fs::remove_file(other).unwrap();
    }

    /// spec 006 FR20, spec 017 FR60: a lock on a file is one opening's alone, or many's that share it, and goes with the file; and what's in the file everybody reads and writes meanwhile, by any
    /// other opening of it.
    #[test]
    fn a_lock_keeps_nobody_from_the_file() {
        // (a program that another test starts has all files of this process for a moment, and so their locks)
        if !crate::tests::goes_on_alone("files::tests::a_lock_keeps_nobody_from_the_file") {
            return;
        }
        let path = std::env::temp_dir().join(format!("slean-os-lock-{}", std::process::id()));
        std::fs::write(&path, "before").unwrap();
        let open = || File::options().read(true).write(true).open(&path).unwrap();
        let has = |file: &File, shared| lock(file, shared, false).unwrap();
        let (one, other, third) = (open(), open(), open());
        assert!(lock(&one, false, true).unwrap());
        assert!(!has(&other, false) && !has(&other, true));
        (&third).write_all(b"during").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"during");
        drop(one);
        assert!(has(&other, true) && has(&third, true));
        assert!(!has(&open(), false));
        drop((other, third));
        // (std's, of whom some of slean's files are)
        let one = open();
        assert!(has(&one, false));
        assert!(open().try_lock().is_err());
        drop(one);
        let one = open();
        one.lock().unwrap();
        assert!(!has(&open(), true));
        drop(one);
        std::fs::remove_file(path).unwrap();
    }
}
