//! spec 031 FR129: whether a file's stamp tells what the file holds. A plan keeps the stamps of the files
//! a run read in place of their bytes, so a read whose stamp says nothing of them is no input it can hold.

use slean_base::file::{FileId, Kind};
use std::path::Path;

/// Whether `stamp`, of a file that was read, tells what the file holds, `keeps_times` being whether its
/// file system keeps its files' times ([`keeps_times`]): not a device's, a pipe's or a socket's. (A
/// directory opened gives no bytes.)
pub(super) fn stamp_tells_content(stamp: &FileId, keeps_times: impl FnOnce() -> bool) -> bool {
    match stamp.kind() {
        Kind::Dir => true,
        Kind::File => keeps_times(),
        Kind::Link | Kind::Other => false,
    }
}

/// Whether the file system `path` lies on keeps its files' times: one known to. The kernel makes up the
/// files of others as they are read (`/proc`, `/sys`), regular files whose times say nothing of it.
#[cfg(unix)]
pub(super) fn keeps_times(path: &Path) -> bool {
    nix::sys::statfs::statfs(path).is_ok_and(|fs| known(&fs))
}

#[cfg(not(unix))]
pub(super) fn keeps_times(_: &Path) -> bool {
    true
}

/// By the numbers of `linux/magic.h`, and of the file systems that define their own.
#[cfg(target_os = "linux")]
fn known(fs: &nix::sys::statfs::Statfs) -> bool {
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
    u32::try_from(fs.filesystem_type().0).is_ok_and(|t| KEEP_TIMES.contains(&t))
}

#[cfg(all(unix, not(target_os = "linux")))]
fn known(fs: &nix::sys::statfs::Statfs) -> bool {
    const KEEP_TIMES: &[&str] = &[
        "apfs", "hfs", "msdos", "exfat", "ntfs", "cd9660", "udf", "nfs", "smbfs", "macfuse",
        "osxfuse",
    ];
    KEEP_TIMES.contains(&fs.filesystem_type_name())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// spec 031 FR129: the stamp of a file on a disk stands for its content; a device's does not, nor that
    /// of a file the kernel makes up as it is read, which is a regular file by its stamp.
    #[test]
    fn a_made_up_file_s_stamp_says_nothing_of_it() {
        let tells = |p: &Path| {
            let stamp = FileId::at(p, true).expect("a stamp");
            (stamp.kind(), stamp_tells_content(&stamp, || keeps_times(p)))
        };
        assert_eq!(tells(&std::env::current_exe().unwrap()), (Kind::File, true));
        assert_eq!(tells(&std::env::temp_dir()), (Kind::Dir, true));
        assert_eq!(tells(Path::new("/dev/null")), (Kind::Other, false));
        #[cfg(target_os = "linux")]
        for made_up in ["/proc/uptime", "/proc/self/stat"] {
            assert_eq!(tells(Path::new(made_up)), (Kind::File, false), "{made_up}");
        }
    }
}
