//! Large blocks of the C library's: what one had goes back to the system as soon as it's freed (spec 010 FR125). Each system needs something else for that, which is all here, and whoever has such blocks does the
//! same on each. He says from which size on it's to be ([`go_back_above`]), tells of each that he gets ([`comes`]) and before he frees it ([`goes`]), and asks whether the C library may give one another size
//! ([`may_get_another_size`]).

use core::sync::atomic::{AtomicUsize, Ordering};

/// How long a huge page is, of which Linux makes a large block, on x86-64, and on ARM64 with pages of 4 KiB. No shorter block is large.
pub const HUGE_PAGE: usize = 2 << 20;

/// What a block of more bytes than this has goes back when it's freed.
///
/// - **glibc** gives such a block pages of its own, unless an arena has room for it anyway: this is its threshold for that. Where nobody sets it, it grows with what's freed, but never past 32 MiB.
/// - **macOS** is told of the block's pages ([`goes`]), once a process says from which size on.
/// - **Windows'** heaps do that by themselves.
static ABOVE: AtomicUsize = AtomicUsize::new(if cfg!(target_os = "macos") {
    usize::MAX
} else {
    32 << 20
});

/// See [`ABOVE`]. For a process that has just begun: whoever has large blocks by then has told nobody of them.
pub fn go_back_above(size: usize) {
    ABOVE.store(size, Ordering::Relaxed);
}

/// See [`ABOVE`].
#[inline]
pub fn above() -> usize {
    ABOVE.load(Ordering::Relaxed)
}

/// Whether what a block of `size` bytes has goes back when it's freed, and that's more than a huge page.
#[inline]
pub fn is_large(size: usize) -> bool {
    size > above().max(HUGE_PAGE)
}

/// The C library has just given the block at `p`, where it was asked for `size` bytes.
///
/// - Linux is asked for huge pages for a large one: many systems give such only to who asks. (What the block gets later, as it grows, are such, too.)
/// - macOS is told that a large one's pages are in use again ([`goes`]). No byte of them changes.
///
/// # Safety
/// As it says, and only the caller has the block.
#[inline]
pub unsafe fn comes(p: *mut u8, size: usize) {
    if !is_large(size) {
        return;
    }
    let (from, to) = (p.addr(), p.addr() + size);
    match cfg!(target_os = "macos") {
        true => {
            let (from, to) = whole_pages(from, to);
            // SAFETY: whole pages of the block's.
            unsafe { crate::take_back(from, to - from) };
        }
        // (from the beginning of its mapping on, where the C library has a few words of its own)
        false => {
            let from = from & !(crate::page_size() - 1);
            crate::pages::on_huge_pages(from, to - from);
        }
    }
}

/// The block at `p`, for which the C library was asked for `size` bytes, is about to be freed: macOS is told that a large one's pages are free.
///
/// Its C library keeps blocks for whoever asks next, from macOS 26 on 64 of any size above 2 MiB. The system takes their memory once another program needs it, but until then it counts as this process's: 700 MiB
/// after a few tables of up to 64 MiB. A `lake build` goes by that count, and would take fewer modules into its process than there's room for.
///
/// (Code that asks the C library by itself, as a C++ library does, may get such a block and says nothing. It can use it as any other, but the block doesn't count then.)
///
/// # Safety
/// As it says, and nobody reads what's in the block any more.
#[inline(always)]
pub unsafe fn goes(p: *mut u8, size: usize) {
    if cfg!(target_os = "macos") && is_large(size) {
        let (from, to) = whole_pages(p.addr(), p.addr() + size);
        // SAFETY: whole pages of the block's, whose bytes nobody wants any more. What the C library writes there itself it writes afterwards.
        unsafe { crate::give_back(from, to - from) };
    }
}

/// Whether the C library may give a block of `size` bytes another size (`realloc`), rather than whoever has it takes a new one and copies it.
///
/// It may not with a large one on macOS. Where the block lies elsewhere afterwards, `realloc` has freed the old one, of which nobody could tell the system before ([`goes`]), and moved its pages in a way that the
/// system loses count of: of 192 MiB that were live it said 347, and 251 once they were freed (macOS 26; 15 said between 145 and 337). A copy takes no longer there.
#[inline]
pub fn may_get_another_size(size: usize) -> bool {
    !(cfg!(target_os = "macos") && is_large(size))
}

/// The part of `[from, to)`, more than a huge page, that whole pages of the system's make up.
fn whole_pages(from: usize, to: usize) -> (usize, usize) {
    let page = crate::page_size();
    (from.next_multiple_of(page), to & !(page - 1))
}
