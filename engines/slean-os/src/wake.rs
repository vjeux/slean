//! One word from one thread to another, which sleeps until it's said: by a signal's handler, too.

/// Something that's said once, or never.
pub struct Wake(imp::Wake);

impl Wake {
    /// `None` where the system refuses it. (macOS marks it as one that no program inherits once it's there. So whoever starts programs on other threads calls this while none is started.)
    pub fn new() -> Option<Wake> {
        imp::Wake::new().map(Wake)
    }

    /// Says it. Whether that could be done: a call of the system's, which takes no lock of this process and no memory.
    pub fn up(&self) -> bool {
        self.0.up()
    }

    /// The calling thread, the only one that does, waits until it's said. `false` where nobody can say it any more: somebody else's code has closed what it goes by.
    pub fn waits(&self) -> bool {
        self.0.waits()
    }
}

/// A pipe: whoever waits reads a byte.
#[cfg(unix)]
mod imp {
    use core::ffi::c_int;
    use std::io::Error;

    pub struct Wake([c_int; 2]);

    impl Wake {
        pub fn new() -> Option<Wake> {
            let mut ends = [0; 2];
            // SAFETY: room for the two descriptors that the call makes, which are this one's.
            let is_made = unsafe { libc::pipe(ends.as_mut_ptr()) } == 0;
            ends.into_iter()
                .filter(|_| is_made)
                .for_each(crate::start::stays);
            is_made.then_some(Wake(ends))
        }

        pub fn up(&self) -> bool {
            // SAFETY: a byte of this program's, to a pipe of its own.
            unsafe { libc::write(self.0[1], b"!".as_ptr().cast(), 1) == 1 }
        }

        pub fn waits(&self) -> bool {
            let mut byte = 0u8;
            loop {
                // SAFETY: room for the byte.
                match unsafe { libc::read(self.0[0], (&raw mut byte).cast(), 1) } {
                    1 => return true,
                    -1 if Error::last_os_error().raw_os_error() == Some(libc::EINTR) => {}
                    _ => return false,
                }
            }
        }
    }
}

/// An event.
#[cfg(windows)]
mod imp {
    use core::ptr::null;
    use windows_sys::Win32::Foundation::{HANDLE, WAIT_OBJECT_0};
    use windows_sys::Win32::System::Threading as threads;

    /// Its handle, a number that any thread may use.
    pub struct Wake(isize);

    impl Wake {
        pub fn new() -> Option<Wake> {
            // SAFETY: a new event without a name, which no program inherits.
            let event = unsafe { threads::CreateEventW(null(), 0, 0, null()) };
            (!event.is_null()).then_some(Wake(event as isize))
        }

        pub fn up(&self) -> bool {
            // SAFETY: this one's event, which stays open.
            unsafe { threads::SetEvent(self.0 as HANDLE) != 0 }
        }

        pub fn waits(&self) -> bool {
            let event = self.0 as HANDLE;
            // SAFETY: as above.
            unsafe { threads::WaitForSingleObject(event, threads::INFINITE) == WAIT_OBJECT_0 }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR40: a thread that waits goes on once another one says so, and one that comes later finds it said.
    #[test]
    fn who_waits_goes_on_once_it_is_said() {
        for says_it_first in [false, true] {
            let wake: &'static Wake = Box::leak(Box::new(Wake::new().unwrap()));
            if says_it_first {
                assert!(wake.up());
            }
            let waits = std::thread::spawn(|| wake.waits());
            if !says_it_first {
                std::thread::sleep(core::time::Duration::from_millis(20));
                assert!(!waits.is_finished() && wake.up());
            }
            assert!(waits.join().unwrap());
        }
    }
}
