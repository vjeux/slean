//! spec 003 FR2: tables of atomic integers that start at zero, allocated zeroed (the system's
//! zero pages) and written once per page up front.

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

mod sealed {
    pub trait Sealed {}
    impl Sealed for std::sync::atomic::AtomicU64 {}
    impl Sealed for std::sync::atomic::AtomicU32 {}
}

/// An atomic integer with the size, alignment and bit validity of its integer type (`AtomicU64`
/// and `AtomicU32`, the only ones: the trait is sealed).
pub trait ZeroAtomic: Sync + sealed::Sealed {
    /// The integer type.
    type Int: Clone + Default;
    /// Stores zero (a write the compiler keeps).
    fn touch(&self);
}

impl ZeroAtomic for AtomicU64 {
    type Int = u64;
    fn touch(&self) {
        self.store(0, Ordering::Relaxed);
    }
}

impl ZeroAtomic for AtomicU32 {
    type Int = u32;
    fn touch(&self) {
        self.store(0, Ordering::Relaxed);
    }
}

/// `n` atomics holding zero, allocated zeroed and written once per page.
pub fn zeroed_atomics<A: ZeroAtomic>(n: usize) -> Vec<A> {
    let zeros: Vec<A::Int> = vec![A::Int::default(); n];
    let mut zeros = std::mem::ManuallyDrop::new(zeros);
    // The size and alignment the conversion below relies on, checked at compile time for every
    // `ZeroAtomic` it is instantiated with.
    const {
        assert!(
            std::mem::size_of::<A>() == std::mem::size_of::<A::Int>()
                && std::mem::align_of::<A>() == std::mem::align_of::<A::Int>()
        )
    };
    // SAFETY: tier 1 (SAFETY.md): `AtomicU64` and `AtomicU32` (the only `ZeroAtomic`s: the
    // trait is sealed) have the size, alignment and bit validity of `u64` and `u32`, and the
    // vector's buffer, length and capacity move to the new vector unchanged.
    let v =
        unsafe { Vec::from_raw_parts(zeros.as_mut_ptr() as *mut A, zeros.len(), zeros.capacity()) };
    // Write every page once now, on a few threads. A page threads read before any write maps the
    // shared zero page, and their first write to it then replaces that mapping, which interrupts
    // every core running one of them (a TLB shootdown): on the arena Mathlib export, the kernel's
    // workers lost 5% of their user cycles to it.
    // One part per thread of the process's budget, which lends as many as it has left (spec 010
    // FR58).
    let step = (4096 / std::mem::size_of::<A>()).max(1);
    let threads = slean_base::concurrency::budget();
    let per = v.len().div_ceil(threads).div_ceil(step).max(1) * step;
    let parts: Vec<&[A]> = v.chunks(per).collect();
    slean_base::concurrency::par_for(parts.len(), |k| {
        for a in parts[k].iter().step_by(step) {
            a.touch();
        }
    });
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR2: a zeroed table holds zeros, as many as asked for, of either width.
    #[test]
    fn zeroed_atomics_hold_zeros() {
        for n in [0usize, 1, 1000, 5000] {
            let a: Vec<AtomicU64> = zeroed_atomics(n);
            assert_eq!(a.len(), n);
            assert!(a.iter().all(|x| x.load(Ordering::Relaxed) == 0));
            let b: Vec<AtomicU32> = zeroed_atomics(n);
            assert_eq!(b.len(), n);
            assert!(b.iter().all(|x| x.load(Ordering::Relaxed) == 0));
        }
        let t: Vec<AtomicU32> = zeroed_atomics(10);
        t[3].store(7, Ordering::Relaxed);
        assert_eq!(t[3].load(Ordering::Relaxed), 7);
    }
}
