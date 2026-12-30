//! Cranelift's register allocator (`regalloc2`, as published) under its own name, which shows what it made of a function to whoever
//! compiles it (spec 048 FR11), and takes another answer from him (spec 015 FR112, FR125).
//!
//! Cranelift gets this crate by `[patch.crates-io]` and calls [`run_with_ctx`], as ever; it keeps the allocator's answer to itself. Where
//! the thread that compiles has asked for it ([`shown`]), the function and its places are shown before they become machine code, and what
//! he gives stands in the place of the allocator's answer. Nothing else is different: what's published is neither copied nor changed.
#![forbid(unsafe_code)]

pub use allocator::*;

use std::cell::RefCell;
use std::rc::Rc;

/// A function of the machine's instructions with its variables, and where the allocator put them.
pub struct Shown<'a> {
    pub func: &'a dyn Function,
    pub env: &'a MachineEnv,
    pub made: &'a Output,
    /// Each block's instructions and the moves between them by such an answer of the allocator's, in the order in which Cranelift writes
    /// them out: its own iterator's.
    pub steps: &'a dyn Fn(&Output) -> Vec<Vec<InstOrEdit<'_>>>,
}

/// Who is shown the functions. Where he gives an answer of his own, it takes the place of the allocator's.
pub type Sees = dyn Fn(&Shown<'_>) -> Option<Output>;

thread_local! {
    static SEES: RefCell<Option<Rc<Sees>>> = const { RefCell::new(None) };
}

/// Runs `compiles` with each function that this thread compiles in it shown to `sees`.
pub fn shown<T>(sees: Rc<Sees>, compiles: impl FnOnce() -> T) -> T {
    /// (also where `compiles` is left by a panic)
    struct Before(Option<Rc<Sees>>);
    impl Drop for Before {
        fn drop(&mut self) {
            SEES.set(self.0.take());
        }
    }
    let _before = Before(SEES.replace(Some(sees)));
    compiles()
}

/// The published function of this name, and what it made shown to whoever asked.
pub fn run_with_ctx<'a, F: Function>(
    func: &F,
    env: &MachineEnv,
    options: &RegallocOptions,
    ctx: &'a mut Ctx,
) -> Result<&'a Output, RegAllocError> {
    allocator::run_with_ctx(func, env, options, ctx)?;
    if let Some(sees) = SEES.with_borrow(Clone::clone) {
        fn each<'f, F: Function>(
            func: &'f F,
        ) -> impl for<'m> Fn(&'m Output) -> Vec<Vec<InstOrEdit<'m>>> + use<'f, F> {
            move |made| of_each_block(func, made)
        }
        let steps = each(func);
        let better = sees(&Shown {
            func,
            env,
            made: &ctx.output,
            steps: &steps,
        });
        if let Some(better) = better {
            ctx.output = better;
        }
    }
    Ok(&ctx.output)
}

fn of_each_block<'m>(func: &impl Function, made: &'m Output) -> Vec<Vec<InstOrEdit<'m>>> {
    let of = |b| made.block_insts_and_edits(func, Block::new(b)).collect();
    (0..func.num_blocks()).map(of).collect()
}
