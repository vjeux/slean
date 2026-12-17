//! Port of Lean v4.36.0's `src/Lean/DocString/Types.lean` (Copyright Lean FRO, LLC; Apache 2.0)
//! on the safe API (docstring track): the casts, the empty elements and `Append (Inline i)`. The
//! module's derived instances are the derive generator's (`derived`).

use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Append;
use lean_types::lean::doc_string::types::{
    Block, BlockApi as _, Inline, InlineApi as _, InlineView, Part,
};

/// `Inline.cast h x`: `x`, the proof erased.
#[lean_obj::lean_export("Lean.Doc.Inline.cast", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn inline_cast(x: &Inline<Obj>) -> Inline<Obj> {
    x.clone()
}

/// `Block.cast h h' x`: `x`, the proofs erased.
#[lean_obj::lean_export("Lean.Doc.Block.cast", erased = [0, 1, 2, 3, 4, 5], boxed, red_arg(x6 borrowed), red_arg_boxed)]
pub fn block_cast(x: &Block<Obj, Obj>) -> Block<Obj, Obj> {
    x.clone()
}

/// `Part.cast h h' h'' x`: `x`, the proofs erased.
#[lean_obj::lean_export("Lean.Doc.Part.cast", erased = [0, 1, 2, 3, 4, 5, 6, 7, 8], boxed, red_arg(x9 borrowed), red_arg_boxed)]
pub fn part_cast(x: &Part<Obj, Obj, Obj>) -> Part<Obj, Obj, Obj> {
    x.clone()
}

/// `Inline.empty`: `.concat #[]`.
#[lean_obj::lean_export("Lean.Doc.Inline.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inline_empty() -> Inline<Obj> {
    Inline::concat(LArray::from_vec(Vec::new()))
}

/// `Block.empty`: `.concat #[]`.
#[lean_obj::lean_export("Lean.Doc.Block.empty", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn block_empty() -> Block<Obj, Obj> {
    Block::concat(LArray::from_vec(Vec::new()))
}

/// The elements of a `.concat`.
fn concat_of(x: &Inline<Obj>) -> Option<LArray<Inline<Obj>>> {
    match x.view() {
        InlineView::Concat { content } => Some(content.clone()),
        _ => None,
    }
}

/// `Append (Inline i)`'s `append`: concatenations merged, empty ones dropped.
#[lean_obj::lean_export("Lean.Doc.instAppendInline._redArg._lam_0")]
pub fn inline_append(x: Obj, y: Obj) -> Obj {
    let (x, y) = (Inline::<Obj>::from_obj(x), Inline::<Obj>::from_obj(y));
    let r = match (concat_of(&x), concat_of(&y)) {
        (Some(xs), _) if xs.is_empty() => y,
        (_, Some(ys)) if ys.is_empty() => x,
        (Some(xs), Some(ys)) => {
            let mut v: Vec<Inline<Obj>> = xs.iter().cloned().collect();
            v.extend(ys.iter().cloned());
            Inline::concat(LArray::from_vec(v))
        }
        (Some(xs), None) => Inline::concat(xs.push(y)),
        (None, Some(ys)) => {
            let mut v = vec![x];
            v.extend(ys.iter().cloned());
            Inline::concat(LArray::from_vec(v))
        }
        (None, None) => Inline::concat(LArray::from_vec(vec![x, y])),
    };
    r.into_obj()
}

mod paps {
    lean_obj::import! {
        /// `Append (Inline i)`'s `append`.
        pub pap fn append() -> lean_obj::closure::Closure = "l_Lean_Doc_instAppendInline___redArg___lam__0" / 2;
    }
}

/// `instAppendInline` (spec 002 FR16): an `import!` pap of its ported method.
#[lean_obj::lean_export("Lean.Doc.instAppendInline", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_append_inline() -> Append<Inline<Obj>> {
    Append::from_obj(paps::append().into_obj())
}
