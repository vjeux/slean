# Plan: the tier-2 glue macros (spec 016, SAFETY.md tier 2)

Generated glue files contain only these macro invocations; the macros live in `lean-obj` (frontend owns it; IR owns the syntax and the generator). Every decision (symbol forms, borrow flags, handle layouts, `_redArg` maps, boxing, storage) is made by the generator from the IR and written out explicitly; the macros only expand it. Conversions go through two traits in `lean_obj::ffi`: `Arg` (an owned handle passes `into_raw`, `&T` passes `as_raw`, scalars, `bool` and `char` pass their C types) and `Ret` (a handle comes back with `from_raw`, scalars as themselves).

## import!: calls into compiled Lean

```rust
lean_obj::import! {
    /// `Lean.Expr.hash`
    pub fn expr_hash(e: &Expr) -> u64 = "l_Lean_Expr_hash";
    /// `Lean.Meta.inferType`: own arguments first, then the handle's slots (`m..`, `m.abi_args()`
    /// in order); `_` is an erased argument (`box(0)`); the world is never passed.
    pub fn infer_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> = "l_Lean_Meta_inferType"(e, m..);
}
```

An `EIO` result decodes its `EST.Out` with `lean_obj::closure::decode_est_out`, which keeps an exclusive cell for the next `est_out` (heartbeat parity with compiled Lean's reuse).

## global!: constants (spec 016 FR7)

```rust
lean_obj::global! {
    /// `Lean.interruptExceptionId`
    pub static INTERRUPT_EXCEPTION_ID: InternalExceptionId = "l_Lean_interruptExceptionId";
}
```

It reads the variable and hands out a new reference (or `&'static T` for a persistent object); never a call.

## export!: entries of ported declarations

One invocation per ported declaration, with every symbol form its IR has (spec 016 FR1):

```rust
lean_obj::export! {
    module "Lean.Meta.InferType";
    /// `Lean.Meta.getLevel`
    decl "Lean.Meta.getLevel" = crate::infer_type::get_level;
    fn "l_Lean_Meta_getLevel"(e: Expr, m: MetaM[ctx, st, cctx, cst]) -> eio Level;
    boxed "l_Lean_Meta_getLevel___boxed";
    red_arg "l_Lean_Meta_getLevel___redArg"(e, m[st, cst]) boxed "l_Lean_Meta_getLevel___redArg___boxed";
}
```

- `fn` lists the full form's parameters in compiled order: own ones (owned `T`, borrowed `&T`, scalars) and the handle with its slot names; the Rust function takes the handle first (`&mut MetaM`), then the own parameters, owned or `&` as listed (spec 016 FR4).
- `eio T` encodes the result into `EST.Out` with `est_out` (reusing the incoming cell when exclusive); a plain `T` returns it; `T` scalar returns its C type.
- `boxed`: every argument boxed and owned, the world as `box(0)`; unbox scalars, call the full form, release the borrowed objects, box a scalar result.
- `red_arg`: the reduced form's parameters, named from the full form's; slots it does not list are poisoned with `box(0)` in the handle built with `FromArgs::from_args` (spec 016 FR5); its `boxed` releases only kept borrowed objects.
- Check mode: with state cells (the handle's `st` slots it keeps, `ST.Ref` arguments) through `crosscheck_m::monadic` with those cells; otherwise `port::object`/`port::scalar`. `SLEAN_RUST` off forwards to the original.
- Panics are caught at the frame and abort with a report (SAFETY.md §4.10).
- `unchecked` after `decl` (tactics' dictionary forms such as `Lean.Meta.repeat'`): the entry runs the port without `port::object`; their check is a differential harness.
- A polymorphic result (`MetaM α`) is instantiated with `Obj` at the call.

## trampoline!: closures

Closures over Rust functions use `lean_obj::closure` (elaborator core's), which already builds them over the handle's slots; the generator emits `trampoline!` only where a registration needs a C symbol to close over (`l_f___boxed` of a ported `f` is its export!'s `boxed` form).

## init!: module initialization (spec 016 FR2, FR3)

```rust
lean_obj::init! {
    module "Lean.Compiler.LCNF.Basic";
    imports [Lean_Meta_Instances, Lean_Compiler_ExternAttr, ...];      // every import, header order
    runtime [Lean_Meta_Instances, ...] meta [];                        // emitInitFn's phases
    steps runtime [constant "Lean.Compiler.LCNF.instInhabitedPurity.default", ...]
          meta [constant "Lean.Compiler.LCNF.Arg._auto_1", ...];
    port_init crate::lcnf::basic::init;                                // ports.txt `init` line, optional
}
```

Each `constant` step evaluates the declaration's IR body in slean-ir's interpreter at startup and stores the value where both sides read it (the Rust global and the original's storage); an init entry calls its init function; a registration evaluates its `_regBuiltin` body in the interpreter, whose `pap f._boxed` resolves to the export's symbol. This replaces frontend's generated translations.
