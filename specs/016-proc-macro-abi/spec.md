**ID**: `016-proc-macro-abi` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 002, spec 003, spec 010

# The proc-macro ABI

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Compiled Lean code (user packages, `#eval`, the IR interpreter) and slean's Rust meet at Lean's
C ABI: symbols, calling conventions and object layouts. slean writes that ABI down in ordinary
Rust, on the items it describes, expanded by procedural macros when the crate compiles, with no
generated glue in the tree.

- `#[lean_export]` gives a Rust function the C entries of the Lean declaration it implements,
  read off its signature.
- `#[lean_struct]` and `#[lean_enum]` lay out a Lean structure or inductive type as Lean does and
  give it a safe handle whose views check each object's shape, so a wrong assumption panics with
  the type's name instead of reading out of bounds.
- `#[derive(Lean…)]` writes the instances Lean's deriving handlers would, and
  `#[derive(LakeConfig)]` Lake's configuration encoders and decoders.
- `cargo xtask abi-verify` checks every attribute and every `import!` against the IR Lean
  compiles, before a push lands: a wrong borrow, arity or symbol fails the push, not a program.

## Terms

- **Handle**: `lean_obj::Lean<kinds::T>`, an owned reference to a Lean value of type `T`; the trait `<T>Api` holds its constructors, getters and updates.
- **View**: `t.view()`, the borrowed destructuring of a value: an enum of constructors with their fields (inductives) or a struct of fields (structures).
- **Shape**: what a constructor object's header says: boxed scalar or object, tag, number of object fields, size of the scalar area.
- **Slot signature**: a symbol's C signature with views erased (objects as `Obj`, `&Obj` when borrowed; scalars and monad handles as they are; an `EIO` result as `Result<_, Obj>`), on which an `import!` and the port that defines the symbol agree.
- **IR**: the compiled signature Lean gives a declaration: its C parameters, their types and borrow flags (`@&`), and its result.

## Requirements

- **FR1 — Owned-only constructors.** A constructor MUST take every object field by value, so that exactly one owned reference moves into the new object; no constructor takes a raw pointer or a borrowed field.
- **FR2 — Shape-checked views.** `view()` and every field getter MUST check the object's shape (boxed scalar or constructor object, tag, field count, scalar size) against the constructor's layout before handing out a field, and field and scalar accesses MUST be bounds-checked.
- **FR3 — Wrong shapes panic.** A value of the wrong shape MUST panic with the type's name and MUST NOT read outside the object.
- **FR4 — Functional updates.** `with_<field>` MUST update the object in place when it is the only reference and copy it otherwise, so that every other holder keeps its value.
- **FR5 — Scalars after `usize` fields.** A scalar field of a constructor that also has `usize` fields MUST be read and written at Lean's offset: past the `usize` fields, which begin the scalar area (Lean stores the offset relative to their end).
- **FR6 — Ported declarations are attributes.** `#[lean_obj::lean_export("<declaration>", …)]` on the Rust function that implements a ported Lean declaration MUST declare the declaration's C entries from the function's signature: a first argument `&mut H<'_>` is the monad handle (`monad = H` names it when the type does not), whose slots follow the explicit arguments in C (a scalar reader's value as an unboxed `u8`) with the world last, and the result `R<T, …>` is the `EIO` result of `T`; each other argument is the next explicit argument, `&T` borrowed, `T` owned, `bool`, `char`, `u8`…`u64`, `usize`, `f32` and `f64` unboxed. The attribute's options (`erased`, `io`, `world`, `symbol`, `boxed`, `red_arg`, …) state only what the signature cannot. A function of no argument, handle, world or erased argument is a constant and defines no C entry.
- **FR7 — The entries an attribute defines.** `#[lean_export]` MUST expand, next to the function, to the declaration's C entries: the full form under the declaration's `Name.mangle` (`l_…`), or under `symbol`; with `boxed`, the `___boxed` form under the mangled `<declaration>._boxed`, which takes every argument as an owned object (past 16 parameters, as one array, as compiled Lean's does), unboxes the scalars, releases the borrowed objects after the call and boxes a scalar result; with `red_arg(…)`, the `_redArg` form under the mangled `<declaration>._redArg`, which passes the Rust function the arguments it keeps, each as the reduced form takes it, and `box(0)` (0 for a scalar) for every other; with `red_arg_boxed`, that form's `___boxed`. An `EIO` result MUST come back as compiled Lean's `EST.Out`, an enumeration in it boxed as its representation.
- **FR8 — Calls between ports stay in Rust.** Each `#[lean_export]` function MUST put its slot entry, the function under its symbol's slot signature, in the binary's `slean_exports` link section (`.slexp$*` on Windows); an `EIO` result of a numeric scalar has none. An `import!` item marked `#[slot]`, neither generic nor taking a Rust callback, whose symbol has an entry of its own slot signature MUST call that function directly, without the C entry, and MUST call the C entry when the symbol has no entry or one of another signature.
- **FR9 — Structures are attributes.** A Lean structure MUST be written as a Rust `struct` under `#[lean_obj::lean_struct("<name>")]`, one named field per stored Lean field in Lean's order (erased ones left out). The macro MUST place the fields as Lean's `setCtorLayout` does, from their types: objects in order, then `usize`/`isize` slots, then the other scalars from 8 bytes down to 1, each size in field order (an enumeration field gives its size with `#[lean(scalar = u8)]`, `u16`, `u32` or `u64`), refusing a constructor Lean would spill (256 object fields or more). It MUST emit the view `<N>View`, the `lean_obj::Kind` of the module's marker `kinds::<N>`, the handle `type N = lean_obj::Lean<kinds::N>` and `<N>Api`: `mk`, and a getter and a `with_<field>` per field.
- **FR10 — Inductive types are attributes.** A Lean inductive type MUST be written as a Rust `enum` under `#[lean_obj::lean_enum("<name>")]`, one variant per constructor in Lean's order, the variant's position its constructor index. An enumeration (every constructor nullary) MUST stay a Rust enum whose discriminants are the indices, `#[repr(u8)]` under 256 constructors (`u16` under 65,536, else `u32`), with `from_repr` and `BoxedScalar`, since Lean passes it unboxed. In any other inductive type a nullary constructor MUST be the boxed scalar of its index and one with fields a constructor object of tag its index, its fields laid out as a `#[lean_struct]`'s are; the macro MUST emit the view enum `<N>View`, the `Kind` of `kinds::<N>`, the handle and `<N>Api`, a function per constructor.
- **FR11 — In-place field updates.** *(review)* `#[lean_struct]` MUST give each object field an `update_<field>(self, f)` that takes the field out of the object (copying the object first only when it is shared), applies `f` and sets the result back, so that `f` gets the field exclusive when nothing else holds it.
- **FR12 — Lean's derived instances.** `#[derive(…)]` on a `#[lean_struct]` or `#[lean_enum]` MUST write Lean's instances over the item's own fields and constructors: `LeanBEq`, `LeanHashable`, `LeanRepr`, `LeanToJson`, `LeanFromJson`, `LeanOrd`, `LeanDecidableEq` and `LeanRpcEncodable` as Lean's deriving handlers (`Lean/Elab/Deriving/*.lean`, `Lean/Server/Rpc/Deriving.lean`) write them (field order, JSON keys and `?` fields, error texts), `LeanInhabited` the default its `#[lean(default = …)]` gives, `LeanConfig` the descriptor spec 002 FR20's configuration elaborator reads. For every derived class but `LeanConfig` and `LeanRpcEncodable` it MUST also define the function of the instance's method (`<namespace>.inst<Class><Type>.<method>`), generic over the runtime of the crate that exports it, a parametric type's taking its type parameters' instances first; and a `#[lean_enum]` MUST define its eliminators `T.<ctor>.elim` and `T.ctorElim` (unless `#[lean(skip(Elim))]`), which apply the continuation to the constructor's stored fields in Lean's order.
- **FR13 — Lake's configuration encoders are derived.** `#[derive(LakeConfig)]` MUST write the `T.mkDeclFields` and `T.toToml` that Lake's `gen_lean_encoders%` and `gen_toml_encoders%` define for its seven configuration types, from each type's description in slean-lake's `src/config/encoding.rs`: one step per `addDeclField`/`insertField` of the chain, in Lake's order, with its strategy (`addDeclFieldD`, `addDeclFieldNotEmpty`, `addDeclField?`, the `ToLean?` one, `insertD`, `smartInsert`), the field read from the configuration by its layout (a parent's field through the parent's projection), and the encoder, equality and `ConfigField` (`ConfigProj.mkDefault`) the elaborated term names, built by calling their instance functions. With `#[lake(.., export)]` each function MUST carry its declaration's `#[lean_export]`. The descriptions follow Lake's elaborated definitions token for token: a change to Lake's chains is a change to them.
- **FR14 — Lake's configuration TOML decoders are derived.** The same `#[derive(LakeConfig)]` MUST write the `T.decodeToml` that Lake's `gen_toml_decoders%` defines for its ten configuration types (`decodeTomlConfig` over `T`'s private `ConfigTomlInfo`): the table folded in its items' order (`RBDict.foldM`), each key naming a field (a key inserted twice keeping the last insert; the deprecated keys are fields of their own) decoded with the field's `DecodeToml` instance and set through its `ConfigField`'s `ConfigProj.set` (`decodeFieldCore`: a failed decode keeps the configuration and its errors), or handed to a custom `DecodeField` instance's function; any other key skipped.
- **FR15 — abi-verify checks every attribute against the IR.** `cargo xtask abi-verify` MUST check every `#[lean_export]` the default Lean version compiles against the declaration's IR, writing nothing: the C symbol; the number of C arguments and each one's kind (erased, the world, a handle slot and its ownership, a scalar's C type, an enumeration's representation, an object borrowed or owned, any two views of one object ownership agreeing); the result's class (`()`, a scalar, an object or an `EIO` result); the monad handle; the boxed and `_redArg` forms; and whether the declaration is a constant. Any difference MUST fail the run, naming the attribute's file and line and each difference. The pre-push checks (`cargo xtask submit`, and the lander's) MUST run it and refuse a push it fails.
- **FR16 — abi-verify checks every import against the IR.** `cargo xtask abi-verify` MUST also check every `lean_obj::import!` item the default Lean version compiles whose symbol a Lean module declares: the C arguments it passes (a parameter `T` owned, `&T` borrowed, a scalar by value, `_` erased, `m..N` the handle's slots, borrowed unless listed `owned`) MUST match the callee's IR parameters in number (a void parameter is none) and ownership, so that no import borrows what its callee consumes (a double free) or hands over what it only borrows (a leak); a `pap` item's arity MUST be its callee's number of parameters, each an owned object.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `structure_constructor_getters_and_updates`; `make_mut_copies_shared_objects` | unit |
| FR2 | `inductive_constructors_and_views`; `fieldless_structures_are_boxed_scalars`; `ctor_fields_and_scalars_are_checked` | unit |
| FR3 | `a_wrong_shape_panics`; `out_of_range_fields_panic`; `out_of_range_scalars_panic` | unit |
| FR4 | `structure_constructor_getters_and_updates`; `make_mut_copies_shared_objects` | unit |
| FR5 | `scalars_follow_usize_fields` | unit |
| FR6 | `a_monadic_function_takes_its_handles_slots`; `a_base_io_function_takes_the_world_and_returns_plain`; `a_function_of_no_argument_is_a_constant`; `scalar_slots_are_words_in_the_handle`; `arguments_round_trip` | unit |
| FR7 | `symbols_are_leans_mangled_names`; `boxed_forms_past_sixteen_parameters_take_an_array`; `red_arg_keeps_only_its_cells`; `eio_enumerations_are_boxed_representations`; `oracle lean-tests` | unit, integration |
| FR8 | `an_import_calls_the_registered_rust_entry`; `the_entries_are_readable` | unit |
| FR9 | `fields_take_lean_s_places`; `lean_base_message_layout`; `lean_trace_data_layout`; `lean_serial_message_layout` | unit |
| FR10 | `lean_message_severity_indices`; `lean_trace_result_indices`; `lean_message_data_layout`; `inductive_constructors_and_views` | unit |
| FR11 | `review: lean_struct expands update_<field> to make_mut, take, f, set; no test calls one yet` | review |
| FR12 | `an_enumeration_s_instances_export_as_abi_gen_wrote_them`; `an_inductive_s_eliminators_apply_the_continuation_to_its_fields`; `overrides_and_parametric_types`; `a_via_value_uses_the_innermost_instance_in_scope`; `oracle lean-tests` | unit, integration |
| FR13 | `a_configuration_s_fields_give_its_encoders_and_decoder`; `a_lake_configuration_s_functions_and_their_declarations`; `an_exported_configuration_s_functions_carry_their_declarations`; `oracle lean-tests` | unit, integration |
| FR14 | `a_configuration_s_fields_give_its_encoders_and_decoder`; `oracle lean-tests` | unit, integration |
| FR15 | `object_views_of_one_ownership_agree`; `a_borrow_the_ir_does_not_have_is_refused`; `xtask abi-verify`; `xtask submit` | unit, integration |
| FR16 | `an_imports_ownership_is_the_irs`; `an_import_passes_what_its_annotations_say`; `xtask abi-verify` | unit, integration |

## Decision log

### DEC-1 — Pure-Rust proc-macro ABI layer replaces generated glue and `.txt` manifests

vjeux, Dec 16, 2026: "Yes make it a macro. Please do a deep dive and design it properly and staff it" → "Design A is fine" → "Okay, looks like making all this abi layer pure rust with macros is better. Can you design a proper plan and implement it". Maintaining ~350k lines of checked-in `abi-gen` outputs (`src/gen/exports.rs`, `src/gen/derived/`, `src/gen/constants.rs`, `ports/lean-types/src/gen/`) plus dozens of `.txt` manifests (`ports.txt`, `types-used.txt`, `with-used.txt`, `derived-left-out.txt`) caused 9-minute lander regeneration storms, cross-lane merge conflicts, and custom layout DSLs. Replacing the entire ABI layer with procedural macros on the Rust items themselves (`#[lean_export]` on a ported function, `#[lean_struct]`/`#[lean_enum]` on a Lean type, `#[derive(Lean…)]` and `#[derive(LakeConfig)]` for derived code), checked offline against Lean's IR by `cargo xtask abi-verify`, keeps 100% of the ABI layer in ordinary readable Rust, with no generator, generated file or port manifest left to drift from the code. Rejected: keeping the generator and committing its glue and manifests (the state this replaces); generating that glue at build time instead (approved Dec 10), which keeps the generator, its manifests and a regeneration on every build; and declarative layout tables (`lean_structure!`/`lean_inductive!`, Dec 11), which only a generator writes. Dec 16, 2026.

### DEC-2 — Generic typed handles over a sealed core

Handles are `lean_obj::Lean<K>` for a marker `K: Kind` (`kinds::<T>`, declared in the type's module), not one newtype per type: the cast from a borrowed field slot to `&T` is then implemented once, inside lean-obj, for types it defines (all `repr(transparent)` over `Obj`, behind the sealed `Value` trait), which keeps lean-types free of `unsafe`. Methods live in per-type traits (`<T>Api`), which `#[lean_struct]` and `#[lean_enum]` emit with the handle. 2026-12-08.
