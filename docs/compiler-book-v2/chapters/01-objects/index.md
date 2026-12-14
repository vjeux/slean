# Chapter 1 — Object representation and memory management

*Representation, reference counting and allocation*

## Memory layout of a two-element list

```lean
-- Lean source
def twoFrom (n : Nat) : List Nat := [n, n + 1]
```

`Nat` is Lean's type of natural numbers, `List Nat` is the type of lists of them, and `:=` introduces the definition's body. Called at run time with the argument `1`, `twoFrom` returns the list `[1, 2]`. This chapter follows that list into memory. Everything below describes a 64-bit build of Lean v4.36.0 on a little-endian machine, with the object layout that Lean's C header `lean.h` defines.

Before Lean emits C, it compiles `twoFrom` to a lower-level form, which stock Lean v4.36.0 prints with `set_option trace.Compiler.saveImpure true`:

```
-- Compiled IR (stock Lean v4.36.0, saveImpure)
def twoFrom n : tobj :=
  let _x.1 := 1;
  let _x.2 := Nat.add n _x.1;
  let _x.3 := ctor_0[List.nil];
  let _x.4 := ctor_1[List.cons] _x.2 _x.3;
  let _x.5 := ctor_1[List.cons] n _x.4;
  return _x.5
```

Each `ctor_1[List.cons]` line builds one list cell: constructor number 1 of `List`, which holds a head and a tail. The empty list, `ctor_0[List.nil]`, needs no memory at all, for a reason the next section gives. The function therefore makes two cells and returns one machine word holding the address of the first. That word is a *handle*: the list's contents live in the cells it points to. Byte by byte, the two cells look like this (`18` is hexadecimal for 24):

```
// Illustrative: the cells of twoFrom 1 (64-bit, little-endian, lean.h of Lean v4.36.0)
cell A (the returned word holds its address)
  +0   01 00 00 00  18 00  02  01      m_rc = 1, m_cs_sz = 24, m_other = 2, m_tag = 1 (cons)
  +8   0x0000000000000003              head: the number 1
  +16  address of cell B               tail
cell B
  +0   01 00 00 00  18 00  02  01      the same header
  +8   0x0000000000000005              head: the number 2
  +16  0x0000000000000001              tail: List.nil
```

The first word of each cell is a *header*, which tells the runtime what kind of object it is reading, and the two words after it are the cell's *fields*, the constructor's arguments. Two things need explaining: why the number 1 is stored as 3, and who is responsible for cell B.

## Tagged immediates

Every *object field* of a Lean object is one 64-bit word, and the runtime tells two kinds of such word apart by the lowest bit:

```c
// Lean 4 (stock): src/include/lean/lean.h
static inline LEAN_ALWAYS_INLINE uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
static inline lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }
static inline size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }
```

The runtime *aligns* every heap object to 8 bytes: it places the object at an address that is a multiple of 8, so an address always ends in a 0 bit. A word that ends in 1 is an *immediate*, also called a boxed scalar: a small value shifted left by one bit, with the low bit set.

`lean_box(1)` is `0x3` and `lean_box(2)` is `0x5`, the heads of the two cells. Constructors without fields are immediates too. `List.nil` is constructor number 0 of `List`, so the empty list is `lean_box(0)`, the word `0x1`, and building it allocates nothing.

Natural numbers up to 2⁶³ − 1 (the constant `LEAN_MAX_SMALL_NAT`) are immediates. A larger one is a heap object of kind `MPZ`, which holds a big natural number or integer. So `twoFrom` allocates exactly two cells for most arguments, but when `n` is 2⁶³ − 1, the sum `n + 1` does not fit in a word, and `Nat.add` allocates a third object for it.

Raw scalar fields, such as an unboxed `UInt8`, are not object fields. They are stored as plain bytes after the object fields and carry no tag bit.

## The object header

Every heap object starts with the same header:

```c
// Lean 4 (stock): src/include/lean/lean.h
typedef struct {
    int      m_rc;
    unsigned m_cs_sz:16;
    unsigned m_other:8;
    unsigned m_tag:8;
} lean_object;
```

The four fields occupy the header's eight bytes in this order:

| Bytes | Field | Contents |
|---|---|---|
| 0–3 | `m_rc` | the reference count, a signed 32-bit integer |
| 4–5 | `m_cs_sz` | for a small heap object, its requested size rounded up to a multiple of 8; for an object in a compacted region, its size (1 for arrays and strings); on other objects its value depends on how they were allocated |
| 6 | `m_other` | for a constructor, its number of object fields; for a scalar array, its element size (with the top bit masked off) |
| 7 | `m_tag` | for a constructor, its index; otherwise the kind of runtime object |

A constructor object stores its *object fields* right after the header, each one a word that holds either an address or an immediate, followed by any raw scalar fields, such as an unboxed `UInt64`. `lean_alloc_ctor(tag, num_objs, scalar_sz)` asks for `8 + 8·num_objs + scalar_sz` bytes, rounded up to a multiple of 8, and writes a header with the count 1, the tag and the number of object fields.

Because `m_other` is a single byte, one constructor object holds at most 255 object fields, and its scalar area is limited to 1,023 bytes.

Tags 0 through 243 (`LeanMaxCtorTag`) are constructor indices; the list cells above have tag 1. The remaining tags name the runtime's built-in kinds:

| Tag | Kind | Tag | Kind |
|---|---|---|---|
| 244 | `Promise` | 250 | `MPZ` (a big natural number or integer) |
| 245 | `Closure` | 251 | `Thunk` |
| 246 | `Array` | 252 | `Task` |
| 247 | `StructArray` | 253 | `Ref` (a mutable cell) |
| 248 | `ScalarArray` | 254 | `External` (a value managed by foreign code) |
| 249 | `String` | 255 | reserved |

A *closure* is a function value: the address of the function's code plus the arguments already supplied to it. A *thunk* is a computation that runs at most once, when its value is first needed. Arrays, strings and closures each have their own layout after the header; an array, for example, stores its size and its capacity, then its element words. A closure stores the code address, the number of arguments the code expects and the number already fixed, then those arguments:

```c
// Lean 4 (stock): src/include/lean/lean.h
typedef struct {
    lean_object   m_header;
    void *        m_fun;
    uint16_t      m_arity;     /* Number of arguments expected by m_fun. */
    uint16_t      m_num_fixed; /* Number of arguments that have been already fixed. */
    lean_object * m_objs[];
} lean_closure_object;
```

The same rules lay out the rest of this book's data. Lean's expressions are values of the inductive type `Expr`, and an application `f a`, "apply the function `f` to the argument `a`", is the constructor `Expr.app f a`. Its object has two object fields and one scalar field, a cached 64-bit summary of the expression that includes a hash, so it takes 8 + 16 + 8 = 32 bytes. slean's kernel stores expressions in a different, 24-byte form, which Chapter 6 describes.

> **Figure 1.1 — Word layout of a list value** *(interactive)*
>
> - **Concept:** a boxed value, the kind an object field holds or a `lean_object *` carries, is one word: either an immediate or the address of a header followed by fields. Unboxed scalars, such as a `UInt64` passed directly, are outside this picture.
> - **Initial state:** the result of a run-time call `twoFrom 1`, in the 64-bit layout above: the returned word, and two 24-byte cells drawn as rows of three words, with the header split into its four fields. The payload words read `0x3`, the address of cell B, `0x5` and `0x1`.
> - **Reader controls:** a selector switches between `twoFrom 1`, `[]` and `(3, "hi") : Nat × String` (a pair cell whose fields are the immediate `0x7` and the address of a string object). A number field sets the argument of `twoFrom`. Each word can be selected with the keyboard or the pointer to name the field it belongs to.
> - **Readouts:** each word in hexadecimal; the number of heap objects the value uses; the shallow size of each object, as `lean_object_byte_size` reports it, not counting what its fields point to.
> - **Caption:** `[]` uses no heap object. With the argument 2⁶³ − 2, both heads are immediates; with 2⁶³ − 1, the second head overflows the immediate range and a third object appears, an `MPZ` record whose digits live in a block of their own, and whose allocation is counted like the cells'.
> - **By hand:** `twoFrom 1` occupies 2 × 24 = 48 bytes of cells, and its heads are the words 2·1 + 1 = 3 and 2·2 + 1 = 5.

## Roots, heap edges and borrows

Cell A's tail field holds the address of cell B. That field *owns* cell B: it is responsible for releasing B eventually, when A itself goes away. A local variable can own an object too, and the word `twoFrom` returns is owned by whoever called it. Three kinds of reference meet in one picture:

```
// Illustrative
xs  (a root: the caller's local variable)
 │ owns
 ▼
cell A [ header | 0x3 | ● ]                        0x3, 0x5, 0x1: immediates, owned by nobody
                        │ owns (a heap edge)
                        ▼
                 cell B [ header | 0x5 | 0x1 ]

sum (xs : @& List Nat)  ┄┄ borrows ┄┄▶  cell A      reads it while it runs; no count change
```

The variable `xs` is a *root*: a reference held outside the heap. The tail field of A is a *heap edge*. The last line is a *borrow*, written `@&` in Lean: a function that only reads its argument and leaves the caller's ownership as it was.

An object can have several owners. Suppose the caller binds the result to `xs` and then writes:

```lean
-- Lean source
let ys := 0 :: xs
```

The new cell for `ys` stores the address of cell A in its tail field, so that field now owns A. If the program uses `xs` again later, the variable `xs` also still owns A, and A has two owners; if this line is the last use of `xs`, the compiler hands the variable's ownership to the new cell. Lean values never change once built, so sharing them is safe; the only question is when the last owner lets go.

## Memory reclamation: tracing, reference counting and regions

A runtime has to free each object after its last owner releases it. Three families of techniques do this.

*Tracing garbage collection* is the most common choice for functional languages; OCaml (on which Rocq is built) and GHC use generational tracing collectors. From time to time the collector finds everything reachable from the program's roots (registers, stacks and globals) and reclaims the rest, so copying or dropping a pointer costs little when it happens.

Finding the roots is hard when the compiler emits C, unless the collector scans conservatively. Tracing also cannot tell a running program whether a value has other references, so in-place updates of immutable values need another source of that fact, such as uniqueness types in Clean or Haskell's `ST` monad.

*Reference counting* is used by CPython, Swift, Koka and Lean. Each object counts its owners, and the release that brings the count to zero frees the object at once. The count also answers the question tracing cannot: a count of 1 means the holder is the only owner, so an update can write into the object, because nobody can observe the old version.

The costs are an update for every copy and drop of an owning pointer, atomic instructions for counts that several threads update, and cycles that counting alone never frees. Ordinary Lean values cannot form cycles, because each is built from parts that already exist; a cycle through a mutable cell such as an `IO.Ref`, or through an external object, is never reclaimed.

*Arenas*, also called regions, place a group of objects in one block of memory and release the block as a whole; MLKit infers regions automatically. Freeing costs nothing per object, but no object can be freed before its arena.

Lean uses this idea for imported modules (Chapter 8). The `.olean` file of a module is a *compacted region*, mapped in place at its preferred address when possible and otherwise loaded and relocated. Either way its objects carry the count 0, which marks them *persistent*: reference counting never frees them one by one, and they go away only with their whole region.

Lean combines the last two approaches. Imported libraries are persistent regions, and everything a running program builds is reference counted. The compiler inserts the increments and decrements itself, following *Counting Immutable Beans* (Ullrich and de Moura, 2019). *Hash-consing*, which makes equal terms share one object, is a representation choice rather than a way of reclaiming memory; Chapter 6 covers it.

## Reference-count states

The 32-bit `m_rc` field says how many owners an object has and whether more than one thread can see it:

| `m_rc` | State |
|---|---|
| greater than 0 | *single-threaded*: the number of owners, updated with plain loads and stores |
| 0 | *persistent*: never counted, never freed one by one (a region's objects go away only with the region) |
| from −1 down to just above `LEAN_RC_STICKY_DROP` | *multi-threaded*: −n means n owners, updated with atomic instructions |
| from `LEAN_RC_STICKY_DROP` down to `INT_MIN` | *sticky*: frozen, never freed |

Here is the increment:

```c
// Lean 4 (stock): src/include/lean/lean.h, abridged
static inline void lean_inc_ref_n(lean_object * o, size_t n) {
    …
    if (LEAN_LIKELY(lean_is_st(o))) {
        lean_internal_add_rc(o, n);
    } else if (lean_is_unstuck_mt(o)) {
        …
        atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, memory_order_relaxed);
        …
    }
}
```

An increment of a single-threaded count is a plain addition. A multi-threaded count grows more negative as owners are added, so its increment is an atomic subtraction. The omitted lines send very large increments to a separate function, and C++ builds use `std::atomic`.

The decrement mirrors it:

```c
// Lean 4 (stock): src/include/lean/lean.h, abridged
static inline LEAN_ALWAYS_INLINE void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_get_rc(o) != 0) {
        lean_dec_ref_cold(o);
    }
}
```

A decrement of a count above 1 is a plain subtraction, a decrement of a persistent object does nothing, and every other decrement goes to `lean_dec_ref_cold`.

That function frees a single-threaded object whose count is 1. For a multi-threaded object it returns at once if the count is sticky, and otherwise adds 1 atomically; if the value before the addition was −1, this was the last owner, and the object is freed.

Freeing is a loop, not a recursion. `lean_del_core` releases each field of the dead object, and a field whose count reaches zero joins a worklist that needs no memory of its own. A dead object's count is no longer needed, so the runtime stores the address of the next dead object in the low 48 bits of the header and keeps bytes 6 and 7 (`m_other` and `m_tag`), which say how that object's fields are laid out.

Releasing a list of a million cells therefore uses no extra stack. The one exception is an external object, whose finalizer is foreign code and may do anything.

A value that another thread will see must switch to atomic counting first. `lean_mark_mt` walks the value's graph and turns each single-threaded count `c` it reaches into `−c`; persistent and already multi-threaded objects are left as they are. A count that has overflowed, or one too large to negate into the multi-threaded range (1,610,612,736 or more), becomes sticky instead.

The runtime calls it on the closure that `Task.spawn` hands to a worker thread, on the value a worker produces when it finishes a task, and on the value a thunk computes. Not every task's value is marked: `Task.pure v` holds `v` as it is, and mapping a synchronous function over a task that has already finished runs the function on the calling thread. Once marked, an object stays multi-threaded, with a consequence that is easy to miss:

```c
// Lean 4 (stock): src/include/lean/lean.h
static inline bool lean_is_exclusive(lean_object * o) {
    if (LEAN_LIKELY(lean_is_st(o))) {
        return lean_internal_get_rc(o) == 1;
    } else {
        return false;
    }
}
```

An object is *exclusive* only if its count is single-threaded and equal to 1. A multi-threaded object is never exclusive, even with a single owner left, so it is never updated in place again. An update copies it, and the copy is a fresh single-threaded object that can be exclusive.

> **Core invariant:** an update may write into an object only while the object is exclusive, its count single-threaded and exactly 1. A shared object is always copied.

This rule governs the in-place updates of ordinary values. A mutable cell such as an `IO.Ref` is updated through its own synchronized operations instead. The third deep dive of this chapter shows a build system losing seconds to the rule.

The sticky band protects counts that would over- or underflow 32 bits. Lean v4.36 defines it with two thresholds:

```c
// Lean 4 (stock): src/include/lean/lean.h
#define LEAN_RC_STICKY      (INT_MIN + 0x10000000)
#define LEAN_RC_STICKY_DROP (INT_MIN + 0x20000000)
```

A decrement leaves any count at or below `LEAN_RC_STICKY_DROP` unchanged, so such an object is never freed. An increment stops changing a count at or below `LEAN_RC_STICKY`, but still subtracts from a count between the two thresholds.

The band is wide because updates can be in flight: a thread that read a count just before it entered the band still applies its update afterwards, and the band's width keeps such late updates inside it. Lean uses the band for overflows; slean also moves counts into it on purpose, as the second deep dive explains.

> **Figure 1.2 — Reference-count states and transitions** *(interactive)*
>
> - **Concept:** one 32-bit field records both the number of owners and how the object is shared, and each state reacts differently to the same operations.
> - **Initial state:** a preset selector with two starting points, drawn on a broken axis with zoomed segments around 1, around 0, around −1, and around the two sticky thresholds: *fresh*, a new constructor object with `m_rc = 1`; and *shared, release in flight*, a multi-threaded object with `m_rc = −3` and a release from another thread that has already read the count and passed its check. The states are labeled single-threaded, persistent, multi-threaded, sticky (increments still apply), sticky (no updates) and freed.
> - **Reader controls:** `retain`, `release`, `mark_mt` (stock Lean), `mark_persistent` (used at initialization), `freeze` (slean only, described in the second deep dive) and, in the second preset, `apply the release in flight`. Each is enabled only in the states where it is a legal operation, and `freeze` on a single-threaded object does nothing. `Reset` restores the selected preset.
> - **Readouts:** `m_rc` in decimal and hexadecimal; the state's name; whether `lean_is_exclusive` holds; the number of owners the model tracks.
> - **Caption:** After `mark_mt`, the count 1 becomes −1, and the object is no longer exclusive although it still has one owner. Releasing the last owner of a single-threaded or multi-threaded object frees it, and a freed object accepts no further operations. A persistent or frozen object is never freed.
> - **By hand:** from the fresh object, `retain` then `mark_mt` gives −2; the first `release` gives −1, and the second finds −1 and frees the object. From the second preset, `freeze` gives `0x90000000`, applying the release in flight gives `0x90000001`, sticky with increments still applying, and one `retain` brings it back to `0x90000000`.

## Owned and borrowed parameters, and reset and reuse

The compiler decides, for each parameter of each function, whether the function takes ownership of it. `lean.h` names the two conventions:

```c
// Lean 4 (stock): src/include/lean/lean.h
typedef lean_object * lean_obj_arg;   /* Standard object argument. */
typedef lean_object * b_lean_obj_arg; /* Borrowed object argument. */
```

A function that takes a *standard* (owned) argument receives one reference and must eventually release it, store it or pass it on. A function that takes a *borrowed* argument only looks at it while it runs, and the caller keeps its reference. Lean's compiler inserts the count updates these conventions require (Chapter 7) and infers which parameters can be borrowed.

Code stored in a closure always takes owned arguments, because whoever applies a closure cannot know what its code borrows. For a function that borrows a parameter, the compiler therefore also emits a `_boxed` variant that takes every argument owned, calls the original and then releases the borrowed ones, and closures point at that variant.

Ownership is what makes in-place updates possible. Here is the runtime's `Array.push`:

```cpp
// Lean 4 (stock): src/runtime/object.cpp, abridged
extern "C" LEAN_EXPORT object * lean_array_push(obj_arg a, obj_arg v) {
    object * r;
    if (lean_is_exclusive(a)) {
        if (lean_array_capacity(a) > lean_array_size(a))
            r = a;
        else
            r = lean_copy_expand_array(a, true);
    } else {
        r = lean_copy_expand_array_nonlinear(a, lean_array_capacity(a) < 2*lean_array_size(a) + 1);
    }
    …
}
```

There are three cases. If the caller is the only owner and the array has room, the new element goes into the next slot of the same array, which the omitted lines write. If the array is exclusive but full, its words move into a new array with capacity 2·(capacity + 1), without touching any element's count, and the old block is freed.

If the array is shared, the push copies the current elements into a new array, retaining each element that is an object (immediates have no count), and releases the caller's reference to the original. The copy's capacity becomes 2·(capacity + 1) whenever the old capacity is less than 2·size + 1, even if there was room: a shared array of size 2 and capacity 4 is copied into an array of capacity 10.

The same line, `a.push v`, therefore costs constant amortized time on an exclusive array and time proportional to the array's size on a shared one.

The compiler applies the same idea to constructors. Consider:

```lean
-- Lean source
def bump : List Nat → List Nat
  | []      => []
  | x :: xs => (x + 1) :: bump xs
```

Each input cell is no longer needed once `bump` has read its head and tail, and the function then builds an output cell of exactly the same shape. Lean's `ResetReuse` and `ExpandResetReuse` passes pair the two. Here is the `cons` case, in two parts. The function first decides who owns the input cell `x.1`:

```
-- Compiled IR (stock Lean v4.36.0, saveImpure), the end of the cons case
let isSharedCheck.13 := isShared x.1;
cases isSharedCheck.13 : tobj
| Bool.false =>
  goto resetjp.4 x.1 isSharedCheck.13
| Bool.true =>
  inc tail.3;
  inc head.2;
  dec x.1;
  goto resetjp.4 ◾ isSharedCheck.13
```

Both branches jump to a *join point* (`jp`), a block of code that the function jumps to with `goto`. The join point computes the result and either writes it into the old cell or allocates a new one (`_x.7` is the literal 1):

```
-- Compiled IR (stock Lean v4.36.0, saveImpure), the join point, abridged
jp resetjp.4 _x.5 isShared.6 : tobj :=
  let _x.8 := Nat.add head.2 _x.7;
  dec head.2;
  let _x.9 := bump tail.3;
  …
  cases isShared.6 : tobj
  | Bool.false =>
    oset _x.5 [1] := _x.9;
    oset _x.5 [0] := _x.8;
    goto reusejp.10 _x.5
  | Bool.true =>
    let reuseFailAlloc.12 := ctor_1[List.cons] _x.8 _x.9;
    goto reusejp.10 reuseFailAlloc.12;
```

The function first checks whether the input cell `x.1` is shared. If it is not (`Bool.false`), the cell itself becomes the token `_x.5`, and its head and tail need no increments, because the old cell still holds them. The code computes the new head, releases the old one, recurses on the tail, and on return writes both results into the old cell with `oset`. No cell is allocated, and as long as each `x + 1` stays an immediate, nothing is.

If the cell is shared (`Bool.true`), the code retains the head and the tail, releases its own reference to the cell, which another owner keeps alive, and on return allocates a fresh cell. On a list whose cells each have a single owner, `bump` therefore rewrites the list in place. A head of 2⁶³ − 1 is the exception: `Nat.add` then allocates a counted `MPZ` object even on the in-place branch.

One extra owner changes the picture, and in `bump` it spreads down the list:

1. Something else holds the first cell, so that cell takes the shared branch, which retains the tail before recursing.
2. The second cell now has two owners, the first cell and the recursive call, so it takes the shared branch too, and retains its own tail.
3. The same holds for every later cell, so every cell is copied.

This cascade comes from `bump`'s own code, which retains the tail before it recurses; sharing a root does not in general share everything below it.

Whether code like this runs in place depends on one dynamic fact, the count of one object at one moment, and nothing in the source shows it. For arrays, strings and scalar arrays, Lean offers a diagnostic: `Array.markLinear` marks the array (the top bit of `m_other`), and with `LEAN_ABORT_ON_NONLINEAR` set, a later copy of a marked array because it was shared is reported and ends the process.

> **Figure 1.3 — Reset and reuse in `bump` on exclusive and shared input** *(interactive)*
>
> - **Concept:** reset and reuse rewrite a list in place when its cells have one owner each, and copy it when they do not.
> - **Initial state:** the list `[1, 2, 3]` built at run time as three fresh 24-byte cells, each with `m_rc = 1` and no other owner, and a call of `bump` on it ready to run.
> - **Reader controls:** `Step` advances one event: checking a cell, descending into its tail, and, on the way back, writing into the old cell or allocating a new one. One toggle keeps a second owner of the first cell until the call returns; another keeps one of the middle cell instead. `Reset` rebuilds the fresh input.
> - **Readouts:** each cell's count and the branch it takes; new `cons` cells allocated by the call, not counting the input's; heartbeats charged by those allocations.
> - **Caption:** With no extra owner, the call allocates no new cells. With an extra owner of the first cell, all three cells are copied: three new cells, three heartbeats. With an extra owner of the middle cell, the first cell is reused and the last two are copied.
> - **By hand:** with an extra owner of the first cell, the call allocates 3 × 24 = 72 bytes of new cells.

## Heartbeat accounting

Every small allocation in Lean adds one to a counter that belongs to the allocating thread. The counter lives in *thread-local storage* (TLS), memory of which each thread has its own copy, and in stock Lean the increment sits inside the allocation entry point:

```cpp
// Lean 4 (stock): src/runtime/mimalloc.cpp, abridged
extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    …
    void * mem = mi_theap_malloc_small(tls->mi_theap_default, sz);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object *)mem;
    …
    o->m_cs_sz = sz;
    return o;
}
```

That counter is the *heartbeat* count. A call to `twoFrom` charges two heartbeats, one per cell, for most arguments, and three for 2⁶³ − 1, whose successor is a counted `MPZ` object.

Small objects are those allocated through `lean_alloc_small_object`, which include every constructor. Arrays, strings and closures go through `lean_alloc_object`, which counts nothing, so an `Array.push` that grows its array charges no heartbeat for the new buffer.

A few operations add heartbeats without allocating. Comparing two expressions adds one for each pair of compound nodes it descends into; identical pointers, mismatched hashes, leaves and cache hits add nothing. Lean code can also adjust the counter with `IO.addHeartbeats`.

The option `maxHeartbeats` limits how much work one command may do. Its default, 200,000, counts in thousands, so the budget is 200 million heartbeats. At each check point (`checkSystem`), Lean compares the heartbeats charged since the command began with the limit, and raises an error if the difference is strictly greater; a limit of 0 means no limit.

The count is therefore observable: a proof near the limit succeeds or fails depending on what it allocated, so an implementation that wants Lean's results on such proofs must charge the same counts at the same check points.

slean's compatibility specification defers that parity. It requires that allocations through Lean's allocator charge as they do in Lean, and that Rust code looping without allocating Lean objects charge per step, so that a runaway computation still reaches its limit. Chapter 5 returns to the question.

## mimalloc and slean's allocator

Stock Lean v4.36.0 allocates with mimalloc, version 3.4.5 in its bundled `mimalloc.h`, compiled into the same translation unit as the allocation entry point. mimalloc's fast path for blocks up to `MI_SMALL_SIZE_MAX`, 1,024 bytes on these builds, is therefore inlined there, and it finds the heartbeat counter and mimalloc's heap pointer, which share one block of thread-local storage, with one address computation. A larger small object charges a heartbeat and calls mimalloc's general entry point.

mimalloc's central idea is *free-list sharding* (Leijen, Zorn and de Moura, 2019). Each page of memory holds blocks of a single size and keeps several short free lists: one serves allocations, one collects the owner thread's frees, and one collects frees from other threads, so a free from another thread never contends with the owner's allocations.

For a process that runs for days, allocators differ most in fragmentation and in how readily they return memory to the operating system.

slean keeps `lean.h`'s object layouts exactly, so the C code that Lean's compiler generates links against slean's runtime unchanged, and C and Rust code share one heap. Its allocator, in `crates/slean-rt-core/src/alloc.rs`, belongs to the same family as mimalloc:

```rust
// slean (Rust): crates/slean-rt-core/src/alloc.rs
const SEG_SHIFT: usize = 22;
const SEG_SIZE: usize = 1 << SEG_SHIFT;
const PAGE_SHIFT: usize = 16;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;
const PAGES_PER_SEG: usize = SEG_SIZE / PAGE_SIZE;
/// Largest size served from pages; larger allocations use the system allocator.
pub const MEDIUM_MAX: usize = 32 * 1024;
/// Size classes: multiples of 8 up to 1024, then 8 classes per power of two up to `MEDIUM_MAX`.
const NBINS: usize = 128 + 8 * 5;
```

Each thread owns a *heap* of 4 MiB *segments*, each segment is divided into 64 KiB *pages*, and each page serves one of 168 *size classes* up to 32 KiB. The heartbeat counter sits next to the heap pointer in one thread-local block, as in stock Lean.

In binaries built with slean's runtime, the same allocator is also Rust's global allocator for allocations of at most 32 KiB with an alignment of at most 8 bytes, which it serves without counting heartbeats; the rest go to the C library. The first deep dive shows why that split matters to a process that runs for days.

## Rust ownership types for Lean objects

Much of slean is Rust code that works on Lean objects directly, and it expresses the ownership rules above in Rust's types. An `Obj` (in `crates/lean-obj/src/obj.rs`) is one owned reference: cloning it calls `lean_inc`, dropping it calls `lean_dec`, and it cannot be sent to another thread.

`Obj::make_mut` returns `None` for an object that is not a constructor, and otherwise an exclusive view, after a shallow copy that retains the fields if the object is shared. A `Shared<T>` marks its value's graph multi-threaded when created, which makes it safe to send, and a `Persistent<T>` holds only an immediate or a count-0 object. A field read checks the object's shape first, so a live object of the wrong type reads as wrong data or panics, never out of bounds.

`unsafe` code is allowed only in a small core: the object API, the allocator and object layouts, closure application, tasks, region mapping and JIT execution. Every other crate is compiled with `#![forbid(unsafe_code)]`, which the compiler checks, so the common ownership mistakes outside the core become compile errors or checked panics, and the code that can break memory safety directly is the core's.

For those bugs, slean can be built in a debug mode (`cargo xtask slean --memcheck`) that lives in the allocator. A freed block is filled with `0xDB`, given the count `0x0DB0DEAD` and the tag 255, which no live object has, and held in a quarantine, 256 MiB by default, before reuse.

A count operation on a poisoned object aborts with a report, and a write to a quarantined block is reported when the block leaves the quarantine. Code emitted by the JIT and ahead-of-time compilers counts inline and is not covered.

## Deep dives

1. **[The allocator: segments, thread-local heaps, and page reclamation](01-rustalloc.md)** follows one 24-byte block to its segment, and memory back to the system.
2. **[Freezing shared declarations](02-freeze-shared.md)** stops the count writes of threads that only read shared terms.
3. **[Reference-count bugs: quadratic copying and leaked references](03-rc-exclusivity-bugs.md)** shows one unintended owner making updates copy or keeping memory alive.
4. **[Address-keyed caches and ABA reuse](04-aba-ptrmap.md)** explains why a table keyed by addresses must own its keys.

## Sources

- Lean 4 v4.36.0:
  - [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h): layouts, tags, counting, the sticky band.
  - [src/runtime/object.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp): freeing, `lean_mark_mt`, `lean_task_pure`, `lean_task_map_core`, `lean_array_push`, `lean_alloc_object`, `alloc_mpz`.
  - [src/runtime/mimalloc.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/mimalloc.cpp): the allocation entry point.
  - [src/kernel/expr_eq_fn.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr_eq_fn.cpp): heartbeats while comparing.
  - [src/Lean/CoreM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/CoreM.lean): `maxHeartbeats`, `checkMaxHeartbeatsCore`.
  - [src/Init/System/IO.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/System/IO.lean): `addHeartbeats`.
  - [src/Lean/Compiler/LCNF/ResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ResetReuse.lean), [src/Lean/Compiler/LCNF/ExpandResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExpandResetReuse.lean) and [src/Lean/Compiler/LCNF/ExplicitBoxing.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ExplicitBoxing.lean).
  - [src/Lean/Compiler/LCNF/Passes.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/Passes.lean): the `saveImpure` pass and its trace class; the compiler output for `twoFrom` and `bump` is stock Lean v4.36.0's, printed with `set_option trace.Compiler.saveImpure true`.
- slean:
  - [crates/slean-rt-core/src/alloc.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/alloc.rs), [crates/slean-rt-core/src/object.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/object.rs) and [crates/slean-rt-core/src/memcheck.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/memcheck.rs).
  - [crates/slean-rt/include/lean/lean.h](https://github.com/vjeux/slean/blob/main/crates/slean-rt/include/lean/lean.h).
  - [crates/lean-obj/src/obj.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/obj.rs) and [crates/lean-obj/src/threads.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/threads.rs).
  - [crates/slean-cli/src/main.rs](https://github.com/vjeux/slean/blob/main/crates/slean-cli/src/main.rs): the global allocator.
  - Specifications: [specs/001-compatibility/spec.md](https://github.com/vjeux/slean/blob/main/specs/001-compatibility/spec.md) (heartbeats), [specs/003-memory-safety/spec.md](https://github.com/vjeux/slean/blob/main/specs/003-memory-safety/spec.md) and [specs/010-runtime/spec.md](https://github.com/vjeux/slean/blob/main/specs/010-runtime/spec.md).
- Papers:
  - Sebastian Ullrich and Leonardo de Moura, [*Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming*](https://arxiv.org/abs/1908.05647), IFL 2019.
  - Daan Leijen, Benjamin Zorn and Leonardo de Moura, [*Mimalloc: Free List Sharding in Action*](https://www.microsoft.com/en-us/research/publication/mimalloc-free-list-sharding-in-action/), APLAS 2019.
