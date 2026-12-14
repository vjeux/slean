# Chapter 1 — Objects in memory

*Representation, reference counting and allocation*

## A list in memory

```lean
def twoFrom (n : Nat) : List Nat := [n, n + 1]
```

`Nat` is Lean's type of natural numbers, `List Nat` is the type of lists of them, and `:=` introduces the definition's body. Called at run time with the argument `1`, `twoFrom` returns the list `[1, 2]`. This chapter follows that list into memory. Everything below describes a 64-bit build of Lean v4.36.0 on a little-endian machine, with the object layout that Lean's C header `lean.h` defines.

Before Lean emits C, it compiles `twoFrom` to a lower-level form, which stock Lean v4.36.0 prints with `set_option trace.Compiler.saveImpure true`:

```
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

## Words that are not addresses

Every *object field* of a Lean object is one 64-bit word, and the runtime tells two kinds of such word apart by the lowest bit. (Raw scalar fields, such as an unboxed `UInt8`, are stored as plain bytes after the object fields and carry no tag bit.)

```c
// src/include/lean/lean.h
static inline uint8_t lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1) == 1; }
static inline lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }
static inline size_t lean_unbox(lean_object * o) { return (size_t)(o) >> 1; }
```

The runtime places every heap object at an address that is a multiple of 8 (the object is *aligned* to 8 bytes), so an address always ends in a 0 bit. A word that ends in 1 is an *immediate*, also called a boxed scalar: a small value shifted left by one bit, with the low bit set. `lean_box(1)` is `0x3` and `lean_box(2)` is `0x5`, the heads of the two cells. Constructors without fields are immediates too. `List.nil` is constructor number 0 of `List`, so the empty list is `lean_box(0)`, the word `0x1`, and building it allocates nothing.

Natural numbers up to 2⁶³ − 1 (the constant `LEAN_MAX_SMALL_NAT`) are immediates. A larger one is a heap object of kind `MPZ`, which holds a big natural number or integer. So `twoFrom` allocates exactly two cells for most arguments, but when `n` is 2⁶³ − 1, the sum `n + 1` does not fit in a word, and `Nat.add` allocates a third object for it.

## The header

Every heap object starts with the same header:

```c
// src/include/lean/lean.h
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

A constructor object stores its *object fields* right after the header, each one a word that holds either an address or an immediate, followed by any raw scalar fields, such as an unboxed `UInt64`. `lean_alloc_ctor(tag, num_objs, scalar_sz)` asks for `8 + 8·num_objs + scalar_sz` bytes, rounded up to a multiple of 8, and writes a header with the count 1, the tag and the number of object fields. Because `m_other` is a single byte, one constructor object holds at most 255 object fields, and its scalar area is limited to 1,023 bytes.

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
// src/include/lean/lean.h
typedef struct {
    lean_object   m_header;
    void *        m_fun;
    uint16_t      m_arity;     /* Number of arguments expected by m_fun. */
    uint16_t      m_num_fixed; /* Number of arguments that have been already fixed. */
    lean_object * m_objs[];
} lean_closure_object;
```

The same rules lay out the rest of this book's data. Lean's expressions are values of the inductive type `Expr`, and an application `f a`, "apply the function `f` to the argument `a`", is the constructor `Expr.app f a`. Its object has two object fields and one scalar field, a cached 64-bit summary of the expression that includes a hash, so it takes 8 + 16 + 8 = 32 bytes. (slean's kernel stores expressions in a different, 24-byte form, which Chapter 6 describes.)

> **Figure 1.1 — A value, word by word** *(interactive)*
>
> - **Concept:** a boxed value, the kind an object field holds or a `lean_object *` carries, is one word: either an immediate or the address of a header followed by fields. Unboxed scalars, such as a `UInt64` passed directly, are outside this picture.
> - **Initial state:** the result of a run-time call `twoFrom 1`, in the 64-bit layout above: the returned word, and two 24-byte cells drawn as rows of three words, with the header split into its four fields. The payload words read `0x3`, the address of cell B, `0x5` and `0x1`.
> - **Reader controls:** a selector switches between `twoFrom 1`, `[]` and `(3, "hi") : Nat × String` (a pair cell whose fields are the immediate `0x7` and the address of a string object). A number field sets the argument of `twoFrom`. Each word can be selected with the keyboard or the pointer to name the field it belongs to.
> - **Readouts:** each word in hexadecimal; the number of heap objects the value uses; the shallow size of each object, as `lean_object_byte_size` reports it, not counting what its fields point to.
> - **Caption:** `[]` uses no heap object. With the argument 2⁶³ − 2, both heads are immediates; with 2⁶³ − 1, the second head overflows the immediate range and a third object appears, an `MPZ` record whose digits live in a block of their own, and whose allocation is counted like the cells'.
> - **By hand:** `twoFrom 1` occupies 2 × 24 = 48 bytes of cells, and its heads are the words 2·1 + 1 = 3 and 2·2 + 1 = 5.

## Owners

Cell A's tail field holds the address of cell B. That field *owns* cell B: it is responsible for releasing B eventually, when A itself goes away. A local variable can own an object too, and the word `twoFrom` returns is owned by whoever called it. Three kinds of reference meet in one picture (illustrative):

```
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
let ys := 0 :: xs
```

The new cell for `ys` stores the address of cell A in its tail field, so that field now owns A. If the program uses `xs` again later, the variable `xs` also still owns A, and A has two owners; if this line is the last use of `xs`, the compiler hands the variable's ownership to the new cell. Lean values never change once built, so sharing them is safe; the only question is when the last owner lets go.

## Strategies for reclaiming memory

A runtime has to free each object after its last owner releases it. Three families of techniques do this.

*Tracing garbage collection* is the most common choice for functional languages; OCaml (on which Rocq is built) and GHC use generational tracing collectors. From time to time the collector finds everything reachable from the program's roots (registers, stacks and globals) and reclaims the rest, so copying or dropping a pointer costs little when it happens. Finding the roots is hard when the compiler emits C, unless the collector scans conservatively. And tracing does not tell a running program whether a value has other references, so in-place updates of immutable values need another source of that fact, such as uniqueness types in Clean or the `ST` monad in Haskell.

*Reference counting* is used by CPython, Swift, Koka and Lean. Each object counts its owners, and the release that brings the count to zero frees the object at once. The count also answers the question tracing cannot: a count of 1 means the holder is the only owner, so an update can write into the object, because nobody can observe the old version. The costs are an update for every copy and drop of an owning pointer, atomic instructions for counts that several threads update, and cycles that counting alone never frees (CPython adds a cycle collector). Ordinary Lean values cannot form cycles, because each is built from parts that already exist. A cycle needs a mutable cell such as an `IO.Ref`, or an external object, and Lean does not reclaim it.

*Arenas*, also called regions, place a group of objects in one block of memory and release the block as a whole; MLKit infers regions automatically. Freeing costs nothing per object, but no object can be freed before its arena. Lean uses this idea for imported modules (Chapter 8). The `.olean` file of a module is a *compacted region*. When it can be mapped at its preferred address it is used in place; otherwise the reader loads and relocates it. Either way its objects carry the count 0, which marks them *persistent*: reference counting never frees them one by one, and they go away only with their whole region. (*Hash-consing*, which makes equal terms share one object, is a representation choice rather than a way of reclaiming memory; Chapter 6 covers it.)

Lean combines the last two approaches. Imported libraries are persistent regions, and everything a running program builds is reference counted. The compiler inserts the increments and decrements itself, following *Counting Immutable Beans* (Ullrich and de Moura, 2019).

## Counting references

The 32-bit `m_rc` field says how many owners an object has and whether more than one thread can see it:

| `m_rc` | State |
|---|---|
| greater than 0 | *single-threaded*: the number of owners, updated with plain loads and stores |
| 0 | *persistent*: never counted, never freed one by one (a region's objects go away only with the region) |
| from −1 down to just above `LEAN_RC_STICKY_DROP` | *multi-threaded*: −n means n owners, updated with atomic instructions |
| from `LEAN_RC_STICKY_DROP` down to `INT_MIN` | *sticky*: frozen, never freed |

Here are the increment and decrement. The listing is abridged: the full increment also sends very large increments to a separate function, and C++ builds use `std::atomic`.

```c
// src/include/lean/lean.h, abridged
static inline void lean_inc_ref_n(lean_object * o, size_t n) {
    if (LEAN_LIKELY(lean_is_st(o))) {
        lean_internal_add_rc(o, n);
    } else if (lean_is_unstuck_mt(o)) {
        atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, memory_order_relaxed);
    }
}

static inline void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
        lean_internal_sub_rc(o, 1);
    } else if (lean_internal_get_rc(o) != 0) {
        lean_dec_ref_cold(o);
    }
}
```

An increment of a single-threaded count is a plain addition. A multi-threaded count grows more negative as owners are added, so its increment is an atomic subtraction. A decrement of a count above 1 is a plain subtraction, a decrement of a persistent object does nothing, and every other decrement goes to `lean_dec_ref_cold`. That function frees a single-threaded object whose count is 1. For a multi-threaded object it returns at once if the count is sticky, and otherwise adds 1 atomically; if the value before the addition was −1, this was the last owner, and the object is freed.

Freeing is a loop, not a recursion. `lean_del_core` releases each field of the dead object, and a field whose count reaches zero joins a worklist. The worklist needs no memory of its own. A dead object's count is no longer needed, so the runtime stores the address of the next dead object in the low 48 bits of the header and keeps bytes 6 and 7 (`m_other` and `m_tag`), which say how that object's fields are laid out. Releasing a list of a million cells uses no extra stack. (An external object's finalizer is foreign code, and it may do anything.)

A value that another thread will see must switch to atomic counting first. `lean_mark_mt` walks the value's graph and turns each single-threaded count `c` it reaches into `−c`; persistent and already multi-threaded objects are left as they are. A count that has overflowed, or one too large to negate into the multi-threaded range (1,610,612,736 or more), becomes sticky instead. The runtime calls it on the closure that `Task.spawn` hands to a worker thread, on the value a worker produces when it finishes a task, and on the value a thunk computes. Not every task's value is marked: `Task.pure v` holds `v` as it is, and mapping a synchronous function over a task that has already finished runs the function on the calling thread. Once marked, an object stays multi-threaded, with a consequence that is easy to miss:

```c
// src/include/lean/lean.h
static inline bool lean_is_exclusive(lean_object * o) {
    if (LEAN_LIKELY(lean_is_st(o))) {
        return lean_internal_get_rc(o) == 1;
    } else {
        return false;
    }
}
```

An object is *exclusive* only if its count is single-threaded and equal to 1. A multi-threaded object is never exclusive, even with a single owner left, so it is never updated in place again. An update copies it, and the copy is a fresh single-threaded object that can be exclusive. (This concerns the in-place updates of ordinary values. A mutable cell such as an `IO.Ref` is updated through its own synchronized operations.) The third deep dive of this chapter shows a build system losing seconds to this rule.

The sticky band protects counts that would over- or underflow 32 bits. Lean v4.36 defines it with two thresholds:

```c
// src/include/lean/lean.h
#define LEAN_RC_STICKY      (INT_MIN + 0x10000000)
#define LEAN_RC_STICKY_DROP (INT_MIN + 0x20000000)
```

A decrement leaves any count at or below `LEAN_RC_STICKY_DROP` unchanged, so such an object is never freed. An increment stops changing a count at or below `LEAN_RC_STICKY`, but still subtracts from a count between the two thresholds. The band is wide because updates can be in flight: a thread that read a count just before it entered the band still applies its update afterwards, and the band's width keeps such late updates inside it. Lean uses the band for overflows; slean also moves counts into it on purpose, as the second deep dive explains.

> **Figure 1.2 — One count, six states** *(interactive)*
>
> - **Concept:** one 32-bit field records both the number of owners and how the object is shared, and each state reacts differently to the same operations.
> - **Initial state:** a preset selector with two starting points, drawn on a broken axis with zoomed segments around 1, around 0, around −1, and around the two sticky thresholds: *fresh*, a new constructor object with `m_rc = 1`; and *shared, release in flight*, a multi-threaded object with `m_rc = −3` and a release from another thread that has already read the count and passed its check. The states are labeled single-threaded, persistent, multi-threaded, sticky (increments still apply), sticky (no updates) and freed.
> - **Reader controls:** `retain`, `release`, `mark_mt` (stock Lean), `mark_persistent` (used at initialization), `freeze` (slean only, described in the second deep dive) and, in the second preset, `apply the release in flight`. Each is enabled only in the states where it is a legal operation, and `freeze` on a single-threaded object does nothing. `Reset` restores the selected preset.
> - **Readouts:** `m_rc` in decimal and hexadecimal; the state's name; whether `lean_is_exclusive` holds; the number of owners the model tracks.
> - **Caption:** After `mark_mt`, the count 1 becomes −1, and the object is no longer exclusive although it still has one owner. Releasing the last owner of a single-threaded or multi-threaded object frees it, and a freed object accepts no further operations. A persistent or frozen object is never freed.
> - **By hand:** from the fresh object, `retain` then `mark_mt` gives −2; the first `release` gives −1, and the second finds −1 and frees the object. From the second preset, `freeze` gives `0x90000000`, applying the release in flight gives `0x90000001`, sticky with increments still applying, and one `retain` brings it back to `0x90000000`.

## Owning, borrowing and reusing

The compiler decides, for each parameter of each function, whether the function takes ownership of it. `lean.h` names the two conventions:

```c
// src/include/lean/lean.h
typedef lean_object * lean_obj_arg;   /* Standard object argument. */
typedef lean_object * b_lean_obj_arg; /* Borrowed object argument. */
```

A function that takes a *standard* (owned) argument receives one reference and must eventually release it, store it or pass it on. A function that takes a *borrowed* argument only looks at it while it runs, and the caller keeps its reference. Lean's compiler inserts the count updates these conventions require (Chapter 7) and infers which parameters can be borrowed. Code stored in a closure always takes owned arguments, because whoever applies a closure cannot know what its code borrows. For a function that borrows a parameter, the compiler therefore also emits a `_boxed` variant that takes every argument owned, calls the original and then releases the borrowed ones, and closures point at that variant.

Ownership is what makes in-place updates possible. Here is the runtime's `Array.push`:

```cpp
// src/runtime/object.cpp, abridged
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
    *it = v;
    sz++;
    return r;
}
```

There are three cases. If the caller is the only owner and the array has room, the new element goes into the next slot of the same array. If the array is exclusive but full, its words move into a new array with capacity 2·(capacity + 1), without touching any element's count, and the old block is freed. If the array is shared, the push copies the current elements into a new array, retaining each element that is an object (immediates have no count), and releases the caller's reference to the original. The copy's capacity becomes 2·(capacity + 1) whenever the old capacity is less than 2·size + 1, even if there was room: a shared array of size 2 and capacity 4 is copied into an array of capacity 10. The same line, `a.push v`, therefore costs constant amortized time on an exclusive array and time proportional to the array's size on a shared one.

The compiler applies the same idea to constructors. Consider:

```lean
def bump : List Nat → List Nat
  | []      => []
  | x :: xs => (x + 1) :: bump xs
```

Each input cell is no longer needed once `bump` has read its head and tail, and the function then builds an output cell of exactly the same shape. Lean's `ResetReuse` and `ExpandResetReuse` passes pair the two. This is the `cons` case as stock Lean v4.36.0 prints it, abridged; a *join point* (`jp`) is a block of code that the function jumps to with `goto`:

```
let head.2 := oproj[0] x.1;
let tail.3 := oproj[1] x.1;
jp resetjp.4 _x.5 isShared.6 : tobj :=
  let _x.8 := Nat.add head.2 _x.7;        -- _x.7 is 1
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

The function first checks whether the input cell `x.1` is shared. If it is not (`Bool.false`), the cell itself becomes the token `_x.5`, and its head and tail need no increments, because the old cell still holds them. The code computes the new head, releases the old one, recurses on the tail, and on return writes both results into the old cell with `oset`. No cell is allocated, and nothing at all as long as each `x + 1` stays an immediate; a head of 2⁶³ − 1 makes `Nat.add` allocate a counted `MPZ` object even on this branch. If the cell is shared (`Bool.true`), the code retains the head and the tail, releases its own reference to the cell, which another owner keeps alive, and on return allocates a fresh cell. On a list whose cells each have a single owner, `bump` therefore rewrites the list in place.

One extra owner changes that. If something else holds the first cell, that cell takes the shared branch, which retains the tail before recursing. The second cell now has two owners, the first cell and the recursive call, so it takes the shared branch too, and so on down the list: every cell is copied. This cascade is a property of `bump`'s code, not a general rule that sharing a root shares everything below it.

Whether code like this runs in place depends on one dynamic fact, the count of one object at one moment, and nothing in the source shows it. For arrays, strings and scalar arrays Lean offers a diagnostic. `Array.markLinear` sets a mark in the array's header (the top bit of `m_other`), and when the environment variable `LEAN_ABORT_ON_NONLINEAR` is set, a later copy of a marked array because it was shared reports the copy and ends the process.

> **Figure 1.3 — The same function, unique and shared** *(interactive)*
>
> - **Concept:** reset and reuse rewrite a list in place when its cells have one owner each, and copy it when they do not.
> - **Initial state:** the list `[1, 2, 3]` built at run time as three fresh 24-byte cells, each with `m_rc = 1` and no other owner, and a call of `bump` on it ready to run.
> - **Reader controls:** `Step` advances one event: checking a cell, descending into its tail, and, on the way back, writing into the old cell or allocating a new one. One toggle keeps a second owner of the first cell until the call returns; another keeps one of the middle cell instead. `Reset` rebuilds the fresh input.
> - **Readouts:** each cell's count and the branch it takes; new `cons` cells allocated by the call, not counting the input's; heartbeats charged by those allocations.
> - **Caption:** With no extra owner, the call allocates no new cells. With an extra owner of the first cell, all three cells are copied: three new cells, three heartbeats. With an extra owner of the middle cell, the first cell is reused and the last two are copied.
> - **By hand:** with an extra owner of the first cell, the call allocates 3 × 24 = 72 bytes of new cells.

## Heartbeats

Every small allocation in Lean adds one to a counter that belongs to the allocating thread. The counter lives in *thread-local storage* (TLS), memory of which each thread has its own copy, and in stock Lean the increment sits inside the allocation entry point:

```cpp
// src/runtime/mimalloc.cpp, abridged
extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    void * mem = mi_theap_malloc_small(tls->mi_theap_default, sz);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object *)mem;
    o->m_cs_sz = sz;
    return o;
}
```

That counter is the *heartbeat* count. A call to `twoFrom` charges two heartbeats, one per cell, for most arguments, and three for 2⁶³ − 1, whose successor is a counted `MPZ` object. Small objects are those allocated through `lean_alloc_small_object`, which include every constructor. Arrays, strings and closures go through `lean_alloc_object`, which counts nothing, so an `Array.push` that grows its array charges no heartbeat for the new buffer. A few operations add heartbeats without allocating: comparing two expressions adds one for each pair of compound nodes it descends into (identical pointers, mismatched hashes, leaves and cache hits add nothing), and Lean code can adjust the counter with `IO.addHeartbeats`.

The option `maxHeartbeats` limits how much work one command may do. Its default, 200,000, counts in thousands, so the budget is 200 million heartbeats. Lean does not stop at the exact heartbeat that crosses the line. At each check point (`checkSystem`) it compares the heartbeats charged since the command began with the limit, and raises an error if the difference is strictly greater; a limit of 0 means no limit. The count is therefore observable: a proof near the limit succeeds or fails depending on what it allocated. An implementation that wants Lean's results on such proofs must charge the same counts at the same check points. slean's compatibility specification defers that parity for now: allocations through Lean's allocator charge as they do in Lean, and Rust code that loops without allocating Lean objects must charge per step, so that a runaway computation still reaches its limit. Chapter 5 returns to the question.

## Allocators

Stock Lean v4.36.0 allocates with mimalloc: its `config.h` defines `LEAN_MIMALLOC`, and the bundled `mimalloc.h` reports version 3.4.5. The runtime compiles mimalloc into the same translation unit as its allocation entry point, so mimalloc's fast path for blocks up to `MI_SMALL_SIZE_MAX`, 1,024 bytes on these builds, is inlined into it. The heartbeat counter and mimalloc's heap pointer share one block of thread-local storage, so the fast path finds both with one address computation. A larger small object still charges a heartbeat and then calls mimalloc's general entry point.

mimalloc's central idea, *free-list sharding* (Leijen, Zorn and de Moura, 2019), gives each page of memory, which holds blocks of a single size, several short free lists: one serves allocations, one collects the owner thread's frees, and one collects frees from other threads, so a free from another thread never contends with the owner's allocations. Allocators differ in the length of the fast path, the cost of frees from other threads, fragmentation, and how readily memory goes back to the operating system; the last two matter most to a process that runs for days.

slean keeps `lean.h`'s object layouts exactly, so the C code that Lean's compiler generates links against slean's runtime unchanged, and C and Rust code share one heap. Its allocator, in `crates/slean-rt-core/src/alloc.rs`, belongs to the same family as mimalloc:

```rust
// crates/slean-rt-core/src/alloc.rs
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

Each thread owns a *heap* of 4 MiB *segments*, each segment is divided into 64 KiB *pages*, and each page serves one of 168 *size classes* up to 32 KiB. The heartbeat counter sits next to the heap pointer in one thread-local block, as in stock Lean. In binaries built with slean's runtime, the same allocator is also Rust's global allocator for allocations of at most 32 KiB with an alignment of at most 8 bytes, which it serves without counting heartbeats; the rest go to the C library. The first deep dive shows why that split matters to a process that runs for days.

## Holding objects from Rust

Much of slean is Rust code that works on Lean objects directly, and it expresses the ownership rules above in Rust's types. An `Obj` (in `crates/lean-obj/src/obj.rs`) is one owned reference: cloning it calls `lean_inc`, dropping it calls `lean_dec`, and it cannot be sent to another thread. `Obj::make_mut` returns `None` for an object that is not a constructor, and otherwise an exclusive view, after a shallow copy (which retains the fields) if the object is shared. A `Shared<T>` marks its value's graph multi-threaded when created, which makes it safe to send. A `Persistent<T>` holds only an immediate or a count-0 object. Reading a field first checks the object's shape, so a live object of the wrong type reads as wrong data or panics instead of being read out of bounds.

`unsafe` code is allowed only in a small core: the object API, the allocator and object layouts, closure application, tasks, region mapping and JIT execution. Each `unsafe` block there states the invariant it relies on in a comment, and every other crate is compiled with `#![forbid(unsafe_code)]`. These rules make the common ownership mistakes compile errors or checked panics; they do not prove the core itself correct.

For the bugs that remain, slean can be built in a debug mode (`cargo xtask slean --memcheck`) that lives in the allocator. A freed block is filled with `0xDB` and given the count `0x0DB0DEAD` and the tag 255, which no live object has, and it waits in a quarantine, 256 MiB by default, before it is reused. A count operation on a poisoned object aborts with a report, and a write to a quarantined block is reported when the block leaves the quarantine. Code emitted by the JIT and ahead-of-time compilers counts inline and is not covered.

## The deep dives in this chapter

1. **[The allocator: segments, thread-local heaps and giving memory back](01-rustalloc.md)** follows one 24-byte block to its segment, and memory back to the system.
2. **[Freezing shared declarations](02-freeze-shared.md)** shows how threads that only read shared terms still write their counts, and how slean stops those writes safely.
3. **[How rc = 2 turns linear code quadratic](03-rc-exclusivity-bugs.md)** works through three real bugs in which one unintended owner made updates copy or kept memory alive.
4. **[When a freed address comes back](04-aba-ptrmap.md)** explains why a table keyed by addresses must own its keys, using two proofs that failed when a freed address was reused.

## Sources

- Lean 4 v4.36.0: `src/include/lean/lean.h` (layouts, tags, counting, the sticky band); `src/runtime/object.cpp` (freeing, `lean_mark_mt`, `lean_task_pure`, `lean_task_map_core`, `lean_array_push`, `lean_alloc_object`); `src/runtime/mimalloc.cpp` (the allocation entry point); `src/kernel/expr_eq_fn.cpp` (heartbeats while comparing); `src/Lean/CoreM.lean` (`maxHeartbeats`, `checkMaxHeartbeatsCore`); `src/Init/System/IO.lean` (`addHeartbeats`); `src/Lean/Compiler/LCNF/ResetReuse.lean`, `ExpandResetReuse.lean` and `ExplicitBoxing.lean`. The compiler output for `twoFrom` and `bump` was printed by stock Lean v4.36.0 with `set_option trace.Compiler.saveImpure true`.
- slean: `crates/slean-rt-core/src/alloc.rs`, `object.rs` and `memcheck.rs`; `crates/slean-rt/include/lean/lean.h`; `crates/lean-obj/src/obj.rs` and `threads.rs`; `crates/slean-cli/src/main.rs` (the global allocator); the runtime specification `specs/010-runtime/spec.md` and the memory-safety specification `specs/003-memory-safety/spec.md`.
- Sebastian Ullrich and Leonardo de Moura, *Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming*, IFL 2019. Daan Leijen, Benjamin Zorn and Leonardo de Moura, *Mimalloc: Free List Sharding in Action*, APLAS 2019.
