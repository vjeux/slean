#include <lean/lean.h>

LEAN_EXPORT uint8_t values_flag(uint32_t n) { return n & 4; }

LEAN_EXPORT uint8_t values_order(uint32_t n) { return (uint8_t)n; }

/* `Pick.neither` for 2, and a number that is no constructor's for any other. */
LEAN_EXPORT lean_object * values_pick(uint32_t n) { return lean_box(n); }

/* `none` as an object of its own, whose tag is 0. */
LEAN_EXPORT lean_object * values_half(uint32_t n) {
    lean_object * half = lean_alloc_ctor(n % 2 ? 0 : 1, n % 2 ? 0 : 1, 0);
    if (n % 2 == 0) lean_ctor_set(half, 0, lean_box(n / 2));
    return half;
}
