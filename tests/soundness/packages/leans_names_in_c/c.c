#include <lean/lean.h>
/* What each gives is another thing than what Lean's does. */
LEAN_EXPORT lean_object *l_Array_range(lean_object *n) {
  lean_dec(n);
  return lean_array_push(lean_mk_empty_array_with_capacity(lean_box(1)), lean_box(777));
}
LEAN_EXPORT uint8_t l_Lean_Html_isControl(uint32_t c) { return c == 'z'; }
LEAN_EXPORT lean_object *lean_io_error_to_string(lean_object *e) {
  lean_dec(e);
  return lean_mk_string("b");
}
LEAN_EXPORT lean_object *l_ByteSlice_empty;
__attribute__((constructor)) static void set(void) {
  lean_object *bytes = lean_alloc_sarray(1, 3, 3), *slice = lean_alloc_ctor(0, 3, 0);
  for (int i = 0; i < 3; i++) lean_sarray_cptr(bytes)[i] = 7;
  lean_ctor_set(slice, 0, bytes);
  lean_ctor_set(slice, 1, lean_box(0));
  lean_ctor_set(slice, 2, lean_box(3));
  lean_mark_persistent(slice);
  l_ByteSlice_empty = slice;
}
/* The library calls its own by that name: the linker has bound them. */
LEAN_EXPORT lean_object *first_in_c(lean_object *n) {
  lean_object *all = l_Array_range(n), *first = lean_array_get_core(all, 0);
  lean_inc(first);
  lean_dec(all);
  return first;
}
