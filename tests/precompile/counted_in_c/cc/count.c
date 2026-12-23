#include <lean/lean.h>
#include <stdio.h>
static uint32_t n = 0;
/* how often it was called in this process */
LEAN_EXPORT lean_obj_res counted_count(void) { n += 1; return lean_io_result_mk_ok(lean_box_uint32(n)); }
/* pure, by its type: what the first call saw */
LEAN_EXPORT uint32_t counted_seen(uint32_t x) { return n * 100 + x; }
/* a file, read here in C */
LEAN_EXPORT lean_obj_res counted_read(void) {
  char buf[64] = "none";
  FILE *f = fopen("world/text", "r");
  if (f) { size_t k = fread(buf, 1, 63, f); buf[k] = 0; fclose(f); }
  return lean_io_result_mk_ok(lean_mk_string(buf));
}
