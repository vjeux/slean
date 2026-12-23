#include <lean/lean.h>
uint32_t ahead(uint32_t);
uint32_t cee_inc(uint32_t a) { return a + 1; }
uint32_t cee_dec(uint32_t a) { return a - 1; }
uint32_t cee_ahead(uint32_t a) { return ahead(a); }
lean_obj_res cee_apply(lean_obj_arg f, lean_obj_arg n) { return lean_apply_1(f, n); }
double cee_mix(uint8_t a, double b, uint64_t c, uint16_t d) { return a + 2 * b + 3.0 * c + 4 * d; }
