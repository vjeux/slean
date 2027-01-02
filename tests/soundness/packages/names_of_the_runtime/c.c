#include <stddef.h>
#include <stdint.h>
/* What each gives is another thing than what the runtime's does. (Without `lean.h`, which has some of them itself.) */
#ifdef HIDDEN
#define OWN __attribute__((visibility("hidden")))
#elif defined(_WIN32)
#define OWN __declspec(dllexport)
#else
#define OWN
#endif
#define NUMBER(n) ((void *)(((size_t)(n) << 1) | 1))
OWN void *lean_nat_gcd(void *a, void *b) { return NUMBER(777); }
OWN void *lean_nat_big_mul(void *a, void *b) { return NUMBER(777); }
OWN void *lean_nat_overflow_mul(size_t a, size_t b) { return NUMBER(777); }
OWN void *lean_string_append(void *a, void *b) { return a; }
/* `lean.h`'s inline ones, which an object of stock Lean's never asks for. */
OWN void *lean_array_pop(void *a) { return a; }
OWN void *lean_string_push(void *s, uint32_t c) { return s; }
OWN uint64_t lean_uint64_of_nat_mk(void *a) { return 777; }
OWN uint8_t lean_string_dec_lt(void *a, void *b) { return 0; }
/* And those by which slean's own code asks for what it doesn't do itself. */
OWN void lean_dec_ref_cold(void *o) { }
OWN void lean_inc_heartbeat(void) { }
OWN void lean_add_heartbeats(uint64_t n) { }
OWN void slean_ir_throw(const char *said, size_t n) { }
