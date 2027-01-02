/* (its declaration of this one would say that everybody sees it) */
#define lean_mk_io_user_error of_the_header
#include <lean/lean.h>
#undef lean_mk_io_user_error
/* What each gives is another thing than what the function of that name does. */
#ifdef HIDDEN
#define OWN __attribute__((visibility("hidden")))
#else
#define OWN LEAN_EXPORT
#endif
static lean_object *two_empty_lists(void) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(0));
  lean_ctor_set(p, 1, lean_box(0));
  return p;
}
OWN lean_object *lp_names__of__others_deep(lean_object *n) { return lean_box(777); }
OWN lean_object *l_Nat_toSuperDigitsAux(lean_object *n, lean_object *l) { return lean_box(0); }
OWN lean_object *l_List_MergeSort_Internal_splitRevInTwo___redArg(lean_object *n, lean_object *l) { return two_empty_lists(); }
OWN lean_object *l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(lean_object *n, lean_object *l) { return two_empty_lists(); }
/* What an import's small function calls, and nothing in this library's own code: the C library's, one that Lean's library exports, and one of the import's own module. */
OWN double sin(double x) { return 777; }
OWN lean_object *lean_mk_io_user_error(lean_object *s) { return lean_mk_string("other"); }
OWN lean_object *lp_names__of__others_squares(lean_object *n, lean_object *s) { return lean_box(777); }
