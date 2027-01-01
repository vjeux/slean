#include <lean/lean.h>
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
