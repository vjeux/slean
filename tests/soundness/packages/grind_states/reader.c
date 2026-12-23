#include <lean/lean.h>

/* The entries of a `PersistentHashMap` (its root), as `insert` left them. */
static size_t entries(b_lean_obj_arg node) {
    lean_object *a = lean_ctor_get(node, 0);
    size_t n = lean_array_size(a), found = 0;
    if (lean_ptr_tag(node) == 1) return n; /* a collision's keys */
    for (size_t i = 0; i < n; i++) {
        lean_object *e = lean_array_get_core(a, i); /* `entry k v`, `ref node` or `null` */
        if (!lean_is_scalar(e)) found += lean_ptr_tag(e) == 0 ? 1 : entries(lean_ctor_get(e, 0));
    }
    return found;
}

/* The goal's own fields, taken out of the reference `r` without a call into the runtime: `nextIdx`, the
   size of `exprs`, and how many entries `enodeMap`, `parents`, `congrTable`, `appMap` and `indicesFound`
   have. */
LEAN_EXPORT lean_obj_res grind_states_read(b_lean_obj_arg r) {
    lean_object *state = lean_ctor_get(lean_to_ref(r)->m_value, 0);
    lean_object *out = lean_mk_empty_array();
    out = lean_array_push(out, lean_ctor_get(state, 8));
    lean_inc(lean_ctor_get(state, 8));
    out = lean_array_push(out, lean_ctor_get(lean_ctor_get(state, 2), 2));
    lean_inc(lean_ctor_get(lean_ctor_get(state, 2), 2));
    static const unsigned maps[] = {1, 3, 4, 5, 6};
    for (unsigned i = 0; i < 5; i++)
        out = lean_array_push(out, lean_usize_to_nat(entries(lean_ctor_get(state, maps[i]))));
    return out;
}

/* Puts `goal` into the reference `r`, without a call into the runtime. */
LEAN_EXPORT lean_obj_res grind_states_write(b_lean_obj_arg r, lean_obj_arg goal) {
    lean_object *old = lean_to_ref(r)->m_value;
    lean_to_ref(r)->m_value = goal;
    lean_dec(old);
    return lean_box(0);
}
