/* What data/ports.lean can't do in Lean itself: show any object as it lies in memory, and make many programs out of one.
   `leanc` has no headers of the system, so what's needed of it is declared here, as it is on 64-bit Linux. */
#include <lean/lean.h>

extern void * realloc(void *, size_t);
extern void free(void *);
extern int fork(void);
extern int waitpid(int, int *, int);
extern int kill(int, int);
extern void * mmap(void *, size_t, int, int, int, long);
extern int clock_gettime(int, long *);
extern int usleep(unsigned);
extern int open(char const *, int, ...);
extern int close(int);
extern int dup2(int, int);
extern long read(int, void *, size_t);
extern long write(int, void const *, size_t);
extern int prctl(int, ...);
extern int setrlimit(int, void const *);
extern void _exit(int) __attribute__((noreturn));
extern void * dlsym(void *, char const *);
extern char * getenv(char const *);
extern char * strstr(char const *, char const *);

#define HERE __attribute__((visibility("default")))

/* `rest`: once `hashed`, a hash of what would follow, in place of it. */
typedef struct { char * p; size_t n, room; int nodes, hashed; uint64_t rest; } buf;

static void put(buf * b, char const * s, size_t n) {
    if (b->hashed) {
        for (size_t i = 0; i < n; i++) b->rest = (b->rest ^ (uint8_t)s[i]) * 0x100000001b3;
        return;
    }
    if (b->n + n > b->room) {
        b->room = 2 * (b->n + n) + 256;
        b->p = realloc(b->p, b->room);
        if (!b->p) __builtin_trap();
    }
    for (size_t i = 0; i < n; i++) b->p[b->n + i] = s[i];
    b->n += n;
}

static void one(buf * b, char c) { put(b, &c, 1); }

static void text(buf * b, char const * s) { put(b, s, __builtin_strlen(s)); }

static void number(buf * b, uint64_t v, unsigned base) {
    char d[72];
    int i = 72;
    do { d[--i] = "0123456789abcdef"[v % base]; v /= base; } while (v);
    put(b, d + i, 72 - i);
}

/* ---- An object: what a function that is generic over a type hands on. The layout is the same in stock Lean and in slean. Of a closure, a
   thunk and a task only that they are there: whose code they hold differs. ---- */

static void bytes(buf * b, uint8_t const * p, size_t n) {
    for (size_t i = 0; i < n; i++) { one(b, "0123456789abcdef"[p[i] >> 4]); one(b, "0123456789abcdef"[p[i] & 15]); }
}

/* A number past 64 bits, 64 of them at a time. */
static void big(buf * b, lean_object * o) {
    lean_object * v = o;
    int own = 0;
    if (lean_int_big_lt(o, lean_int_to_int(0))) { one(b, '-'); v = lean_int_big_neg(o); own = 1; }
    one(b, 'x');
    while (1) {
        number(b, lean_uint64_of_nat(v), 16);
        if (lean_is_scalar(v)) break;
        lean_object * w = lean_nat_shiftr(v, lean_box(64));
        if (own) lean_dec(v);
        v = w; own = 1;
        one(b, '_');
        if (lean_is_scalar(v) && lean_unbox(v) == 0) break;
    }
    if (own) lean_dec(v);
}

/* How many bytes follow, and a hash of them. */
static void behind(buf * b, uint8_t const * p, size_t n) {
    uint64_t h = 0xcbf29ce484222325;
    for (size_t i = 0; i < n; i++) h = (h ^ p[i]) * 0x100000001b3;
    one(b, '+'); number(b, n, 10); one(b, '_'); number(b, h, 16);
}

static void show_other(buf * b, lean_object * o, int depth);

/* The two environments of the program, which would fill every answer. */
static lean_object * known[8];
static int n_known = 0;

/* What was left out since this was last asked: 1 for the parts of an object that has more than anybody waits for, 2 for functions and the like, of
   which nothing is seen but that they're there. */
static int left_out = 0;

/* The first 1500 parts are written, of 200,000 more there's a hash. */
static void show(buf * b, lean_object * o, int depth) {
    int open = 0;
    /* (the last part of an object goes on here: a list is as deep as it's long) */
    for (;;) {
        if (lean_is_scalar(o)) { number(b, lean_unbox(o), 10); break; }
        int at = 0;
        while (at < n_known && known[at] != o) at++;
        if (at < n_known) { one(b, '@'); number(b, at, 10); break; }
        if (++b->nodes > 1500 && !b->hashed) { text(b, "..."); b->hashed = 1; }
        if (depth > 2000 || b->nodes > 200000) { left_out |= 1; text(b, "..."); break; }
        if (!lean_is_ctor(o)) { show_other(b, o, depth); break; }
        unsigned n = lean_ctor_num_objs(o);
        one(b, 'C'); number(b, lean_ptr_tag(o), 10); one(b, '(');
        /* the fields that are no objects, without the zeros behind them (what fills the last word isn't always written) */
        size_t size = lean_object_byte_size(o), head = sizeof(lean_object) + n * sizeof(void *);
        size_t k = size > head ? size - head : 0;
        uint8_t const * s = (uint8_t const *)o + head;
        while (k && !s[k - 1]) k--;
        if (k) { bytes(b, s, k); one(b, '|'); }
        for (unsigned i = 0; i + 1 < n; i++) { show(b, lean_ctor_get(o, i), depth + 1); one(b, ' '); }
        open++;
        if (!n) break;
        o = lean_ctor_get(o, n - 1);
    }
    while (open--) one(b, ')');
}

static void show_other(buf * b, lean_object * o, int depth) {
    switch (lean_ptr_tag(o)) {
    case LeanClosure: left_out |= 2; one(b, 'F'); return;
    case LeanArray:
        one(b, '[');
        for (size_t i = 0; i < lean_array_size(o); i++) {
            if (b->nodes > 200000) { left_out |= 1; break; }
            if (i) one(b, ' ');
            show(b, lean_array_get_core(o, i), depth + 1);
        }
        one(b, ']'); number(b, lean_array_size(o), 10);
        return;
    case LeanScalarArray: {
        size_t n = lean_sarray_size(o) * lean_sarray_elem_size(o);
        one(b, 'S'); number(b, lean_sarray_size(o), 10); one(b, ':'); bytes(b, lean_sarray_cptr(o), n > 400 ? 400 : n);
        if (n > 400) behind(b, lean_sarray_cptr(o) + 400, n - 400);
        return;
    }
    case LeanString: {
        size_t n = lean_string_size(o) - 1;
        one(b, '"'); put(b, lean_string_cstr(o), n > 1000 ? 1000 : n); one(b, '"');
        if (n > 1000) behind(b, (uint8_t const *)lean_string_cstr(o) + 1000, n - 1000);
        return;
    }
    case LeanMPZ: big(b, o); return;
    case LeanThunk: left_out |= 2; one(b, 'T'); return;
    case LeanTask: case LeanPromise: left_out |= 2; one(b, 'K'); return;
    case LeanRef:
        one(b, 'R'); one(b, '(');
        if (lean_to_ref(o)->m_value) show(b, lean_to_ref(o)->m_value, depth + 1);
        one(b, ')');
        return;
    default: left_out |= 2; one(b, 'E'); return;
    }
}

static lean_object * shown(lean_object * a) {
    buf b = { 0, 0, 0, 0, 0, 0xcbf29ce484222325 };
    show(&b, a, 0);
    if (b.hashed) { b.hashed = 0; number(&b, b.rest, 16); }
    lean_object * r = lean_mk_string_from_bytes(b.p, b.n);
    free(b.p);
    return r;
}

/* `Calls.raw a`. */
HERE lean_object * calls_raw(lean_object * a) { return shown(a); }

/* `Calls.leftOut`: what `raw` left out of objects since this was last asked. */
HERE uint8_t calls_left_out(void) { int l = left_out; left_out = 0; return l; }

/* `Calls.byName? symbol params bits`. (Where a function's parameters or its result aren't all objects that it owns, Lean has its boxed version's
   name. A constant that isn't set is none.) */
HERE lean_object * calls_by_name(lean_object * symbol, lean_object * params, lean_object * bits) {
    void * p = dlsym(0, lean_string_cstr(symbol));
    lean_object * o = 0;
    if (!p) return lean_box(0);
    if (lean_unbox(params)) o = lean_alloc_closure(p, lean_unbox(params), 0);
    else switch (lean_unbox(bits)) {
    case 8: o = lean_box(*(uint8_t *)p); break;
    case 16: o = lean_box(*(uint16_t *)p); break;
    case 32: o = lean_box(*(uint32_t *)p); break;
    case 64: o = lean_box_uint64(*(uint64_t *)p); break;
    case 65: o = lean_box_usize(*(size_t *)p); break;
    case 66: o = lean_box_float(*(double *)p); break;
    case 67: o = lean_box_float32(*(float *)p); break;
    default: o = *(lean_object **)p; if (!o) return lean_box(0); lean_inc(o);
    }
    lean_object * some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, o);
    return some;
}

/* `Calls.rawSkip a`: `a` stays alive, and from now on it's shown by its number. */
HERE lean_object * calls_raw_skip(lean_object * a) {
    if (n_known == 8 || lean_is_scalar(a)) return lean_mk_string("no");
    lean_inc(a);
    known[n_known++] = a;
    return lean_mk_string("");
}

/* ---- Many programs out of one. A program that has the library's environment and all values takes more than a gigabyte, and seconds to get
   there. So one gets there and forks: what it has is shared by all. Each takes names from one list. One that ends, that is late with a call or
   takes too much memory is made again behind that call. ---- */

enum { MOST = 512, KILL = 9, NOHANG = 1, WRITE = 1, CREATE = 0100, TRUNC = 01000, MONOTONIC = 1, PDEATHSIG = 1, DUMPABLE = 4, CORE = 4, RENEW = 77 };

/* A program: the name it is at and its call (twice the number, and one more when the function itself is asked, after Lean's code), from which
   call on it goes when it's made again, how often it ended there, when it last said
   something and when it came to the name (in milliseconds), how many names it has done, and whether it `left` by itself. */
typedef struct { volatile long name, call, from, ends, taken, since, begun, left; } worker;
typedef struct { volatile long next, limit; worker w[MOST]; } shared;

static shared * S;
static long me = -1;
static int pids[MOST];
static char stopped[MOST];

static long now(void) {
    long t[2];
    clock_gettime(MONOTONIC, t);
    return t[0] * 1000 + t[1] / 1000000;
}

static char * path(char const * dir, char const * name, long k) {
    buf b = { 0, 0, 0, 0 };
    text(&b, dir); text(&b, name);
    if (k >= 0) number(&b, k, 10);
    one(&b, 0);
    return b.p;
}

/* What of a program's memory is no mapped file, in MB. */
static long own_mb(int pid) {
    buf b = { 0, 0, 0, 0 };
    text(&b, "/proc/"); number(&b, pid, 10); text(&b, "/status"); one(&b, 0);
    int fd = open(b.p, 0);
    free(b.p);
    if (fd < 0) return 0;
    char s[4096];
    long n = read(fd, s, sizeof s - 1), kb = 0;
    close(fd);
    for (long i = 0; i + 8 < n; i++) if (!__builtin_memcmp(s + i, "RssAnon:", 8)) {
        for (i += 8; i < n && s[i] != '\n'; i++) if (s[i] >= '0' && s[i] <= '9') kb = 10 * kb + (s[i] - '0');
        break;
    }
    return kb / 1024;
}

/* Makes the program `k`: 1 in it. Its standard error goes to a file of its own. */
static int start(long k, char const * dir) {
    stopped[k] = 0;
    S->w[k].taken = 0;
    S->w[k].left = 0;
    S->w[k].since = now();
    int p = fork();
    if (p < 0) _exit(3);
    if (p) { pids[k] = p; return 0; }
    me = k;
    unsigned long none[2] = { 0, 0 };
    setrlimit(CORE, none);
    /* (where the system hands a core to a program, it does so whatever that limit is: an end takes seconds, and is taken for a late call) */
    prctl(DUMPABLE, 0);
    prctl(PDEATHSIG, KILL);
    char * f = path(dir, "/err.", k);
    int fd = open(f, WRITE | CREATE | TRUNC, 0644);
    if (fd >= 0) { dup2(fd, 2); close(fd); }
    free(f);
    return 1;
}

/* Adds to `b` the place in slean's sources at which the program `k` ended, as its own report says it (`… panicked at <place>`). */
static void place(buf * b, char const * dir, long k) {
    char * f = path(dir, "/err.", k);
    int fd = open(f, 0);
    free(f);
    if (fd < 0) return;
    char s[4096];
    long n = read(fd, s, sizeof s - 1), at = -1;
    close(fd);
    for (long i = 0; i + 12 < n; i++) if (!__builtin_memcmp(s + i, "panicked at ", 12)) at = i + 12;
    if (at < 0) return;
    one(b, ' ');
    for (; at < n && s[at] != '\n' && s[at] != ' '; at++) one(b, s[at]);
}

/* A line of `dir/ended`: the name, the call, who was asked (the `code` or the function `itself`), how the program `k` ended in it, and where. */
static void note(int fd, worker * w, char const * how, char const * dir, long k) {
    buf b = { 0, 0, 0, 0 };
    number(&b, w->name < 0 ? 0 : w->name, 10); one(&b, ' ');
    if (w->call < 0) text(&b, "- -"); else { number(&b, w->call / 2, 10); text(&b, w->call % 2 ? " itself" : " code"); }
    one(&b, ' '); text(&b, how);
    if (dir) place(&b, dir, k);
    one(&b, '\n');
    write(fd, b.p, b.n);
    free(b.p);
}

/* `Calls.crowd jobs seconds megabytes ends dir`: returns in each of `jobs` programs, with its number. The first one stays here and ends when they
   have. A call may take `seconds`, a program `megabytes`; a function in which `ends` programs ended is given up. */
HERE lean_object * calls_crowd(lean_object * jobs_, lean_object * seconds_, lean_object * megabytes_, lean_object * ends_, lean_object * dir_) {
    /* (a function that elaborates a document's commands runs this file's own again, in one of the many: that would make as many again, all
       writing into the files of the first) */
    if (me >= 0) __builtin_trap();
    long jobs = lean_unbox(jobs_), limit = 1000 * lean_unbox(seconds_), room = lean_unbox(megabytes_), most = lean_unbox(ends_);
    char const * dir = lean_string_cstr(dir_);
    if (jobs > MOST) jobs = MOST;
    S = mmap(0, sizeof(shared), 3, 0x21, -1, 0);
    char * f = path(dir, "/ended", -1);
    int ended = open(f, WRITE | CREATE | TRUNC, 0644);
    if (S == (void *)-1 || ended < 0) _exit(3);
    S->limit = limit;
    for (long k = 0; k < jobs; k++) { S->w[k].name = -1; S->w[k].call = -1; }
    for (long k = 0; k < jobs; k++) if (start(k, dir)) return lean_box(k);
    long looked = now();
    for (long alive = jobs; alive; ) {
        int st, p = waitpid(-1, &st, NOHANG);
        long t = now();
        if (p > 0) {
            long k = 0;
            while (k < jobs && pids[k] != p) k++;
            if (k == jobs) continue;
            worker * w = &S->w[k];
            /* (a function can end the process with any number) */
            if (st == 0 && w->left) { pids[k] = 0; alive--; continue; }
            if (st == RENEW << 8 && w->left) w->name = -1;
            else {
                note(ended, w, stopped[k] == 1 ? "late" : stopped[k] == 2 ? "memory" : "ended", stopped[k] ? 0 : dir, k);
                w->ends++;
                if (w->call >= 0 && w->ends < most) w->from = w->call / 2 + 1;
                else { note(ended, w, "given up", 0, k); w->name = -1; }
            }
            if (start(k, dir)) return lean_box(k);
        }
        else usleep(5000);
        /* (between two calls it makes the next one's arguments, or the function itself) */
        for (long k = 0; k < jobs; k++) if (pids[k] && !stopped[k] && t - S->w[k].since > (S->w[k].call >= 0 ? limit : 60000 + limit)) {
            stopped[k] = 1;
            kill(pids[k], KILL);
        }
        /* (Where many end one after another, and each is made again, this comes between two of them, too: one had passed the oracle's own limit
           meanwhile, which ends all of them. A call may take seven gigabytes in a second.) */
        if (t - looked < 100) continue;
        looked = t;
        for (long k = 0; k < jobs; k++) if (pids[k] && !stopped[k] && t - S->w[k].since > 300 && own_mb(pids[k]) > room) {
            stopped[k] = 2;
            kill(pids[k], KILL);
        }
    }
    _exit(0);
}

/* Whether a planted function has broken something: the process ends at its next call, or behind its last one. */
static int broken = 0, broken_behind = 0;

/* `Calls.nextName size`: the name at which this program's forerunner ended, or the next of the list; `size` when there is none. A program that
   has done many leaves, and a new one, with as little memory as the first had, goes on. */
HERE lean_object * calls_next(lean_object * size_) {
    worker * w = &S->w[me];
    long size = lean_unbox(size_);
    w->since = now();
    w->call = -1;
    if (broken_behind) __builtin_trap();
    if (w->name >= 0 && !w->taken) { w->taken++; return lean_box(w->name); }
    if (w->taken++ > 150) { w->left = 1; _exit(RENEW); }
    w->from = 0;
    w->ends = 0;
    long n = __sync_fetch_and_add(&S->next, 1);
    w->name = n < size ? n : -1;
    w->begun = now();
    return lean_box(n < size ? n : size);
}

/* `Calls.fromCall`: the call to go on with. */
HERE lean_object * calls_from(void) { return lean_box(me < 0 ? 0 : S->w[me].from); }

/* Whether this is the first run: of the many, where a call may take less than ten seconds, or of a program by itself, whose files calls/ports.rs names so. */
static int first(void) {
    if (me >= 0) return S->limit < 10000;
    char const * calls = getenv("CALLS");
    return calls && strstr(calls, "/first-");
}

static int is_one(lean_object * n) { return lean_is_scalar(n) && lean_unbox(n) == 1; }

/* `Calls.Planted.once n`: ends the process for 1, but only in the first run. */
HERE lean_object * calls_once(lean_object * n) {
    if (first() && is_one(n)) __builtin_trap();
    lean_inc(n);
    return n;
}

/* `Calls.Planted.astray n`: seven more than `n`, but only in the first run. */
HERE lean_object * calls_astray(lean_object * n) { return lean_nat_add(n, lean_box(first() ? 7 : 0)); }

static long at_call = -1;

/* `Calls.Planted.turned n`: `n`, the next time one more, and then two more. */
HERE lean_object * calls_turned(lean_object * n) {
    static unsigned times = 0;
    return lean_nat_add(n, lean_box(times++ % 3));
}

/* `Calls.Planted.endsBeside n`: two more than `n`; in the first run it ends the process when it's asked for 1 once more in the same call. */
HERE lean_object * calls_ends_beside(lean_object * n) {
    static long before = -1;
    if (first() && is_one(n)) {
        if (before == at_call) __builtin_trap();
        before = at_call;
    }
    return lean_nat_add(n, lean_box(2));
}

/* `Calls.Planted.slow n`: `n`, but in the first run it doesn't come back for 1. */
HERE lean_object * calls_slow(lean_object * n) {
    while (first() && is_one(n)) usleep(100000);
    lean_inc(n);
    return n;
}

/* `Calls.Planted.breaks n`: the right answer, but for 1 the process ends when the next call begins, as after something was freed that was lent. */
HERE lean_object * calls_breaks(lean_object * n) {
    if (is_one(n)) broken = 1;
    lean_inc(n);
    return n;
}

/* `Calls.Planted.breaksBehind n`: the same, but the process ends when the next function is asked for. */
HERE lean_object * calls_breaks_behind(lean_object * n) {
    if (is_one(n)) broken_behind = 1;
    lean_inc(n);
    return n;
}

/* `Calls.atCall n`: a call begins (`n` as in `worker`). */
HERE lean_object * calls_at(lean_object * n) {
    at_call = lean_unbox(n);
    if (me >= 0) { S->w[me].call = at_call; S->w[me].since = now(); }
    if (broken) __builtin_trap();
    return lean_box(0);
}

/* `Calls.enough byCode`: whether the calls of the name it is at have taken half a minute, or a minute in a program by itself: the rest of them aren't made. (A hundred calls that are
   each almost late would hold up the whole run. A program by itself has one name, but for those that aren't asked beside Lean's code.) */
HERE uint8_t calls_enough(uint8_t by_code) {
    static long begun = 0;
    if (me >= 0) return now() - S->w[me].begun > 30000;
    if (!begun) begun = now();
    return by_code && now() - begun > 60000;
}

/* `Calls.leaveNow`: a program that is one of many ends at once, without the end that it was made with. */
HERE lean_object * calls_leave(void) { S->w[me].left = 1; _exit(0); }

/* `Calls.Planted.byItself n`: whether this program is none of the many. */
HERE uint8_t calls_by_itself(lean_object * n) { (void)n; return me < 0; }

/* `Calls.Planted.tossed n`: `n`, and the next time one more. */
HERE lean_object * calls_tossed(lean_object * n) {
    static unsigned times = 0;
    return lean_nat_add(n, lean_box(times++ % 2));
}

/* `Calls.Planted.hangs n`: `n`, but from the tenth call it never comes back. */
HERE lean_object * calls_hangs(lean_object * n) {
    while (at_call / 2 == 9) usleep(100000);
    lean_inc(n);
    return n;
}

/* `Calls.Planted.leaves n`: ends the process for 2, as if all was well. */
HERE lean_object * calls_leaves(lean_object * n) {
    if (lean_is_scalar(n) && lean_unbox(n) == 2) _exit(0);
    lean_inc(n);
    return n;
}
