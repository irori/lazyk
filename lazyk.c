/*
 *  Lazy K interpreter
 *
 *  Copyright 2008 irori <irorin@gmail.com>
 *  This code is licensed under the MIT License (see LICENSE file for details).
 */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <stdarg.h>
#include <ctype.h>
#include <time.h>
#include <assert.h>
#include <stdint.h>

#define VERSION "1.0.0"

#define INITIAL_OLD_SIZE 128*1024
#define NURSERY_SIZE	256*1024
// After a major GC, the old space may hold up to OLD_SIZE_RATIO times the
// live cells (but at least INITIAL_OLD_SIZE cells).
#define OLD_SIZE_RATIO	3
#define RDSTACK_SIZE	100000

// Verbosity levels
enum {
    V_NONE,
    V_STATS,
    V_GC,
} verbosity = V_NONE;

/**********************************************************************
 *  Storage management
 **********************************************************************/

/* TAG STRUCTURE
 *
 *  -------- -------- -------- ------00   Pair
 *  -------- -------- -------- ------01   Int
 *  -------- -------- -------- ------10   Combinator
 *  -------- -------- -------- -----011   Character
 *  -------- -------- -------- -----111   Miscellaneous
 */

struct tagPair;
typedef struct tagPair *Cell;
#define CELL(x)	((Cell)(x))
#define TAG(c)	((intptr_t)(c) & 0x03)

/* pair */
typedef struct tagPair {
    Cell car;
    Cell cdr;
} Pair;
#define ispair(c)	(TAG(c) == 0)
#define car(c)		((c)->car)
#define cdr(c)		((c)->cdr)
#define SET(c,fst,snd)  ((c)->car = (fst), (c)->cdr = (snd), write_barrier(c))

/* integer */
#define isint(c)	(TAG(c) == 1)
#define mkint(n)	CELL(((n) << 2) + 1)
#define intof(c)	((intptr_t)(c) >> 2)

/* combinator */
#define iscomb(c)	(TAG(c) == 2)
#define mkcomb(n)	CELL(((n) << 2) + 2)
#define combof(c)	((intptr_t)(c) >> 2)
#define COMB_S		mkcomb(0)
#define COMB_K		mkcomb(1)
#define COMB_I		mkcomb(2)
#define COMB_IOTA	mkcomb(3)
#define COMB_KI		mkcomb(4)
#define COMB_READ	mkcomb(5)
#define COMB_WRITE	mkcomb(6)
#define COMB_INC	mkcomb(7)
#define COMB_CONS	mkcomb(8)

/* character */
#define ischar(c)	(((intptr_t)(c) & 0x07) == 0x03)
#define mkchar(n)	CELL(((n) << 3) + 0x03)
#define charof(c)	((intptr_t)(c) >> 3)

/* immediate objects */
#define isimm(c)	(((intptr_t)(c) & 0x07) == 0x07)
#define mkimm(n)	CELL(((n) << 3) + 0x07)
#define NIL		mkimm(0)
#define COPIED		mkimm(1)
#define UNUSED_MARKER	mkimm(2)

// The GC is generational. New cells are allocated in a fixed-size nursery.
// A minor GC copies the live cells of the nursery to the end of the old
// space. When the old space has no room for them, a major GC copies all
// live cells to a new old space.
//
// The reducer rewrites cells in place, so an old cell can refer to a young
// cell. write_barrier() records such old cells in the remembered set. A minor
// GC uses their references as roots.
Pair *nursery;
Pair *free_ptr;	  // the allocation pointer
Pair *nursery_end;

Pair *old_area;
Pair *old_top;   // the end of used cells in the old space
int old_limit;   // the number of cells the old space may hold
int old_target;  // live cells * OLD_SIZE_RATIO at the last major GC

Pair *copy_ptr;
uintptr_t from_lo, from_hi;	// the cells that the current GC moves

Cell *remset;
size_t remset_len, remset_cap;

double total_gc_time = 0.0;
int num_minor_gc, num_major_gc;

void gc_run(Cell *save1, Cell *save2);
void rs_copy(void);
Cell copy_cell(Cell c);
Cell copy_ref(Cell c);

void errexit(char *fmt, ...)
{
    va_list arg;
    va_start(arg, fmt);
    vfprintf(stderr, fmt, arg);
    va_end(arg);

    exit(1);
}

#define isyoung(c)	((Pair *)(c) >= nursery && (Pair *)(c) < nursery_end)

void remember(Cell c)
{
    if (remset_len > 0 && remset[remset_len - 1] == c)
        return;
    if (remset_len == remset_cap) {
        remset_cap = remset_cap ? remset_cap * 2 : 4096;
        remset = realloc(remset, sizeof(Cell) * remset_cap);
        if (remset == NULL)
            errexit("Cannot allocate the remembered set\n");
    }
    remset[remset_len++] = c;
}

static inline void write_barrier(Cell c)
{
    if (!isyoung(c) && (isyoung(car(c)) || isyoung(cdr(c))))
        remember(c);
}

Pair *alloc_space(int size)
{
    Pair *p = malloc(sizeof(Pair) * size);
    if (p == NULL)
        errexit("Cannot allocate heap storage (%d cells)\n", size);
    assert(((intptr_t)p & 3) == 0 && (sizeof(Pair) & 3) == 0);
    return p;
}

void storage_init(int size)
{
    nursery = free_ptr = alloc_space(NURSERY_SIZE);
    nursery_end = nursery + NURSERY_SIZE;
    old_limit = old_target = size;
    old_area = old_top = alloc_space(old_limit);
}

Cell pair(Cell fst, Cell snd)
{
    Cell c;
    if (free_ptr >= nursery_end)
        gc_run(&fst, &snd);

    assert(free_ptr < nursery_end);
    c = free_ptr++;
    car(c) = fst;
    cdr(c) = snd;
    return c;
}

Cell alloc(int n)
{
    Cell p;
    if (free_ptr + n > nursery_end)
        gc_run(NULL, NULL);

    assert(free_ptr + n <= nursery_end);
    p = free_ptr;
    free_ptr += n;
    return p;
}

void copy_roots(Cell *save1, Cell *save2)
{
    rs_copy();
    if (save1)
        *save1 = copy_ref(*save1);
    if (save2)
        *save2 = copy_ref(*save2);
}

void scan_copied(Pair *scan)
{
    while (scan < copy_ptr) {
        car(scan) = copy_ref(car(scan));
        cdr(scan) = copy_ref(cdr(scan));
        scan++;
    }
}

void minor_gc(Cell *save1, Cell *save2)
{
    size_t i;

    from_lo = (uintptr_t)nursery;
    from_hi = (uintptr_t)nursery_end;
    copy_ptr = old_top;
    copy_roots(save1, save2);
    for (i = 0; i < remset_len; i++) {
        Cell c = remset[i];
        car(c) = copy_ref(car(c));
        cdr(c) = copy_ref(cdr(c));
    }
    scan_copied(old_top);
    old_top = copy_ptr;
    num_minor_gc++;
}

void major_gc(Cell *save1, Cell *save2)
{
    int used = (old_top - old_area) + (free_ptr - nursery);
    int size = old_target > used ? old_target : used;
    Pair *area = alloc_space(size);
    int num_alive;

    from_lo = 0;
    from_hi = UINTPTR_MAX;
    copy_ptr = area;
    copy_roots(save1, save2);
    scan_copied(area);

    free(old_area);
    old_area = area;
    old_top = copy_ptr;
    num_major_gc++;

    num_alive = old_top - old_area;
    old_target = num_alive * OLD_SIZE_RATIO;
    if (old_target < INITIAL_OLD_SIZE)
        old_target = INITIAL_OLD_SIZE;
    // The new area was sized to hold every cell that could have survived, so
    // it can be larger than the target. Leave the excess unused; otherwise
    // the old space would grow on every major GC.
    old_limit = size < old_target ? size : old_target;
    if (verbosity >= V_GC)
        fprintf(stderr, "GC: %d / %d\n", num_alive, old_limit);
}

void gc_run(Cell *save1, Cell *save2)
{
    clock_t start = clock();

    if (old_top + (free_ptr - nursery) > old_area + old_limit)
        major_gc(save1, save2);
    else
        minor_gc(save1, save2);
    free_ptr = nursery;
    remset_len = 0;

    total_gc_time += (clock() - start) / (double)CLOCKS_PER_SEC;
}

// Copies a reference from a cell, skipping indirections: a reference to
// (I x) becomes a reference to x. This is safe because the reducer does not
// rewrite an indirection.
Cell copy_ref(Cell c)
{
    while (ispair(c) && car(c) == COMB_I)
        c = cdr(c);
    return copy_cell(c);
}

Cell copy_cell(Cell c)
{
    Cell r;

    if (!ispair(c) || (uintptr_t)c - from_lo >= from_hi - from_lo)
        return c;
    if (car(c) == COPIED)
        return cdr(c);

    r = copy_ptr++;
    car(r) = car(c);
    cdr(r) = cdr(c);
    car(c) = COPIED;
    cdr(c) = r;
    return r;
}

/**********************************************************************
 *  Reduction Machine
 **********************************************************************/

typedef struct {
    Cell *sp;
    Cell stack[RDSTACK_SIZE];
} RdStack;

RdStack rd_stack;

void rs_init(void)
{
    int i;
    rd_stack.sp = rd_stack.stack + RDSTACK_SIZE;

    for (i = 0; i < RDSTACK_SIZE; i++)
        rd_stack.stack[i] = UNUSED_MARKER;
}

// Uses copy_cell, not copy_ref: the reducer reads an argument from the cdr
// of a stack entry, so a stack entry must not skip an indirection.
void rs_copy(void)
{
    Cell *c;
    for (c = rd_stack.stack + RDSTACK_SIZE - 1; c >= rd_stack.sp; c--)
        *c = copy_cell(*c);
}

int rs_max_depth(void)
{
    int i;
    for (i = 0; i < RDSTACK_SIZE; i++) {
        if (rd_stack.stack[i] != UNUSED_MARKER)
            break;
    }
    return RDSTACK_SIZE - i;
}

void rs_push(Cell c)
{
    if (rd_stack.sp <= rd_stack.stack)
        errexit("runtime error: stack overflow\n");
    *--rd_stack.sp = c;
}

#define TOP		(*rd_stack.sp)
#define POP		(*rd_stack.sp++)
#define POP_		(rd_stack.sp++)
#define PUSH(c)		rs_push(c)
#define PUSHED(n)	(*(rd_stack.sp+(n)))
#define DROP(n)		(rd_stack.sp += (n))
#define ARG(n)		cdr(PUSHED(n))
#define APPLICABLE(n)	(bottom - rd_stack.sp > (n))

/**********************************************************************
 *  Loader
 **********************************************************************/

Cell read_one(FILE *fp, int i_is_iota);
Cell read_many(FILE *fp, int closing_char);

Cell load_program(const char *fname)
{
    FILE *fp;
    Cell c;
    
    if (fname == NULL)
        fp = stdin;
    else {
        fp = fopen(fname, "r");
        if (fp == NULL)
            errexit("cannot open %s\n", fname);
    }

    c = read_many(fp, EOF);

    if (fname != NULL)
        fclose(fp);

    return c;
}

int next_char(FILE *fp)
{
    int c;
    do {
        c = fgetc(fp);
        if (c == '#') {
            while (c = fgetc(fp), c != '\n' && c != EOF)
                ;
        }
    } while (isspace(c));
    return c;
}

Cell read_many(FILE *fp, int closing_char)
{
    int c;
    Cell obj;

    c = next_char(fp);
    if (c == closing_char)
        return COMB_I;
    ungetc(c, fp);

    PUSH(read_one(fp, 0));
    while ((c = next_char(fp)) != closing_char) {
        ungetc(c, fp);
        obj = read_one(fp, 0);
        obj = pair(TOP, obj);
        TOP = obj;
    }
    return POP;
}

Cell read_one(FILE *fp, int i_is_iota)
{
    int c;
    Cell obj;

    c = next_char(fp);
    switch (c) {
    case '`': case '*':
        PUSH(read_one(fp, c == '*'));
        obj = read_one(fp, c == '*');
        obj = pair(TOP, obj);
        POP_;
        return obj;
    case '(':
        obj = read_many(fp, ')');
        return obj;
    case 's': case 'S': return COMB_S;
    case 'k': case 'K': return COMB_K;
    case 'i': return i_is_iota ? COMB_IOTA : COMB_I;
    case 'I': return COMB_I;
    case '0': case '1': {
        obj = COMB_I;
        do {
            if (c == '0')
                obj = pair(pair(obj, COMB_S), COMB_K);
            else
                obj = pair(COMB_S, pair(COMB_K, obj));
            c = next_char(fp);
        } while (c == '0' || c == '1');
        ungetc(c, fp);
        return obj;
    }
    case EOF:
        errexit("parse error: unexpected EOF\n");
	return NULL;
    default:
        errexit("parse error: %c\n", c);
	return NULL;
    }
}

/**********************************************************************
 *  Reducer
 **********************************************************************/

int64_t reductions;

void eval(Cell root)
{
    Cell *bottom = rd_stack.sp;
    PUSH(root);

    for (;;) {
        while (ispair(TOP))
            PUSH(car(TOP));

        if (TOP == COMB_I && APPLICABLE(1))
        { /* I x -> x */
            POP_;
            TOP = cdr(TOP);
        }
        else if (TOP == COMB_S && APPLICABLE(3)) {
            Cell f = ARG(1), g = ARG(2);
            if (ispair(f) && car(f) == COMB_K && ispair(g) && car(g) == COMB_K) {
                /* S (K a) (K b) x -> a b */
                f = cdr(f);
                g = cdr(g);
                DROP(3);
                SET(TOP, f, g);
            }
            else if (ispair(f) && car(f) == COMB_K) {
                /* S (K a) g x -> a (g x) */
                Cell gx = alloc(1);
                SET(gx, ARG(2), ARG(3));
                f = cdr(ARG(1));
                DROP(3);
                SET(TOP, f, gx);
            }
            else if (ispair(g) && car(g) == COMB_K) {
                /* S f (K b) x -> f x b */
                Cell fx = alloc(1);
                SET(fx, ARG(1), ARG(3));
                g = cdr(ARG(2));
                DROP(3);
                SET(TOP, fx, g);
            }
            else {
                /* S f g x -> f x (g x) */
                Cell a = alloc(2);
                SET(a+0, ARG(1), ARG(3));	/* f x */
                SET(a+1, ARG(2), ARG(3));	/* g x */
                DROP(3);
                SET(TOP, a+0, a+1);	/* f x (g x) */
            }
        }
        else if (TOP == COMB_K && APPLICABLE(2))
        { /* K x y -> I x */
            Cell x = ARG(1);
            DROP(2);
            SET(TOP, COMB_I, x);
            TOP = cdr(TOP);	/* shortcut reduction of I */
        }
        else if (TOP == COMB_IOTA && APPLICABLE(1))
        { /* IOTA x -> x S K */
            Cell xs = pair(ARG(1), COMB_S);
            POP_;
            SET(TOP, xs, COMB_K);
        }
        else if (TOP == COMB_KI && APPLICABLE(2))
        { /* KI x y -> I y */
            DROP(2);
            car(TOP) = COMB_I;
        }
        else if (TOP == COMB_CONS && APPLICABLE(3))
        { /* CONS x y f -> f x y */
            Cell fx, y;
            fx = pair(ARG(3), ARG(1));
            y = ARG(2);
            DROP(3);
            SET(TOP, fx, y);
        }
        else if (TOP == COMB_READ && APPLICABLE(2))
        { /* READ NIL f -> CONS CHAR(c) (READ NIL) f */
            intptr_t c = getchar();
            Cell a = alloc(2);
            SET(a+0, COMB_CONS, mkchar(c == EOF ? 256 : c));
            SET(a+1, COMB_READ, NIL);
            POP_;
            SET(TOP, a+0, a+1);
        }
        else if (TOP == COMB_WRITE && APPLICABLE(1))
        { /* WRITE x -> putc(eval((car x) INC NUM(0))); WRITE (cdr x) */
            Cell a = alloc(3);
            SET(a+0, ARG(1), COMB_K);	/* (car x) */
            SET(a+1, a+0, COMB_INC);	/* (car x) INC */
            SET(a+2, a+1, mkint(0));	/* (car x) INC NUM(0) */
            POP_;
            eval(a+2);

            if (!isint(TOP))
                errexit("invalid output format (result was not a number)\n");
            if (intof(TOP) >= 256)
                return;

            putchar(intof(TOP));
            POP_;
            a = pair(cdr(TOP), COMB_KI);
            cdr(TOP) = a;
            write_barrier(TOP);
        }
        else if (TOP == COMB_INC && APPLICABLE(1))
        { /* INC x -> eval(x)+1 */
            Cell c = ARG(1);
            POP_;
            eval(c);

            c = POP;
            if (!isint(c))
                errexit("invalid output format (attempted to apply inc to a non-number)\n");
            SET(TOP, COMB_I, mkint(intof(c) + 1));
        }
        else if (ischar(TOP) && APPLICABLE(2)) {
            intptr_t c = charof(TOP);
            if (c <= 0) {  /* CHAR(0) f z -> z */
                Cell z = ARG(2);
                DROP(2);
                SET(TOP, COMB_I, z);
            }
            else {       /* CHAR(n+1) f z -> f (CHAR(n) f z) */
                Cell a = alloc(2);
                Cell f = ARG(1);
                SET(a+0, mkchar(c-1), f);	/* CHAR(n) f */
                SET(a+1, a+0, ARG(2));		/* CHAR(n) f z */
                DROP(2);
                SET(TOP, f, a+1);		/* f (CHAR(n) f z) */
            }
        }
        else if (isint(TOP) && APPLICABLE(1))
            errexit("invalid output format (attempted to apply a number)\n");
        else
            return;
        reductions++;
    }
}

void eval_print(Cell root)
{
    eval(pair(COMB_WRITE,
              pair(root,
                   pair(COMB_READ, NIL))));
}

/**********************************************************************
 *  Main
 **********************************************************************/

void help(const char *progname) {
    printf("Usage: %s [options] sourcefile\n", progname);
    printf("  -h       print this help and exit\n");
    printf("  -u       disable stdout buffering\n");
    printf("  -v       print version and exit\n");
    printf("  -v[0-2]  set verbosity level (default: 0)\n");
}

int main(int argc, char *argv[])
{
    Cell root;
    clock_t start;
    char *prog_file = NULL;
    int i;
    
    for (i = 1; i < argc; i++) {
        if (argv[i][0] == '-' && argv[i][1] == 'v' && isdigit(argv[i][2])) {
            verbosity = argv[i][2] - '0';
        } else if (strcmp(argv[i], "-h") == 0) {
            help(argv[0]);
            return 0;
        } else if (strcmp(argv[i], "-u") == 0) {
            setbuf(stdout, NULL);
        } else if (strcmp(argv[i], "-v") == 0) {
            printf("Lazy K interpreter " VERSION " by irori\n");
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "bad option %s  (Try -h for more information).\n", argv[i]);
            return 1;
        } else {
            prog_file = argv[i];
        }
    }

    storage_init(INITIAL_OLD_SIZE);
    rs_init();

    root = load_program(prog_file);

    start = clock();
    eval_print(root);

    if (verbosity >= V_STATS) {
        double evaltime = (clock() - start) / (double)CLOCKS_PER_SEC;

        fflush(stdout);
        fprintf(stderr, "\n%lld reductions\n", (long long)reductions);
        fprintf(stderr, "  total eval time --- %5.2f sec.\n", evaltime - total_gc_time);
        fprintf(stderr, "  total gc time   --- %5.2f sec. (%d minor, %d major)\n",
                total_gc_time, num_minor_gc, num_major_gc);
        fprintf(stderr, "  max stack depth --- %d\n", rs_max_depth());
    }
    return 0;
}
