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

#define VERSION "1.1.0"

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

int warn_negative = 0;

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
#define COMB_Y		mkcomb(9)

// constructors (see "Constructors" below)
#define COMB_MKCON	mkcomb(10)
// The three fields, the CON_BASE bit, the tag of mkcomb and the sign bit
// fit in an intptr_t.
#define CON_BITS	((int)(sizeof(intptr_t) * 8 - 4) / 3)
#define CON_MAX		(((intptr_t)1 << CON_BITS) - 1)
#define CON_BASE	((intptr_t)1 << 3 * CON_BITS)
#define mkcon(k,p,q)	mkcomb(CON_BASE | (intptr_t)(k) << 2 * CON_BITS | \
                               (intptr_t)(p) << CON_BITS | (q))
#define iscon(c)	(iscomb(c) && combof(c) >= CON_BASE)
#define con_fields(c)	((int)(combof(c) >> 2 * CON_BITS & CON_MAX))
#define con_before(c)	((int)(combof(c) >> CON_BITS & CON_MAX))
#define con_after(c)	((int)(combof(c) & CON_MAX))
#define con_nargs(c)	(con_fields(c) + con_before(c) + 1 + con_after(c))

// arithmetic and comparison on numbers (see "Numbers" below)
enum {
    NUMOP_ADD = 11,
    NUMOP_SUB,
    NUMOP_MUL,
    NUMOP_DIV,
    NUMOP_MOD,
    NUMOP_EQ,
    NUMOP_NE,
    NUMOP_LE,
    NUMOP_GE,
    NUMOP_LT,
    NUMOP_GT,
};
#define isnumop(c)	\
    (iscomb(c) && combof(c) >= NUMOP_ADD && combof(c) <= NUMOP_GT)

// the combinators that the loader puts in front of recognized terms
#define isrecognized(c)	((c) == COMB_Y || (c) == COMB_MKCON || isnumop(c))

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

Cell read_one(FILE *fp, int i_is_iota, uint64_t *hash);
Cell read_many(FILE *fp, int closing_char, uint64_t *hash);
Cell recognize(Cell c, uint64_t hash);
uint64_t hash_pair(uint64_t h1, uint64_t h2);
uint64_t hash_comb(Cell c);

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

    uint64_t hash;
    c = read_many(fp, EOF, &hash);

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

// Both readers also return the structural hash of the term they read
// (see recognize()).
Cell read_many(FILE *fp, int closing_char, uint64_t *hash)
{
    int c;
    Cell obj;
    uint64_t h;

    c = next_char(fp);
    if (c == closing_char) {
        *hash = hash_comb(COMB_I);
        return COMB_I;
    }
    ungetc(c, fp);

    PUSH(read_one(fp, 0, hash));
    while ((c = next_char(fp)) != closing_char) {
        ungetc(c, fp);
        obj = read_one(fp, 0, &h);
        obj = pair(TOP, obj);
        *hash = hash_pair(*hash, h);
        TOP = recognize(obj, *hash);
    }
    return POP;
}

Cell read_one(FILE *fp, int i_is_iota, uint64_t *hash)
{
    int c;
    Cell obj;
    uint64_t h;

    c = next_char(fp);
    switch (c) {
    case '`': case '*':
        PUSH(read_one(fp, c == '*', hash));
        obj = read_one(fp, c == '*', &h);
        obj = pair(TOP, obj);
        POP_;
        *hash = hash_pair(*hash, h);
        return recognize(obj, *hash);
    case '(':
        obj = read_many(fp, ')', hash);
        return obj;
    case 's': case 'S': obj = COMB_S; break;
    case 'k': case 'K': obj = COMB_K; break;
    case 'i': obj = i_is_iota ? COMB_IOTA : COMB_I; break;
    case 'I': obj = COMB_I; break;
    case '0': case '1': {
        obj = COMB_I;
        h = hash_comb(COMB_I);
        do {
            if (c == '0') {
                obj = pair(pair(obj, COMB_S), COMB_K);
                h = hash_pair(hash_pair(h, hash_comb(COMB_S)), hash_comb(COMB_K));
            }
            else {
                obj = pair(COMB_S, pair(COMB_K, obj));
                h = hash_pair(hash_comb(COMB_S), hash_pair(hash_comb(COMB_K), h));
            }
            c = next_char(fp);
        } while (c == '0' || c == '1');
        ungetc(c, fp);
        *hash = h;
        return obj;
    }
    case EOF:
        errexit("parse error: unexpected EOF\n");
	return NULL;
    default:
        errexit("parse error: %c\n", c);
	return NULL;
    }
    *hash = hash_comb(obj);
    return obj;
}

/**********************************************************************
 *  Numbers
 **********************************************************************/

// hs2lazy writes integer literals as fixed Church numerals. It compiles the
// Int operators to fixed terms `\m n -> m I (n I (op m n))`, where `op`
// computes on Church numerals. The loader replaces each numeral for `n` with
// the number cell `CHAR(n)`. It replaces each operator term `term` with
// `(OP term)`, where `OP` is one of `mkcomb(NUMOP_ADD)`..`mkcomb(NUMOP_GT)`:
//
//   `OP term x y` -> the result, computed on machine integers
//
// These replacements do not change the result of a program:
// - Let `t` be the numeral term for `n`, and `f` and `z` any terms. `t` and
//   `t f` reach weak head normal form and do not evaluate `f`. `t f z`
//   unfolds lazily to `f (... (f z))` with `n` applications of `f`.
//   `CHAR(n)` behaves the same.
// - The operator term evaluates `x` and then `y` (`m I` and `n I`). `OP`
//   evaluates them in the same order. If both are number cells, `OP`
//   computes the result. If not, or on division by zero or overflow, `OP`
//   reduces `term x y`.
// The loader keeps `term`, so that it can match a term that contains
// recognized subterms.
struct numop {
    Cell comb;
    const char *term;
    uint64_t hash;
} numops[] = {
    // the terms of Builtin.hs in hs2lazy
    {mkcomb(NUMOP_ADD), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``si`k`s``s`ksk"},
    {mkcomb(NUMOP_SUB), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s`k```sii``s``s`ks``s`k`s``si`k`kk``s`k`s`k`s``s`ksk``s``s`ks``s`kk``sii`k``s``s``si`k`kk``si`kii`k`k`ki``s`k`s``si`k``s``s``si`k`kk``si`kii``s`kk``s``si`k``s`k`sik`k`k`ki"},
    {mkcomb(NUMOP_MUL), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`ksk"},
    {mkcomb(NUMOP_DIV), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s```ss`s``s`ks``s`kk``s`k`s``s`ks``s`kk``s``s`ks``s`k`s``si`k`kk`s`k`s``s`ksk`k`k`ki``s`kk``si`k``s``s``si`k`kk``si`kii`k``sii``s`kk``s`k`si``s`kk``s``si`k``s`k`sik`k`k`ki"},
    {mkcomb(NUMOP_MOD), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s```ss`s``s`ks``s`kk``s`k`s``s`ks``s``s`ks``s`kk``s`ks`s``si`k`kk`k``s`kk``s`k```sii``s``s`ks``s`k`s``si`k`kk``s`k`s`k`s``s`ksk``s``s`ks``s`kk``sii`k``s``s``si`k`kk``si`kii`k`k`ki``s``s``si`k`kk``si`kii``s`kk``si`k``s``s``si`k`kk``si`kii`k``sii``s`kk``s`k`si``s`kk``s``si`k``s`k`sik`k`k`ki"},
    {mkcomb(NUMOP_EQ), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s`k``si`kk``s`k`s``si`k``si`k`ki``s`kk``s``si`k``s`k`s``si`k`kik`k``s``si`kk`k```sii``s`k``s`k`s``si`k`kik``sii"},
    {mkcomb(NUMOP_NE), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s`k``si`kk``s`k`s``si`k``si`k`ki``s`kk``s``si`k``s`k`s``si`kkk`k``s``si`k`ki`k```sii``s`k``s`k`s``si`kkk``sii"},
    {mkcomb(NUMOP_LE), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s``s`ks``s`kk``s``si`k``s`k`sik`k`kk`k``s``si`k``s`k`sik`k`k`ki"},
    {mkcomb(NUMOP_GE), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s``s``si`k``s`k`sik`k`kk``s`kk``s``si`k``s`k`sik`k`k`ki"},
    {mkcomb(NUMOP_LT), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s`k`s``s``si`k``s`k`sik`k`k`ki``s`kk``s``si`k``s`k`sik`k`kk"},
    {mkcomb(NUMOP_GT), "``s``s`ks``s`kk``si`ki``s`k`s``si`ki``s``s`ks``s`kk``s``si`k``s`k`sik`k`k`ki`k``s``si`k``s`k`sik`k`kk"},
    // not numbers, but recognized in the same way
    {COMB_Y, "```ss`s``s`ksk`k``sii"},
    {COMB_MKCON, "``s``s`ks``s`k`s`ks``s`k`s`k`s``si`k``s``s`ks``s`kk``s`ksk`k``s``s`ks``s`kks`kk``s`k`s`kk``s`k`s``s`ks``s`kk``si`kk``s`kk``s`ks``s`kk``si`kk`k`k`ki"},
};
#define NUM_NUMOPS	(sizeof(numops) / sizeof(numops[0]))

#include "numlits.h"

// The recognized terms: numops[0..NUM_NUMOPS-1], then the numerals.
#define NUM_ENTRIES	(NUM_NUMOPS + NUM_NUMERALS)
#define REC_TABLE_SIZE	1024
static uint64_t entry_hashes[NUM_ENTRIES];
static int rec_table[REC_TABLE_SIZE];	// entry index + 1; 0 is empty

static const char *entry_term(int i)
{
    return i < NUM_NUMOPS ? numops[i].term : numeral_terms[i - NUM_NUMOPS];
}

// Structural hash of a term, to find the candidates for recognize() fast.
uint64_t hash_pair(uint64_t h1, uint64_t h2)
{
    uint64_t h = (h1 * 0x9e3779b97f4a7c15ULL) ^ (h2 + 0x632be59bd9b4e019ULL);
    return (h ^ (h >> 29)) * 0xbf58476d1ce4e5b9ULL;
}

uint64_t hash_comb(Cell c)
{
    return (uint64_t)(intptr_t)c * 0xd6e8feb86659fd93ULL;
}

uint64_t hash_term(const char **p)
{
    uint64_t h;
    switch (*(*p)++) {
    case '`':
        h = hash_term(p);
        return hash_pair(h, hash_term(p));
    case 's': return hash_comb(COMB_S);
    case 'k': return hash_comb(COMB_K);
    default: return hash_comb(COMB_I);
    }
}

void numops_init(void)
{
    int i, j;
    for (i = 0; i < NUM_ENTRIES; i++) {
        const char *p = entry_term(i);
        entry_hashes[i] = hash_term(&p);
        for (j = entry_hashes[i] % REC_TABLE_SIZE; rec_table[j]; j = (j + 1) % REC_TABLE_SIZE)
            ;
        rec_table[j] = i + 1;
    }
}

// Whether c is the term at *p (which is advanced past the term).
int matches(Cell c, const char **p)
{
    if (ispair(c) && isrecognized(car(c)))
        c = cdr(c);  // a recognized subterm
    if (ischar(c)) {  // a recognized numeral
        const char *t = numeral_terms[charof(c)];
        size_t n = strlen(t);
        if (strncmp(*p, t, n) != 0)
            return 0;
        *p += n;
        return 1;
    }
    switch (*(*p)++) {
    case '`':
        return ispair(c) && matches(car(c), p) && matches(cdr(c), p);
    case 's': return c == COMB_S;
    case 'k': return c == COMB_K;
    default: return c == COMB_I;
    }
}

Cell recognize(Cell c, uint64_t hash)
{
    int j;
    for (j = hash % REC_TABLE_SIZE; rec_table[j]; j = (j + 1) % REC_TABLE_SIZE) {
        int i = rec_table[j] - 1;
        const char *p = entry_term(i);
        if (entry_hashes[i] != hash || !matches(c, &p))
            continue;
        if (i < NUM_NUMOPS)
            return pair(numops[i].comb, c);
        return mkchar((intptr_t)(i - NUM_NUMOPS));
    }
    return c;
}

/**********************************************************************
 *  Constructors
 **********************************************************************/

// hs2lazy builds a constructor with `k` fields, `p` constructors before it
// and `q` after it as `term q p k`, where `term` computes the Scott encoding
// `\a1..ak f1..fn -> f(p+1) a1..ak` (`n = p+1+q`) from the numerals `q`,
// `p` and `k`. The loader replaces `term` with `(MKCON term)`. `MKCON` does
// not evaluate `q`, `p` and `k`. If they are number cells, `MKCON` returns
// the native combinator
//
//   `CON(k,p,q) a1..ak f1..fn -> f(p+1) a1..ak`
//
// which behaves as the encoding. If not, `MKCON` reduces `term q p k`.

void eval(Cell root);

Cell whnf(Cell c)
{
    Cell *base = rd_stack.sp;
    eval(c);
    c = base[-1];
    rd_stack.sp = base;
    return c;
}

// Evaluates the n-th argument on the stack. Returns its value if it is a
// number cell, and -1 otherwise.
intptr_t num_arg(int n)
{
    Cell c = ARG(n);

    if (!ischar(c)) {
        c = whnf(c);
        if (!ischar(c))
            return -1;
        ARG(n) = c;
    }
    return charof(c);
}

// number cells hold values below NUM_LIMIT
#define NUM_LIMIT	(INTPTR_MAX >> 3)

// The result of OP on x and y, or NULL when it cannot be computed natively
// (division by zero, or a result too large for a number cell).
Cell numop_apply(Cell op, intptr_t x, intptr_t y)
{
    switch (combof(op)) {
    case NUMOP_ADD: return x + y < NUM_LIMIT ? mkchar(x + y) : NULL;
    case NUMOP_SUB:
        if (x < y && warn_negative)
            fprintf(stderr,
                    "warning: %lld - %lld is below zero; the result is 0\n",
                    (long long)x, (long long)y);
        return mkchar(x > y ? x - y : 0);
    case NUMOP_MUL:
        return (y == 0 || x < NUM_LIMIT / y) ? mkchar(x * y) : NULL;
    case NUMOP_DIV: return y == 0 ? NULL : mkchar(x / y);
    case NUMOP_MOD: return y == 0 ? NULL : mkchar(x % y);
    case NUMOP_EQ: return x == y ? COMB_K : COMB_KI;
    case NUMOP_NE: return x != y ? COMB_K : COMB_KI;
    case NUMOP_LE: return x <= y ? COMB_K : COMB_KI;
    case NUMOP_GE: return x >= y ? COMB_K : COMB_KI;
    case NUMOP_LT: return x < y ? COMB_K : COMB_KI;
    default: return x > y ? COMB_K : COMB_KI;  // NUMOP_GT
    }
}

/**********************************************************************
 *  Reducer
 **********************************************************************/

int64_t reductions;

// CHAR(0) behaves as K I.
#define ISCONST(c)	((ispair(c) && car(c) == COMB_K) || (c) == mkchar(0))
#define CONSTOF(c)	((c) == mkchar(0) ? COMB_I : cdr(c))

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
            if (ISCONST(f) && ISCONST(g)) {
                /* S (K a) (K b) x -> a b */
                f = CONSTOF(f);
                g = CONSTOF(g);
                DROP(3);
                SET(TOP, f, g);
            }
            else if (ISCONST(f)) {
                /* S (K a) g x -> a (g x) */
                Cell gx = alloc(1);
                SET(gx, ARG(2), ARG(3));
                f = CONSTOF(ARG(1));
                DROP(3);
                SET(TOP, f, gx);
            }
            else if (ISCONST(g)) {
                /* S f (K b) x -> f x b */
                Cell fx = alloc(1);
                SET(fx, ARG(1), ARG(3));
                g = CONSTOF(ARG(2));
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
        else if (isnumop(TOP) && APPLICABLE(3))
        { // OP term x y -> the result, or term x y (see "Numbers")
            intptr_t x = num_arg(2), y = -1;
            Cell r = NULL;
            if (x >= 0 && (y = num_arg(3)) >= 0)
                r = numop_apply(TOP, x, y);
            if (r != NULL) {
                DROP(3);
                SET(TOP, COMB_I, r);
                TOP = r;
            }
            else {
                POP_;
                TOP = cdr(TOP);	// the term
            }
        }
        else if (TOP == COMB_Y && APPLICABLE(2))
        { // Y term f -> x where x = f x, a cyclic node. It computes the
          // same result as term f.
            Cell f = ARG(2);
            DROP(2);
            SET(TOP, f, TOP);
        }
        else if (TOP == COMB_MKCON && APPLICABLE(4))
        { // MKCON term q p k -> CON(k,p,q), or term q p k (see "Constructors")
            Cell q = ARG(2), p = ARG(3), k = ARG(4);
            if (ischar(k) && ischar(p) && ischar(q) && charof(k) <= CON_MAX &&
                charof(p) <= CON_MAX && charof(q) <= CON_MAX) {
                Cell r = mkcon(charof(k), charof(p), charof(q));
                DROP(4);
                SET(TOP, COMB_I, r);
                TOP = r;
            }
            else {
                POP_;
                TOP = cdr(TOP);	// the term
            }
        }
        else if (iscon(TOP) && APPLICABLE(con_nargs(TOP)))
        { // CON(k,p,q) a1..ak f1..fn -> f(p+1) a1..ak
            int k = con_fields(TOP);
            int n = con_nargs(TOP);
            Cell f, a = NULL;
            int i;
            if (k > 1)
                a = alloc(k - 1);
            f = ARG(k + con_before(TOP) + 1);
            if (k == 0) {
                DROP(n);
                SET(TOP, COMB_I, f);
                TOP = f;
            }
            else {
                Cell last;
                for (i = 0; i < k - 1; i++) {
                    SET(a+i, f, ARG(i+1));	// f a1..a(i+1)
                    f = a+i;
                }
                last = ARG(k);
                DROP(n);
                SET(TOP, f, last);	// f a1..ak
            }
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
    printf("  -w       warn when a subtraction goes below zero\n");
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
        } else if (strcmp(argv[i], "-w") == 0) {
            warn_negative = 1;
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
    numops_init();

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
